"""Project the public fee path and run the compiled transition overlay."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "core/state_processor.go": "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34",
    "core/ghost_account_tx_test.go": "b50731e38885d0848e823d750fab3badfe5e5810cb2173cea415345f342401e0",
    "core/types/tx_ghost_account.go": "4a708a70db2062081d11f96f961d9cca670131ebfd5d953b7cb950ccaae3e099",
    "core/gaspool.go": "85e39bf8101ab523d9c65845ffd11e2c74cab7ccddf03c70472243f0191e38d6",
    "core/evm.go": "4b5a6e0f0eeea8b88082c69457706a641f1b63f99faf4a238db7fea632a35334",
    "core/vm/evm.go": "dc1c25deba360d05da65c36eb8a6f96144db1a10a4370b95a63b8af08d4775d6",
    "core/state/statedb.go": "9f1abd2db785386899d9cabbbd3d2bd4a51001d1d63ed4c6fff6fb09f04812c8",
    "core/state/state_object.go": "14dced452c9bbcdea8172acba4381a33b72c2be219d431c7dac51fd2e2b266e5",
    "params/vars/protocol_params.go": "508450c5dc472d2485699a045ded55a259695db9c3176cd3129a2abcca0dd292",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
    "params/ghost/profile.go": "25b853c1d119e1aac4d7b79531176941eb8729161b0d2e5e2e743c853888306a",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8",
    "params/ghost/accounttx.go": "12debc4b450f9ebac8e53fcdc66424575898d65004be3c9f431b75dca4d1317c",
    "common/math/big.go": "a37f6f923a5ce87a6b1db3ec0fcd06534e6c188a3dce4034b1652e9fa7fcff90",
}
TESTS = ("GasAccountingProjection", "AccountFeeWidthChecks")


def extract(node, work):
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-o", tool, HERE / "project.go"], check=True,
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
    rules = subprocess.check_output([tool, node])
    if rules != (HERE / "GasRules.lean").read_bytes():
        raise SystemExit("Gas accounting projection changed")
    (work / "GasRules.lean").write_bytes(rules)

    # Work on temporary Go copies after the digest checks. Preserve the
    # changed quotient separately to test the proof against stale arithmetic.
    changed = work / "changed"
    for name in PINS:
        dest = changed / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((node / name).read_bytes())
    path = changed / "core/state_transition.go"
    source = path.read_text()
    for old, new, reject in (
        ("msg.GasPrice.Add(msg.GasTipCap,", "msg.GasPrice.Add(msg.GasFeeCap,", False),
        ("msg.GasFeeCap.Cmp(st.evm.Context.BaseFee) < 0", "msg.GasFeeCap.Cmp(st.evm.Context.BaseFee) <= 0", False),
        ("mgval.Mul(mgval, st.msg.GasPrice)", "mgval.Mul(mgval, st.msg.GasFeeCap)", False),
        ("balanceCheck.Mul(balanceCheck, st.msg.GasFeeCap)", "balanceCheck.Mul(balanceCheck, st.msg.GasPrice)", False),
        ("refund > st.state.GetRefund()", "refund < st.state.GetRefund()", False),
        ("st.initialGas - st.gasRemaining", "st.initialGas + st.gasRemaining", False),
        ("new(big.Int).Sub(msg.GasFeeCap,", "new(big.Int).Sub(msg.GasTipCap,", False),
        ("st.gp.AddGas(st.gasRemaining)", "st.gp.AddGas(st.initialGas)", True),
        ("st.state.AddBalance(st.evm.Context.Coinbase, fee)", "st.state.AddBalance(msg.From, fee)", True),
        ("st.refundGas(vars.RefundQuotientEIP3529)", "st.refundGas(vars.RefundQuotient)", False),
    ):
        if source.count(old) != 1:
            raise SystemExit(f"Expected one source control for {old}")
        path.write_text(source.replace(old, new))
        result = subprocess.run([tool, changed], capture_output=True, check=False)
        if reject:
            if result.returncode == 0 or b"missing ordered operation" not in result.stderr:
                raise SystemExit(f"Expected projection failure for {new}")
        elif result.returncode != 0 or result.stdout == rules:
            raise SystemExit(f"Expected changed rules for {new}")
        elif "RefundQuotientEIP3529" in old:
            (changed / "GasRules.lean").write_bytes(result.stdout)
    print("Checked the gas projection and ten source controls.", flush=True)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the public gas mapping for {name}")
    work.mkdir()
    extract(node, work)
    target = node / "core/gasfees_verify_test.go"
    if target.exists():
        raise SystemExit("Gas accounting overlay path already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    rows = work / "GasObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^Test(" + "|".join(TESTS) + ")$", "./core",
    ], cwd=node, text=True, check=False, stdout=subprocess.PIPE,
        env={**os.environ, "GHOST_GAS_OBSERVED": str(rows)})
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Compiled gas observations changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
