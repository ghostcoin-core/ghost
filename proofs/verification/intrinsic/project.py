"""Rebuild the active intrinsic gas projection and the node observations."""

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
    "core/types/tx_ghost_public_root.go": "d725896c2eb9a00b9cbef0cbc297438d6e90d23054ffba95036801bbf378a451",
    "core/types/tx_access_list.go": "94d19536fe4865f7f55819d9869a48cf909723e6dfaf765828f2653094f57e7b",
    "core/vm/interface.go": "bc093b2b68af88a161b7a233451b92dde461a3cf97016e501dfd1d49e11c5685",
    "core/state/statedb.go": "9f1abd2db785386899d9cabbbd3d2bd4a51001d1d63ed4c6fff6fb09f04812c8",
    "core/ghostpriv/commit.go": "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958",
    "core/ghostpriv/ghostpriv.go": "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
    "params/vars/protocol_params.go": "508450c5dc472d2485699a045ded55a259695db9c3176cd3129a2abcca0dd292",
    "params/ghost/accounttx.go": "12debc4b450f9ebac8e53fcdc66424575898d65004be3c9f431b75dca4d1317c",
    "params/ghost/privaccounts.go": "cb2ebd85515b943d94d279374967e9681bd7201eb6fc810dc60e2bbf5132f9f7",
    "params/ghost/proofadmit.go": "1bd85a899e4d31821ba366d8fd9bd57973ef3f6ef038f2420e5b137bbf8e3d3a",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8",
    "params/ghost/profile.go": "25b853c1d119e1aac4d7b79531176941eb8729161b0d2e5e2e743c853888306a",
}
TESTS = ("IntrinsicProfileRows", "IntrinsicCostEdges")


def controls(tool, node, work, rules):
    # After the digest checks, change only disposable copies of Go sources.
    modified = work / "modified"
    for name in PINS:
        dest = modified / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((node / name).read_bytes())
    transition = "core/state_transition.go"
    changes = (
        (transition, "if byt != 0", "if byt == 0", False),
        (transition, "nonZeroGas = vars.TxDataNonZeroGasEIP2028",
         "nonZeroGas = vars.TxDataNonZeroGasFrontier", False),
        (transition, "nonZeroGas < nz", "nonZeroGas <= nz", False),
        (transition, "dataLen - nz", "dataLen + nz", False),
        (transition, "(size + 31) / 32", "(size + 30) / 32", False),
        (transition, "lenWords * vars.InitCodeWordGas", "lenWords * vars.TxDataZeroGas", False),
        (transition, "uint64(len(accessList)) * vars.TxAccessListAddressGas",
         "uint64(len(accessList)) * vars.TxAccessListStorageKeyGas", False),
        ("core/types/tx_access_list.go", "sum += len(tuple.StorageKeys)", "sum += 1", False),
        (transition, "2+len(publicKey)+len(signature)", "2+len(publicKey)", False),
        (transition, "uint64(2+pubKey)", "uint64(1+pubKey)", False),
        (transition, "gas > math.MaxUint64-msg.ExtraIntrinsicGas",
         "gas >= math.MaxUint64-msg.ExtraIntrinsicGas", False),
        (transition, "gas += ghost.CommitExecutionGas", "gas += msg.ExtraIntrinsicGas", False),
        (transition, "if msg.GasLimit < gas", "if msg.GasLimit <= gas", True),
        (transition, "if st.gasRemaining < gas", "if st.gasRemaining <= gas", True),
        (transition, "uint64(len(msg.Data)) > vars.MaxInitCodeSize",
         "uint64(len(msg.Data)) >= vars.MaxInitCodeSize", True),
        ("core/state_processor.go", "GhostBindingExtraIntrinsicGas(scheme)",
         "GhostBindingExtraIntrinsicGas(1)", True),
    )
    for name, old, new, reject in changes:
        path = modified / name
        original = path.read_text()
        if original.count(old) != 1:
            raise SystemExit(f"Review intrinsic control for {old}")
        path.write_text(original.replace(old, new))
        result = subprocess.run([tool, modified], capture_output=True, check=False)
        path.write_text(original)
        if reject:
            if result.returncode == 0 or b"missing ordered operation" not in result.stderr:
                raise SystemExit(f"Expected a control-flow rejection for {new}")
        elif result.returncode != 0 or result.stdout == rules:
            raise SystemExit(f"Expected changed arithmetic for {new}")
        elif new == "(size + 30) / 32":
            (modified / "IntrinsicRules.lean").write_bytes(result.stdout)
    print(f"Checked {len(changes)} intrinsic source controls.", flush=True)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the intrinsic gas projection for {name}")
    work.mkdir()
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-o", tool, HERE / "project.go"], check=True,
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
    rules = subprocess.check_output([tool, node])
    if rules != (HERE / "IntrinsicRules.lean").read_bytes():
        raise SystemExit("Intrinsic gas projection changed")
    (work / "IntrinsicRules.lean").write_bytes(rules)
    controls(tool, node, work, rules)

    target = node / "core/intrinsic_profile_test.go"
    if target.exists():
        raise SystemExit("Intrinsic gas overlay path already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    rows = work / "IntrinsicObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^Test(" + "|".join(TESTS) + ")$", "./core",
    ], cwd=node, text=True, check=False, stdout=subprocess.PIPE,
        env={**os.environ, "GHOST_INTRINSIC_ROWS": str(rows)})
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Compiled intrinsic gas observations changed")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
