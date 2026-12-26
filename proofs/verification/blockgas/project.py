"""Replay pool, account and native receipt projections on the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "gaspool": "85e39bf8101ab523d9c65845ffd11e2c74cab7ccddf03c70472243f0191e38d6",
    "state_processor": "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34",
    "state_transition": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "policy_action": "87d95adc01702ff17a541ec43287cf3a0fd976aaa2ec2665911306375e4dc154",
}


def project(node, work):
    inputs = {k: node / "core" / f"{k}.go" for k in PINS}
    for name, path in inputs.items():
        if sha256(path.read_bytes()).hexdigest() != PINS[name]:
            raise SystemExit(f"Review block gas source {name}")
    work.mkdir()
    exe = work / "project"
    subprocess.run(["go", "build", "-o", exe, HERE / "project.go"],
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"}, check=True)
    layout = work / "BlockGasLayout.lean"
    layout.write_bytes(subprocess.check_output([exe, *inputs.values()]))
    if layout.read_bytes() != (HERE / layout.name).read_bytes():
        raise SystemExit("Review the selected gas projection")

    # Exercise the extractor after the source digest check. The first
    # three changes produce valid Lean, checked against boundary cases.
    for tag, source, before, after in (
        ("Charge", "gaspool", "uint64(*gp) < amount", "uint64(*gp) <= amount"),
        ("Return", "gaspool", "uint64(*gp) > math.MaxUint64", "uint64(*gp) >= math.MaxUint64"),
        ("Root", "state_processor", "tx, 0, usedGas), nil", "tx, 1, usedGas), nil"),
        ("Binding", "state_processor", "msg, config, gp, statedb, header.Number, blockHash, tx, usedGas, evm)",
         "msg, config, gp, statedb, header.Number, blockHash, tx, new(uint64), evm)"),
        ("Refund", "state_transition", "st.gp.AddGas(st.gasRemaining)", "st.gp.AddGas(st.initialGas)"),
        ("Cumulative", "policy_action", "*usedGas += gas", "*usedGas = gas"),
        ("Native", "state_processor", "*usedGas += gas", "*usedGas = gas"),
        ("Account", "state_processor", "receipt.GasUsed = result.UsedGas", "receipt.GasUsed = *usedGas"),
        ("Reserve", "gaspool", "*(*uint64)(gp) -= amount", "*(*uint64)(gp) += amount"),
    ):
        text = inputs[source].read_text()
        if text.count(before) != 1:
            raise SystemExit(f"Review the {tag} gas source control")
        changed = work / f"Changed{tag}.go"
        changed.write_text(text.replace(before, after))
        trial = subprocess.run([exe, *{**inputs, source: changed}.values()], capture_output=True, check=False)
        if tag in ("Charge", "Return", "Root"):
            if trial.returncode or trial.stdout == layout.read_bytes():
                raise SystemExit(f"Expected a changed {tag} projection")
            (work / f"Changed{tag}.lean").write_bytes(trial.stdout)
        elif not trial.returncode or b"review gas expression" not in trial.stderr:
            raise SystemExit(f"Expected a rejected {tag} expression")

    rows = work / "BlockGasRows.lean"
    overlay = work / "overlay.json"
    dst = node / "core/block_gas_observations_test.go"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", overlay,
        "-run", "^TestBlockGasProjection$", "./core"
    ], cwd=node, env={**os.environ, "GAS_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestBlockGasProjection (") != 1:
        raise SystemExit("Expected exactly one compiled gas observation test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Block gas observations changed")


if __name__ == "__main__":
    project(*(Path(p).resolve() for p in sys.argv[1:]))
