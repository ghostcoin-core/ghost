"""Regenerate the typed validator projection and independent Go observations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghosttree/lookupdigest.go": "0a8102abb94dfcb5ff998f809f87487141e9fe57022290f05395bcad4a2d99c6",
    "core/ghosttree/header_read_test.go": "9095dac2857f1c471d5c5855f12247dd48f0f19461d3b2708cd4b0c3d1106184",
    "core/block_validator.go": "02a79fff9ba16fbc953495095c4b4c251aa250f9b27fd5a3961023f57c823c9f",
    "core/ghosttree/headerfields.go": "231a251790ba1694f891577e55205fa940cd765678e688b5f5e723080e530a13",
    "core/ghosttree/tree.go": "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    "core/types/block.go": "c0c0326354344fa22d6b691b1f29b4d8ca2513c48ddd51f896f57cdcdaa2189e",
    "core/blockchain_reader.go": "7f6725b691b6bebd0851731cf3e2f41d4b7e42357999270f41652d35436cfc6e",
    "consensus/randomx/consensus.go": "0d05c15b9ed4ca6e15e95ef163830803c41e908c643a145b19417c5e3beaf045",
    "params/vars/protocol_params.go": "508450c5dc472d2485699a045ded55a259695db9c3176cd3129a2abcca0dd292",
    "params/ghost/policy.go": "04c49d7dd0ec2dfd82eb4f0c818ae761353ffa787b7147852a6aeed7a34ca334",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
}


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the validator mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    layout = work / "ValidationLayout.lean"
    output = subprocess.check_output(["go", "run", "-mod=readonly", HERE / "project.go"], cwd=node)
    if output != (HERE / layout.name).read_bytes():
        raise SystemExit("Validator gates or source types changed")
    layout.write_bytes(output)
    target = node / "consensus/randomx/projection_validation_test.go"
    if target.exists():
        raise SystemExit("Validation overlay already present")
    with TemporaryDirectory(dir=work) as tmp:
        overlay = Path(tmp) / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
        rows = Path(tmp) / "ValidationRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", overlay,
            "-run", "^Test(ValidationProjection|AllRecordKeys|HeaderReadOnce|HeaderReadErrors)$",
            "./consensus/randomx", "./core/ghosttree",
        ], cwd=node, env={**os.environ, "GHOST_VALIDATION_ROWS": str(rows)},
            stdout=subprocess.PIPE, text=True, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for test in ("ValidationProjection", "AllRecordKeys", "HeaderReadOnce", "HeaderReadErrors"):
            if result.stdout.count(f"--- PASS: Test{test} (") != 1:
                raise SystemExit(f"Expected a compiled pass for Test{test}")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Compiled validator observations changed")
        (work / rows.name).write_bytes(rows.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
