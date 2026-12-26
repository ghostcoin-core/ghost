"""Check miner rollback guards, pivot boundary and checkpoint rules against the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "miner/worker.go": "b0fe10fb0ebd6f16e6eec4691884dc6e385b0e5582ca54dd729568a949bac8be",
    "miner/account_helper_test.go": "8f740faa840748728d21b3888b2ec4fdcd4b93b49d133db7a28c81e85fe32b08",
    "core/block_validator.go": "02a79fff9ba16fbc953495095c4b4c251aa250f9b27fd5a3961023f57c823c9f",
    "core/blockchain.go": "a99e28bd28875cb409aa82f10bf403275f99d29ef80cbeeafb655e10a1ec81be",
    "core/state_processor.go": "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34",
    "core/frozen_policy_test.go": "7290b7feef0331865cccf7153ab6073577221e9f9a446b745c96873af3979bc4",
    "eth/ethconfig/checkpoint.go": "412b7769f0b0d6a5221cb9a00ce75e4b0d8435ab360dfc880712e2fd17de57ef",
    "eth/ethconfig/checkpoint_release.go": "48460acf0650bad8f97b37838f9079ea80ee0c967caeec0c92ba97fb8fc04c84",
    "eth/ethconfig/checkpoint_test.go": "715f0e4358f360dc0c1720e4a9b54a92c27d23922b56fb683c1aaf25f2304a58",
    "eth/ethconfig/checkpoint_release_test.go": "2a8e6304e8df15ec425ec24b703dd2442b6e266bac32be1ab8589bb40bdad1bd",
    "eth/downloader/downloader.go": "2a6ea62b665232c709d22f590debe34df9c4968ae6b56bab0a2d23ca0043d9fa",
    "eth/downloader/seal_check_test.go": "0ed1e7636b5ad77593ad214650476c2da305111c5d37500052d1c22965d0e13b",
    "eth/handler.go": "d5cff2e5f49f75bc5997dee6d12ebe03763250cdee9ca3979ec8b686b33e90e7",
    "eth/backend.go": "716b4f66c5451112c2bbbc66457f4b4278bd8ddfe1289c18833d7729e82a17fa",
    "eth/sync.go": "0f91778dad5dc3da9c878af284a31e3e7e50d22c753119384d47cc1c53e4ac17",
    "params/vars/network_params.go": "18db5d6883853f17527b569f7da35109a756d327bb3d7d084cbe62ded6a408a3",
}
TESTS = (
    "MinerVerificationRows",
    "FrozenPolicyCoinbaseInvalid",
    "CheckpointSettingsOutsideRelease",
    "SnapSyncChecksEverySeal",
)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the miner and sync mapping for {name}")
    work.mkdir()
    layout = work / "MinerLayout.lean"
    with layout.open("wb") as out:
        subprocess.run(
            ["go", "run", HERE / "project.go", node],
            check=True,
            env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"},
            stdout=out,
        )
    if layout.read_bytes() != (HERE / layout.name).read_bytes():
        raise SystemExit("Miner, pivot or checkpoint AST layout changed")
    dst = node / "miner/miner_verify_record_test.go"
    if dst.exists():
        raise SystemExit("Miner verification overlay already present")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "MinerRows.lean"
    result = subprocess.run(
        [
            "go", "test", "-mod=readonly", "-count=1", "-overlay", str(overlay),
            "-v", "-run", "^Test(" + "|".join(TESTS) + ")$",
            "./miner", "./core", "./eth/ethconfig", "./eth/downloader",
        ],
        cwd=node,
        env={**os.environ, "GHOST_MINER_RECORD": str(rows)},
        stdout=subprocess.PIPE,
        text=True,
        check=False,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for name in TESTS:
        if result.stdout.count(f"--- PASS: Test{name} (") != 1:
            raise SystemExit(f"Expected exactly one pass for Test{name}")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Miner rollback, parity or policy-coinbase observations changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
