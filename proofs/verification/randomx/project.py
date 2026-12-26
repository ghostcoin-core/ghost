"""Pin ghost-node RandomX sources, extract layout constants, and record live Go runs."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghosttree/tree.go": "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    "core/ghosttree/lookupdigest.go": "a14407cc35b895b5d6339d59e4cb781d5f5f3cf41d7fdcf389defa8c03fc4bb9",
    "core/ghosttree/lookup_height_test.go": "785e790c46e040528ccccfb644069ace4875f5b1955337e0ad4e2ee4db1a1402",
    "consensus/randomx/key.go": "e91b331b21f28972fd7d4ef503191e07eea2ba492b2ddc6673add47595ec5d74",
    "consensus/randomx/consensus.go": "0d05c15b9ed4ca6e15e95ef163830803c41e908c643a145b19417c5e3beaf045",
    "consensus/randomx/cache.go": "b51ef6164ad44eca15c435ec8686c44c6f501814165b974b873209efbd766381",
    "consensus/randomx/randomx.go": "dd82ec234ad9a5c83de008b96afaaec4dcaec61f5c09dc0a1c62d7c7c2dda42e",
    "consensus/randomx/sealer.go": "8f945b4688498bc0cc1b0b4a8449d8d17c5189f020ef411928ea8c56783454f4",
    "consensus/ghostrules/params.go": "022abcfb5c875896944d1fac40357c0716572de65a5ad108526211ad28f79945",
    "consensus/ghostrules/difficulty.go": "3a0a97a10a8b4691f01b118e0ad389c8b9189faa0bf8780350dd077b63d7340c",
    "consensus/ghostrules/timestamp.go": "a249c033370b07e7eb301f8f5b7bd46b6b40b319746b5a5cb7f25d6aee421e69",
    "core/types/header_ghost.go": "41ed58d1b2fe7a5d25b76792b2fde7eff75b0cb2e0a050278d98e6ae0cac56f4",
    "params/ghost/gaslimit.go": "f30f16e47b083b8de477922e5837839b28651c104fe08a17154b654fbf43de41",
    "consensus/misc/gaslimit.go": "1ed766db20fbc3503eed077699a9957c154d5efc4e6ecb8b5f574e7b69dcd850",
    "consensus/misc/eip1559/eip1559.go": "0537368902405137ce0a08c3b96ed07e03c3a9ac581e775896cd2d548635f908",
    "params/vars/protocol_params.go": "508450c5dc472d2485699a045ded55a259695db9c3176cd3129a2abcca0dd292",
}
TESTS = (
    "RecordRandomX",
    "SeedHeight",
    "KeyLookupOnSideBranch",
    "FalseNumberLeavesNoWrongKey",
    "RecentCapacityAndProgress",
    "RecentHintsFollowTipWithoutChoosingBranch",
    "RecentLookupBoundIndependentOfHeight",
    "RecentLeaseCannotStrandOtherBranches",
    "GasLimitAboveConsensusMaximumRejected",
    "GasLimitBelowConsensusMinimumRejected",
    "TimestampErrors",
    "LookupHeightLimit",
    "LookupHeightRoundTrip",
)


def project(node, work):
    for name, digest in PINS.items():
        path = node / name
        if not path.is_file():
            raise SystemExit(f"Missing pinned source file: {name}")
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the RandomX mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    layout = work / "RandomXLayout.lean"
    rows = work / "RandomXRows.lean"
    for reference in (HERE / layout.name, HERE / rows.name):
        if not reference.is_file() or any(path.exists() and path.samefile(reference) for path in (layout, rows)):
            raise SystemExit(f"Expected an independent reference for {reference.name}")
    with layout.open("wb") as out:
        subprocess.run(
            ["go", "run", str(HERE / "project.go"), str(node)],
            check=True,
            env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off", "GOTOOLCHAIN": "local"},
            stdout=out,
        )
    if layout.read_bytes() != (HERE / layout.name).read_bytes():
        raise SystemExit("RandomX layout constants or AST checks changed")
    dst = node / "consensus/randomx/randomx_verify_record_test.go"
    if dst.exists():
        raise SystemExit("RandomX overlay destination already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    result = subprocess.run(
        [
            "go", "test", "-mod=readonly", "-count=1", "-overlay", str(overlay),
            "-v", "-run", "^Test(" + "|".join(TESTS) + ")$", "./consensus/randomx", "./core/ghosttree",
        ],
        cwd=node,
        env={**os.environ, "GOTOOLCHAIN": "local", "GHOST_RANDOMX_RECORD": str(rows)},
        stdout=subprocess.PIPE,
        text=True,
        check=False,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected exactly one pass for Test{test}")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("RandomX node observations changed")
    print(f"Verified {len(PINS)} pinned Go sources, AST layout, and {len(TESTS)} live RandomX tests.")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: project.py <ghost-node-dir> <work-dir>")
    project(*(Path(s).resolve() for s in sys.argv[1:]))
