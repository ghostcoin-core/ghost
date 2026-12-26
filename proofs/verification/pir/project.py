"""Pin node PIR sources, extract AST layout, and record live ghostpir tests."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghostpir/params.go": "8cb9f22bb245eec512c21efd49c21f014b73ce82f6765d00594b0cabc7d73fd2",
    "core/ghostpir/ring.go": "c268bea367e5b06b8d098cbd4d60f5c0d70d57f015e513bcead90ebb256b59cd",
    "core/ghostpir/wire.go": "b645edbea396b9e3a52f173bde8fb069261f2747cd33f5e69d121f37dc9dee76",
    "core/ghostpir/database.go": "f7ca86e585814fe1ab9c3fa1f3ee0d1172e6c2f11a713251fdbeb357b55c2b6a",
    "core/ghostpir/databases.go": "ab9c41a92627060f86983584cf1885ad535dbf038f2d87b0019f23b5f0bf1fb4",
    "core/ghostpir/tables.go": "95bf0cf1d8b4419eec429f0c201deac1d02ab299c261c61e2a485c528bf7c822",
    "core/ghostpir/index.go": "8b3e8a0196ef99e7064207aea29f556e338fd03f9cf3c751b55fbed825797466",
    "core/ghostpir/snapshot.go": "2ca6a41981f9ce37dcbee8035665c05de636fc37db29f1516c51277feeda05ae",
    "core/ghostpir/server.go": "2d5b74eb7425ac15a5f88da9f051e6f89aed41426e34d0ce5e08575249c730f4",
    "core/ghostpir/client.go": "3fef04b321a84e29d86883d1c2fcd28b966d30777535197effcf68126eb3e0b6",
    "core/ghostpir/bulk.go": "46a04507d60981173741bc7d1851cc95c664243c5e8d2293f165f979700a1ec9",
    "core/ghostpir/budget.go": "435da64194d91fbba05a679765f51f0e23bfc8a3374e9fba37ef0cee2992ba43",
    "core/ghostpir/capacity.go": "3602972a59c51bb711828701d32e9851817ecda4587b061e8e9d75136dd0180f",
    "core/ghosttree/depth_32.go": "80164ffcb9ea6706ca824b8076880f712d4f060ed01c29c3f8aeba5879f8bde5",
    "core/ghosttree/pages.go": "6547095630617eb764ae6636eaf749ac3e1bf8cb5444ceffd8b33c77f6d48f2d",
    "core/ghosttree/history.go": "04dbb2eb83c23183d7c07b0eed2f89155d252d648b9e60dfaaa3a399b9d1986a",
    "core/ghosttree/serve.go": "09c83a22f5991fc542664ddf81316c3c8c71aadc220644af479f8e25faa797df",
    "core/ghosttree/buckets.go": "1a3598f4f64f3f4d4a1055bb1420d6ad5d0a76ae7485cd48474d3d14141be223",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
}
TESTS = (
    "PIRProtocolObservations",
    "RingLWEPIR_AnswersCorrectlyAndHidesIndex",
    "ServerRefusesForeignQueries",
    "Shapes",
    "SnapshotRebuildAfterReorg",
    "RestoreServerAfterRestart",
    "BulkServerServesTopsAndBlocksAfterSnapshot",
    "BulkServerReturnsOverflowPastSixteenSlots",
)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the PIR protocol mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    layout = work / "PirLayout.lean"
    with layout.open("wb") as out:
        subprocess.run(
            ["go", "run", HERE / "project.go", node],
            check=True,
            env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"},
            stdout=out,
        )
    if layout.read_bytes() != (HERE / layout.name).read_bytes():
        raise SystemExit("PIR protocol layout constants or AST gates changed")
    overlay = work / "overlay.json"
    dst = node / "core/ghostpir/pir_record_test.go"
    if dst.exists():
        raise SystemExit("pir overlay target already exists in node checkout")
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "PirRows.lean"
    result = subprocess.run(
        [
            "go", "test", "-mod=readonly", "-count=1", "-overlay", str(overlay),
            "-v", "-run", "^Test(" + "|".join(TESTS) + ")$", "./core/ghostpir",
        ],
        cwd=node,
        env={**os.environ, "GHOST_PIR_RECORD": str(rows)},
        stdout=subprocess.PIPE,
        text=True,
        check=False,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("PIR protocol observations changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
