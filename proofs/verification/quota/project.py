"""Link bounded restore admission to the selected node source."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghostpir/capacity.go": "3602972a59c51bb711828701d32e9851817ecda4587b061e8e9d75136dd0180f",
    "core/ghostpir/budget.go": "435da64194d91fbba05a679765f51f0e23bfc8a3374e9fba37ef0cee2992ba43",
    "core/ghostpir/bulk.go": "28d2a95ca069bfd1b5d3b678a478ea943ef2b27d2eaa694f53e0251c7856e963",
    "core/ghostpir/server.go": "2d5b74eb7425ac15a5f88da9f051e6f89aed41426e34d0ce5e08575249c730f4",
    "core/ghostpir/snapshot.go": "c6d8b7d10878661da559e6337694b9c3be42fac385f0296ba2f6f838c4fa54ea",
    "core/ghostpir/database.go": "f7ca86e585814fe1ab9c3fa1f3ee0d1172e6c2f11a713251fdbeb357b55c2b6a",
    "eth/backend.go": "716b4f66c5451112c2bbbc66457f4b4278bd8ddfe1289c18833d7729e82a17fa",
    "eth/ghostrestore.go": "6b92171ae6871814159b8bd3826b17e56bbca706c5522730a8a5fa3100b140b8",
    "core/ghosttree/serve.go": "74c4d8f76b071721828ea3ac8e089285b733c9c57b4c4f005f9539016a4d770b",
    "core/ghosttree/sync.go": "5686e6f8ae7cd8e8b4f9e24bb587e36f73bdbe32a0626039270c0b785d1c4674",
    "core/ghosttree/history.go": "70d26fb8b0c77aec68cfd6ed829905524917c2db1bcfd3457177d52f25c2d84b",
    "core/ghosttree/tree.go": "d973e9cc4cd93c1c2181ed9dd5082374c712b3af6f992e672a144839a46921e7",
    "core/ghosttree/depth_32.go": "80164ffcb9ea6706ca824b8076880f712d4f060ed01c29c3f8aeba5879f8bde5",
    "core/rawdb/accessors_ghosttree_history.go": "43609016c99e521812c3e6b6726545861b24e08c7ca9234faaa294e562827fac",
}
TESTS = ("QuotaAccounting", "AnchorBounds", "RecordedAdmission", "NodeRestoreOptIn",
         "RestoreAdmissionBounds", "RestoreRefusesBeforeStateOrBuild", "RestoreCountsMatchHistory",
         "RestoreSharedComputeBudget", "RestoreServerAfterRestart",
         "BulkServerMalformedQueriesDoNotSpendTotalBudget",
         "BudgeterWindowRolloverRevalidatesClientAndBoundsMap")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the restore admission mapping for {name}")
    work.mkdir()
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({
        "Replace": {
            str(node / "core/ghostpir/quota_record_test.go"): str(HERE / "budget_test.go"),
            str(node / "core/ghosttree/quota_measure_test.go"): str(HERE / "count_test.go")
        }
    }))
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^Test(" + "|".join(TESTS) + ")$",
        "./core/ghosttree", "./core/ghostpir", "./eth"
    ], cwd=node, env={**os.environ, "GHOST_COUNT_RECORD": str(work)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    for name in ("BudgetRows.lean", "CountRows.lean"):
        if (work / name).read_bytes() != (HERE / name).read_bytes():
            raise SystemExit(f"Node results changed for {name}")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
