"""Link bounded restore admission to the selected node source."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/blockchain.go": "a99e28bd28875cb409aa82f10bf403275f99d29ef80cbeeafb655e10a1ec81be",
    "core/types/header_ghost.go": "41ed58d1b2fe7a5d25b76792b2fde7eff75b0cb2e0a050278d98e6ae0cac56f4",
    "core/restore_restart_test.go": "b68675db0dfad0f34b1ad42f6e37a9892111f91c953f16669c6d1148f4ea51b8",
    "cmd/geth/chaincmd.go": "e08b47e976302c32d97879e762b21a1482bfd5ae2cca9e8e6da463c458c66abd",
    "cmd/utils/flags.go": "2806842e6b5215c0c3ca82cba9bc3757fb4b5855d900eb62f215fb14b05ae998",
    "core/ghostpir/capacity.go": "3602972a59c51bb711828701d32e9851817ecda4587b061e8e9d75136dd0180f",
    "core/ghostpir/budget.go": "435da64194d91fbba05a679765f51f0e23bfc8a3374e9fba37ef0cee2992ba43",
    "core/ghostpir/bulk.go": "46a04507d60981173741bc7d1851cc95c664243c5e8d2293f165f979700a1ec9",
    "core/ghostpir/server.go": "2d5b74eb7425ac15a5f88da9f051e6f89aed41426e34d0ce5e08575249c730f4",
    "core/ghostpir/snapshot.go": "2ca6a41981f9ce37dcbee8035665c05de636fc37db29f1516c51277feeda05ae",
    "core/ghostpir/database.go": "f7ca86e585814fe1ab9c3fa1f3ee0d1172e6c2f11a713251fdbeb357b55c2b6a",
    "eth/backend.go": "716b4f66c5451112c2bbbc66457f4b4278bd8ddfe1289c18833d7729e82a17fa",
    "eth/ghostrestore.go": "6b92171ae6871814159b8bd3826b17e56bbca706c5522730a8a5fa3100b140b8",
    "core/ghosttree/serve.go": "4e951c0e4dfc392264eaf74ecb5cdeda7e896db85da2c6938665eccac24e7604",
    "core/ghosttree/sync.go": "5b10694b762480a84850afd04d67850103f52c47a7afd21428faea7a1c06cf03",
    "core/ghosttree/sync_window_test.go": "b6d196b4c7d2ca8be80397ffe14cca16bd8f3796c2a4fe264ba255557ca9e03d",
    "core/ghosttree/history.go": "a217b0c55b4ea96863a2faa21e6d569ba7f164185f0a9814f56d16c82368702a",
    "core/ghosttree/tree.go": "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    "core/ghosttree/depth_32.go": "80164ffcb9ea6706ca824b8076880f712d4f060ed01c29c3f8aeba5879f8bde5",
    "core/rawdb/accessors_ghosttree_history.go": "43609016c99e521812c3e6b6726545861b24e08c7ca9234faaa294e562827fac",
}
TESTS = ("QuotaAccounting", "AnchorBounds", "RecordedAdmission", "NodeRestoreOptIn",
         "RestoreAdmissionBounds", "RestoreRefusesBeforeStateOrBuild", "RestoreCountsMatchHistory",
         "RestoreSharedComputeBudget", "RestoreServerAfterRestart",
         "RestoreServerServesAfterRestart", "RestoreServerServesAfterImport",
         "SyncEmptyRunRecovery", "SyncEmptyRunRecordError", "SyncForkAcrossEmptyRuns",
         "SyncMissingNewHeaderKeepsPriorHistory", "SyncLastHeight",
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
        "./core", "./core/ghosttree", "./core/ghostpir", "./eth"
    ], cwd=node, env={**os.environ, "GHOST_COUNT_RECORD": str(work)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    imports = tuple(f"RestoreServerServesAfterImport/{h}" for h in (40, 59, 178))
    for test in TESTS + imports:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    for name in ("BudgetRows.lean", "CountRows.lean"):
        if (work / name).read_bytes() != (HERE / name).read_bytes():
            raise SystemExit(f"Node results changed for {name}")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
