"""Extract the archive policy, check syntax and record the linked Go implementation."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CMD = "cmd/utils/cmd.go"
ERA = "internal/era/era.go"
PINS = {
    CMD: "ed3958b5341333e1500cb4a8878df509846d9590503aee6662f8d4eec1e27c43",
    "cmd/utils/history_test.go": "b52af764a7f977a71236de38a0fd6f07cb4836c38e3a6a7a402e9ef041379d5f",
    ERA: "b19a6d5dae43dffea65417ae134d3729dd160d86e4d0d8a65507d75fdf290777",
}

UNSUPPORTED = (
    ("append(b.blocks, block)", "append(b.blocks, nil)"),
    ("append(b.groups, receipts)", "append(b.groups, nil)"),
    ("b.size += size", "b.size = size"),
    ("len(b.blocks) == 0", "len(b.blocks) <= 1"),
    ("InsertHeaderChain([]*types.Header{block.Header()}", "InsertHeaderChain([]*types.Header{}"),
    ("status != core.CanonStatTy", "status == core.CanonStatTy"),
    ("b.chain.CurrentSnapBlock().Hash() != last.Hash()", "b.chain.CurrentSnapBlock().Hash() != first.Hash()"),
    ("b.groups[:0], 0", "b.groups[:0], b.size"),
    ("len(checksums) != len(entries)", "len(checksums) < len(entries)"),
    ("checksums[i]; have != want", "checksums[0]; have != want"),
    ("e.Count() > uint64(era.MaxEra1Size)", "e.Count() >= uint64(era.MaxEra1Size)"),
    ("n != it.Number()", "n < it.Number()"),
    ("i != 0 || seen != 0", "i != 0 && seen != 0"),
    ("parent.NumberU64() == math.MaxUint64", "parent.NumberU64() == 0"),
    ("block.ParentHash() != parent.Hash()", "block.ParentHash() == parent.Hash()"),
    ("td.Add(td, block.Difficulty())", "td.Set(block.Difficulty())"),
    ("stored.Cmp(td) != 0", "stored.Cmp(td) < 0"),
    ("!= block.TxHash()", "== block.TxHash()"),
    ("!= block.UncleHash()", "== block.UncleHash()"),
    ("!= block.ReceiptHash()", "== block.ReceiptHash()"),
    ("len(receipts) != len(block.Transactions())", "len(receipts) > len(block.Transactions())"),
    ("size += uint64(receipt.Size())", "size = uint64(receipt.Size())"),
    ("seen != e.Count()", "seen > e.Count()"),
    ("return batch.flush()", "return nil"),
    ("step == 0 || step >", "step == 0 && step >"),
    ("n := first + j", "n := first"),
    ("i += step {", "i++ {"),
    ("io.MultiWriter(f, h)", "f"),
    ("if closeErr != nil", "if closeErr == nil"),
    ("os.Rename(temp, path.Join(dir, name))", "os.Rename(temp, name)"),
    ('os.Rename(temp, path.Join(dir, "checksums.txt"))', 'os.Rename(temp, "checksums.txt")'),
)
CHANGES = {
    "blocks": (CMD, "historyBatchBlocks = 128", "historyBatchBlocks = 64"),
    "budget": (CMD, "historyBatchBytes  = 8", "historyBatchBytes  = 4"),
    "file": (ERA, "MaxEra1Size = 8192", "MaxEra1Size = 4096"),
    "cutoff": (CMD, "b.groups, math.MaxUint64", "b.groups, 2^64-1"),
    "early": (CMD, "size > historyBatchBytes-b.size", "size >= historyBatchBytes-b.size"),
    "full": (CMD, "len(b.blocks) == historyBatchBlocks", "len(b.blocks) > historyBatchBlocks"),
    "exact": (CMD, "b.size >= historyBatchBytes", "b.size > historyBatchBytes"),
    "stride": (CMD, "j < step &&", "j <= step &&"),
    "inclusive": (CMD, "j <= last-first", "j < last-first"),
    "last": (CMD, "last-i < step", "last-i <= step"),
    "snap": (CMD, "head := max(bc.CurrentBlock()", "head := min(bc.CurrentBlock()"),
}


def controls(work, root, extractor):
    def change(path, before, after):
        p = root / path
        original = p.read_text()
        if original.count(before) != 1:
            raise SystemExit(f"Expected unique archive control: {before}")
        try:
            p.write_text(original.replace(before, after))
            return subprocess.run([extractor, root], text=True, capture_output=True, check=False)
        finally:
            p.write_text(original)

    for mutation in UNSUPPORTED:
        result = change(CMD, *mutation)
        if result.returncode != 1 or "unsupported history syntax:" not in result.stderr:
            raise SystemExit(f"Unrecognized projection control: {mutation}")
    for name, mutation in CHANGES.items():
        result = change(*mutation)
        if result.returncode or result.stdout == (work / "EraLayout.lean").read_text():
            raise SystemExit(f"Mutation not translated: {name}. {result.stderr}")
        output = work / name / "EraLayout.lean"
        output.parent.mkdir(exist_ok=True)
        output.write_text(result.stdout)
    print(f"Rejected {len(UNSUPPORTED)} source changes and translated {len(CHANGES)} controls.")


def measured(values):
    lines = ["import EraTypes", "", "namespace Ghost.EraArchive", "",
             "def samples : List (List Nat × Nat × Nat × Nat × Nat) := ["]
    rows = []
    for sample in values.pop("Samples"):
        sizes = json.dumps(sample["Sizes"])
        rows.append(f"  ({sizes}, {sample['Head']}, {sample['Syncs']}, {sample['Bytes']}, {sample['Pending']})")
    lines.extend([",\n".join(rows) + "]", ""])
    for name, value in values.items():
        kind = "Bool" if type(value) is bool else "List Nat" if type(value) is list else "Nat"
        lines.append(f"def actual{name} : {kind} := {json.dumps(value)}")
    return "\n".join(lines + ["", "end Ghost.EraArchive", ""])


def project(node, work):
    if work == HERE:
        raise SystemExit("Use an isolated archive work directory")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        for path, pin in PINS.items():
            dest = root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(node / path, dest)
            if sha256(dest.read_bytes()).hexdigest() != pin:
                raise SystemExit(f"Review archive changes to {path}")
        extractor = root / "extract"
        subprocess.run(["go", "build", "-o", extractor, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        layout = work / "EraLayout.lean"
        layout.write_bytes(subprocess.check_output([extractor, root]))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Changed archive policy projection")
        controls(work, root, extractor)

    dest = node / "cmd/utils/era_projection_test.go"
    if dest.exists():
        raise SystemExit("Archive overlay already present")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(dest): str(HERE / "record_test.go")}}))
    observations = work / "rows.json"
    observations.unlink(missing_ok=True)
    run = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-timeout=5m", "-overlay", overlay,
        "-run", "^Test(ArchiveObservation|History.*)$", "-v", "./cmd/utils",
    ], cwd=node, env={**os.environ, "GHOST_ERA_RESULTS": str(observations)},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    print(run.stdout, end="")
    for name in ("ArchiveObservation", "HistoryBatchLimit", "HistoryBatchBytes", "HistoryImportAndExport",
                 "HistoryRecordChecks", "HistoryStartingState", "HistoryOutputErrors", "HistoryFailedSync"):
        if run.returncode or f"--- PASS: Test{name} (" not in run.stdout:
            raise SystemExit(f"Missing passing archive check: {name}")
    rows = work / "EraMeasured.lean"
    rows.write_text(measured(json.loads(observations.read_text())))
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed compiled archive results")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
