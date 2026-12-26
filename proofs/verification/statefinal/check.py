"""Compile storage proofs and reject changed rules and false outcomes."""

import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = (
    "SlotValues SlotRules SlotReads SlotBatch SlotFlush ByteRules SlotBytes StateValues StateRules "
    "StateReady StateExecute StateHistory StateOrigin StateTrials StateObserved StateChecks "
    "StateCalls StateExecuted StateCallChecks StateWire StateWireData StateWireChecks"
).split()
GENERATED = {"SlotRules", "StateRules", "ByteRules", "StateObserved", "StateExecuted", "StateWireData"}
REQUIRED = {"Ghost.StateFinal." + name for name in (
    "Reach.refl Reach.trans oneKey overwrite identical write batch undoStep revertBatch unrelated lastWins "
    "trimPart trimmed nonzero lowSingle shortHeader splitEncoded wordRoundtrip actionEncoding flushBytes "
    "finalGood finalValue finalIdempotent updateFinal firstValue pendingFlush flush flushRead flushAgain "
    "Stable.refl Stable.trans Stable.committed cachedOrigin warmed committedRead latestRead readOrder "
    "coldRead putGood writeExact signedCalls signedCoverage inFlight sampled callResult finalPair stepCount "
    "diskTrie diskSnapshot diskFallback finish transaction readback finalRead reverted selfDestruct resurrect "
    "rootLive rootDeleted root rootTwice openedImage commit commitRead step history everyRead backendAgreement "
    "insertCommit freshBase resetBase keepBase finishBase txBase rootBase blockBase hashOrigin limitedOrigin "
    "pathOrigin blockOrigin freshWell clearedGood removed newObject preparation preserved kept quietBatch "
    "replayHead compiledBytes compiledOrigin"
).split()}


def compile_module(work, name, source=HERE):
    path = work / f"{name}.lean"
    original = source / path.name
    if name not in GENERATED:
        shutil.copyfile(original, path)
    require(path.read_bytes() == original.read_bytes(), f"Changed storage module {name}")
    output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                           work, LEAN_PATH=str(work))
    return bridge["check_axioms"](output, name)


def drift(work):
    changed = work / "modified"
    original = (HERE / "SlotRules.lean").read_text()
    actual = (changed / "SlotRules.lean").read_text()
    require(actual == original.replace("if old.value = v", "if old.value ≠ v"),
            "Expected exactly an inverted storage no-op guard")
    compile_module(changed, "SlotValues")
    compile_module(changed, "SlotRules", changed)
    shutil.copyfile(HERE / "SlotReads.lean", changed / "SlotReads.lean")
    result = subprocess.run([*bridge["LEAN"], "SlotReads.lean"], cwd=changed, text=True,
                            env={**os.environ, "LEAN_PATH": str(changed)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == 1 and result.stdout.count("error: Application type mismatch") == 2 and
            "previous := none }.previous = some (latest s)" in result.stdout and
            "if latest s = v then none else some (latest s)" in result.stdout,
            f"Expected writeExact to reject changed no-op guard, got {result.stdout}")
    print("The write theorem rejected the inverted Go no-op guard.")


def negatives(work):
    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    claims = {
        "Dirty": "(nodeGet .trie false cell).value = 12",
        "Pending": "(nodeCommitted .trie false cell).value = 13",
        "Zero": "(nodeCommitted .trie false {cell with pending := some 0}).value = 11",
        "Cleared": "(nodeCommitted .snapshot true {base := 17}).value = 17",
        "Noop": "(nodeSet .trie false cell 13).previous = some 13",
        "Undo": "get .trie (nodeTx .trie callSeed {writes := [(1,3),(1,4)],reverted := true}) 1 = 3",
        "Final": "(nodeFinal cell).pending = some 12",
        "Delete": "(nodeUpdate {cell with dirty := some 0}).2 = .store 0",
        "NetZero": "(nodeUpdate {cell with dirty := some 11}).2 = .remove",
        "First": "(nodeUpdate {cell with first := some 8}).1.first = some 11",
        "Path": "(nodeOrigin true true false {base := 8,first := some 0}).2 = some 0",
        "Limit": "(nodeOrigin true true true cell).1 = false",
        "Recreate": "get .trie (nodeTx .trie callSeed {create := true,writes := [(1,3)]}) 2 = 510",
        "Pruned": "(nodeTx .trie callSeed {touched := true,clearEmpty := true,empty := true}).live = true",
        "Root": "((nodeRoot (nodeTx .trie callSeed {writes := [(1,9)]})).cells 1).trie = 17",
        "Commit": "get .trie (nodeCommit (nodeTx .trie callSeed {writes := [(1,0)]})) 1 = 17",
        "Singleton": "encodeShort [128] = [128]",
        "Trailing": "splitShort [1,2] = some [1]",
        "Prefix": "splitShort [129,1] = some [1]",
        "FailedCall": "get .trie (nodeTx .trie callSeed (callTx (3,4,5,1))) 1 = 5",
    }
    for name, claim in claims.items():
        test = f"Wrong{name}.lean"
        (bad / test).write_text(
            "import StateCalls\nimport StateOrigin\nimport SlotBytes\nopen Ghost.StateFinal\n"
            "def cell : Slot := ⟨11,11,some 11,some 12,some 13,none,none⟩\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, claim)
    print(f"Rejected {len(claims)} false storage claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected storage modules")
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(REQUIRED == seen, f"Changed storage results {sorted(REQUIRED ^ seen)}")
    drift(work)
    negatives(work)
    print(f"Checked {len(seen)} storage finalization results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
