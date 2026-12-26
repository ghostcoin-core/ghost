"""Compose the three prerequisite proofs and the compiled round-trip observation."""

import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
PREREQUISITES = {
    "statefinal": (
        "SlotValues SlotRules SlotReads SlotBatch SlotFlush ByteRules SlotBytes StateValues "
        "StateRules StateReady StateExecute StateHistory"
    ).split(),
    "statecopy": "CopyTypes CopyLayout CopyMaps CopyUpdates CopyHistory".split(),
    "pathrecovery": (
        "HistoryValues HistoryWire HistoryBytes HistoryLayout HistoryCodec DeltaValues "
        "DeltaRules DeltaRestore RecoveryRules Recovery RecoveryGuards HistoryTrim"
    ).split(),
}
MODULES = (
    "CommitRules RoundValues Ordinary RoundEmit RoundCopy RoundRun RoundOrder RoundCache Originals RoundLayout "
    "RoundTrip RoundWords RoundTrials RoundObserved RoundChecks RoundInstance"
).split()
GENERATED = {"CommitRules", "RoundObserved"}
REQUIRED = {"Ghost.RecoveryRoundtrip." + name for name in (
    "uniqueKeys uniqueSize uniqueOnce startReady pendingView pendingTrie emittedAction changedExact "
    "outputExact rooted separate emitTrace emitSupport emitSlot phaseTrace phaseSupport phaseCurrent "
    "phaseReady labelPresent inserted sortPresent keyPresent copiedKeys stagedKeys allRows allSlots "
    "traversed copiedTrace copyReady labelsEmit phaseLabels accountWritten changedSubset changedCount "
    "advance reached readCommitted stagedBytes changedOnce swapRows swapEmits emitOrder phaseOrder "
    "apartBatch apartPhase coldOutside cacheTransfer cacheCoverage deepExact deepRun transfer postValues originKnown oldAccount oldValue "
    "omittedValue rowKeys originals insertSorted insertCount sortedCount keysSorted keysFit keysCount "
    "orderedSlots wordSize slotSizeBound slotBytesBound streamSizes admissible linked storedHistory "
    "retainedBlock rewrap readRendered beforeRead recoveredRead roundTrip copiedPair exactWord wordNumber "
    "wordZero numericWords patchBound numericTrip pairTrip coverage copiedMaps committedMaps "
    "observedSlots fiveTables recoveredDisk allWords observedNumeric observedFits observedParent "
    "observedBacking observedEveryKey"
).split()}


def prerequisites(work):
    # The sibling runners must already have checked their own generated
    # rules, proofs and dependencies in this same isolated build.
    for sibling, names in PREREQUISITES.items():
        stage = work.parent / sibling
        for name in names:
            source = stage / f"{name}.lean"
            obj = stage / f"{name}.olean"
            require(source.read_bytes() == (HERE.parent / sibling / source.name).read_bytes(),
                    f"Different source for {sibling}/{name}")
            shutil.copyfile(obj, work / obj.name)


def compile_module(work, name):
    source = work / f"{name}.lean"
    original = HERE / source.name
    if name not in GENERATED:
        shutil.copyfile(original, source)
    require(source.read_bytes() == original.read_bytes(), f"Changed round trip module {name}")
    log = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", source.name],
                        work, LEAN_PATH=str(work))
    return bridge["check_axioms"](log, name)


def rejected(root, source, search):
    result = subprocess.run([*bridge["LEAN"], source], cwd=root, text=True,
                            env={**os.environ, "LEAN_PATH": search}, check=False,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode == 1, f"Expected Lean to reject {source}\n{result.stdout}")
    return result.stdout


def changed_maps(work):
    baseline = (HERE / "CommitRules.lean").read_text()
    variants = {
        "accounts": (".account a => fs.accountsOrigin a", ".account _ => none", "account"),
        "slots": (".slot a k => StateCopy.readNested fs.storagesOrigin a k", ".slot _ _ => none", "slot"),
        "cache": ("(t i).origin) origin", "(t i).pending) origin", None),
    }
    for name, (old, new, key) in variants.items():
        root = work / name
        search = os.pathsep.join((str(root), str(work)))
        actual = (root / "CommitRules.lean").read_text()
        require(actual != baseline and actual == baseline.replace(old, new), f"Check {name} projection")
        log = bridge["run"]([*bridge["LEAN"], "-o", "CommitRules.olean", "CommitRules.lean"],
                            root, LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {name}")
        if name == "cache":
            shutil.copyfile(HERE / "RoundCache.lean", root / "RoundCache.lean")
            log = rejected(root, "RoundCache.lean", search)
            require(log.count("error:") == 1 and "Tactic `rewrite` failed" in log
                    and "StateCopy.fill (fun i => (t i).origin) os StateCopy.emptyRows" in log
                    and "origin := StateCopy.fill (fun i => (t i).pending) os" in log,
                    f"Expected cacheTransfer to reject a different cache source.\n{log}")
            continue
        shutil.copyfile(HERE / "Originals.lean", root / "Originals.lean")
        log = rejected(root, "Originals.lean", search)
        require(log.count("error:") == 1 and "Tactic `rfl` failed" in log
                and f"case {key}\n" in log and f"⊢ commitRows fs (Key.{key} " in log,
                f"Expected transfer to fail for {name}.\n{log}")
    print("Rejected two missing origin maps and the changed live storage cache.")


def negatives(work):
    setup = """import RoundInstance
open Ghost.RecoveryRoundtrip Ghost.PathRecovery Ghost.StateCopy
def b : Base := ⟨7,fun k => if k = 3 then 127 else 0,[1],word⟩
def x : Batch := ⟨.trie,[(3,1),(3,128),(1,17),(4,19),(4,0)],[2]⟩
def y : Batch := ⟨.fallback,[(3,0),(1,19)],[3]⟩
def q := deepCopy b (phase b (start b) x) x.writes
def p := pair b x y
"""
    claims = (
        "changed (start b) x = [3,1,4]",
        "changed (start b) x = [3,3,1]",
        "output b (start b) x 3 = some [128]",
        "output b q y 3 = some []",
        "(q.obj.cells 4).origin = none",
        "(q.obj.cells 3).pending = some 128",
        "commitRows q.fields (.account 7) = some (some [2])",
        "commitRows q.fields (.slot 7 1) = none",
        "commitRows q.fields (.slot 7 4) = some none",
        "commitRows p.fields (.slot 7 3) = some (some [129,128])",
        "commitRows p.fields (.slot 7 1) = some (some [17])",
        "current id b.values p.fields (.slot 7 3) = some [127]",
        "keys b p = [3,1]",
        "keys b p = [1,1,3,3]",
        "(row b p).old = [3]",
        "(row b p).slots = [⟨1,[17]⟩,⟨3,[127]⟩]",
        "(row b p).slots = [⟨1,[]⟩,⟨3,[]⟩]",
        "readSlot (post (fun _ => none) b p) 7 3 = some (word 127)",
        "readSlot (parent (fun _ => none) b) 7 3 = some (word 0)",
        "observed.original = observed.committed",
        "observed.history.slotData = [19,130,2,0]",
        "observed.history.slotIndex.length = 2 * slotWidth",
        "observed.copied.origins = observed.final.current",
    )
    test = "WrongRecovery.lean"
    (work / test).write_text(setup + "".join(f"example : {c} := by decide\n" for c in claims))
    log = rejected(work, test, str(work))
    first = len(setup.splitlines()) + 1
    failures = re.findall(r"^WrongRecovery\.lean:(\d+):\d+: error: Tactic `decide` proved that the proposition",
                          log, re.MULTILINE)
    require(sorted(map(int, failures)) == list(range(first, first + len(claims)))
            and log.count("error:") == log.count("is false") == len(claims),
            f"Unexpected negative round trip result.\n{log}")
    print(f"Rejected {len(claims)} false round trip claims.")


def main(work):
    prerequisites(work)
    names = set()
    for module in MODULES:
        names.update(compile_module(work, module))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_maps(work)
    negatives(work)
    print(f"Checked {len(names)} copied-state round trip results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
