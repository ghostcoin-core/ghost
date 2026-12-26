"""Check the kernel proofs and real call sequences for the ordinary two-account profile."""

import os
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parent / "vmrevisions/check.py"))
bridge, examples = prior["bridge"], prior["examples"]
require, compile_module = prior["require"], prior["compile_module"]
MODULES = (
    "SiblingSlots SiblingFrame SiblingLedger SiblingReplay SiblingStates SiblingWarm SiblingRevisions "
    "SiblingGas SiblingLogs SiblingUnique SiblingTrials SiblingObservation SiblingObserved "
    "SiblingChecks SiblingEvidence SiblingDispatch SiblingRetention"
).split()
REQUIRED = {"Ghost.VMSiblings." + name for name in (
    "holds unpack unpacked packedCell packedRead activeRead packedPrice rotate priced "
    "startReady debitCall childHolds readyAgain failure static "
    "storageBase ordinary dispatch markedPeer enter exitChild returned "
    "cleanRead firstReady firstMatch replayed "
    "Visit.atSite Visit.advance Verified.complete Verified.readback Verified.executed Visit.failed "
    "Kept.same Kept.trans editWarm retainedWarm Visit.warm Verified.warmSites laterWarm "
    "Visit.suffix Visit.progress Verified.progress Verified.layout "
    "Visit.paid Visit.refunded Verified.charge Verified.bound Verified.gasOrder settle "
    "logIndex logReferences Turn.resumed Visit.grows Verified.logsGrow Verified.lower Verified.emitter "
    "Verified.childLog parentLog head notTerminal unique inputOnly "
    "inspectMatch Visit.charged Visit.passage Verified.samples "
    "counts retained reused repeated exceptional compiled "
    "canonical correspondence replayUnique prepared Agrees.warm Agrees.fee Agrees.database "
    "Visit.instruction Verified.stream callOrder compiledStream "
    "Visit.keptSlots Verified.hotKeys Agrees.hotKeys Visit.passive Verified.passive Verified.afterVisit "
    "Readback.lastSuccess Agrees.lastSuccess"
).split()}


def prerequisites(work):
    # The standalone journal job already rebuilt the missing ancestors
    # in vmrevisions. Check every source before reusing an object there.
    root = work.parent / "vmrevisions"
    prior["prerequisites"](work, root)
    reuse = all((root / f"{name}.olean").is_file() and (root / f"{name}.lean").is_file()
                for name in prior["MODULES"])
    print(f"{'Reusing' if reuse else 'Rebuilding'} {len(prior['MODULES'])} journal prerequisites.")
    for name in prior["MODULES"]:
        source = prior["HERE"] / f"{name}.lean"
        dest = work / source.name
        if name != "RevisionObserved":
            shutil.copyfile(source, dest)
        require(dest.read_bytes() == source.read_bytes(), f"Changed prerequisite {name}")
        if reuse:
            require((root / source.name).read_bytes() == source.read_bytes(),
                    f"Different checked journal module {name}")
            shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")
        else:
            compile_module(work, name)


def changed_sources(work):
    # Check the emitted arithmetic without importing an original price theorem.
    setup = "import StoreRules\nopen Ghost.VMCalls\n"
    cases = {
        "clear": ("cleanReset + 1900", "cleanReset + 1901", "(storeQuote 11 11 0 false).add = 4800"),
        "sentry": ("sentry : Nat := 2300", "sentry : Nat := 2301", "(checkStore 2301 0 0 0 true).isSome = true"),
        "reset": ("5000 - coldLoad", "5001 - coldLoad", "(storeQuote 11 71 11 true).restore = 2800"),
        "set": ("cleanSet : Nat := 20000", "cleanSet : Nat := 20001", "(storeQuote 0 71 0 true).restore = 19900"),
    }
    examples(work, "Baseline.lean", setup, [c[-1] for c in cases.values()], str(work), True)
    baseline = (work / "StoreRules.lean").read_text()
    for label, (old, new, claim) in cases.items():
        root = work / label
        search = os.pathsep.join((str(root), str(work)))
        actual = (root / "StoreRules.lean").read_text()
        require(baseline.count(old) == 1 and actual == baseline.replace(old, new),
                f"Check {label} projection")
        log = bridge["run"]([*bridge["LEAN"], "-o", "StoreRules.olean", "StoreRules.lean"],
                            root, LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {label}")
        examples(root, "Mutation.lean", setup, [claim], search)
    print(f"Rejected {len(cases)} changed storage charges.")


def negatives(work):
    setup = """import SiblingEvidence
open Ghost.VMSiblings
def seen (i : Nat) (test : Observed → Bool) :=
  (observed[i]?.map (fun t => test t.observed)).getD false
def atCall (i j : Nat) (test : Call → Bool) :=
  seen i (fun o => (o.calls[j]?.map test).getD false)
def changed (i : Nat) (f : Trial → Trial) :=
  (observed[i]?.map (fun t => check (f t))).getD false
"""
    claims = (
        "changed 0 (fun t => {t with cuts := []})",
        "changed 0 (fun t => {t with cuts := (18,40)::t.cuts.tail})",
        "changed 0 (fun t => {t with cuts := (19,39)::t.cuts.tail})",
        "changed 0 (fun t => {t with guest := []})",
        "changed 0 (fun t => {t with gas := 20})",
        "changed 0 (fun t => {t with intrinsic := 0})",
        "changed 0 (fun t => {t with cuts := t.cuts.dropLast})",
        "changed 1 (fun t => {t with stop := t.stop + 1})",
        "changed 0 (fun t => {t with observed := {t.observed with calls := t.observed.calls.reverse}})",
        "seen 0 (fun o => o.endState.live.map (·.id) == [0,1,2])",
        "seen 0 (fun o => o.endState.live.map (·.journalIndex) == [0,7,15])",
        "seen 0 (fun o => o.gas == 99344)",
        "seen 0 (fun o => o.cumulative == o.gas)",
        "seen 0 (fun o => o.counter == 0)",
        "seen 0 (fun o => o.entries.length == 3)",
        "atCall 0 0 (fun c => c.entered.child.warm.head? == some true)",
        "atCall 0 0 (fun c => c.exited.child.temp.head? == some 0)",
        "atCall 0 1 (fun c => c.outer.live == c.inner.live)",
        "atCall 0 1 (fun c => c.exited.child.words.head? == some 93)",
        "atCall 0 1 (fun c => c.exited.child.temp.head? == some 93)",
        "atCall 0 1 (fun c => c.memory.take 4 == [2,93,11,0])",
        "atCall 0 1 (fun c => c.response.isEmpty)",
        "atCall 0 2 (fun c => c.response == [11,0])",
        "atCall 0 2 (fun c => c.outer.next == 3)",
        "seen 1 (fun o => o.status)",
        "seen 1 (fun o => o.endState.next == 1)",
        "seen 1 (fun o => o.endState.size == 0)",
        "seen 1 (fun o => !o.endState.live.isEmpty)",
        "seen 1 (fun o => o.durable.slots.head? == some 71)",
        "seen 1 (fun o => !o.entries.isEmpty)",
        "seen 1 (fun o => o.counter == 2800)",
        "atCall 2 0 (fun c => !c.exited.marked)",
        "atCall 2 0 (fun c => c.exited.child.warm.head? == some true)",
        "atCall 2 1 (fun c => c.entered.child.warm.head? == some true)",
        "atCall 2 1 (fun c => c.exited.child.warm.head? == some false)",
        "atCall 2 2 (fun c => !c.entered.marked)",
        "atCall 2 3 (fun c => c.response == [11,0])",
        "atCall 3 0 (fun c => c.entered.child.warm[1]? == some false)",
        "atCall 3 0 (fun c => c.exited.refund == 4800)",
        "atCall 3 1 (fun c => c.exited.refund != c.entered.refund)",
        "atCall 3 1 (fun c => c.exited.child.words.head? == some 88)",
        "atCall 3 2 (fun c => c.exited.refund == 7600)",
        "seen 3 (fun o => o.counter == 2800)",
        "atCall 4 1 (fun c => !c.protection)",
        "atCall 4 1 (fun c => c.exited.child.words.head? == some 0)",
        "atCall 4 1 (fun c => c.outer.target != c.inner.target)",
        "atCall 4 2 (fun c => c.response == [0,0])",
        "atCall 5 1 (fun c => c.exited.refund == 7600)",
        "atCall 5 2 (fun c => c.outer.target != c.inner.target)",
        "atCall 5 3 (fun c => c.exited.refund == 2800)",
        "atCall 5 4 (fun c => c.response == [71,71])",
        "seen 5 (fun o => o.durable.slots.head? == some 71)",
        "atCall 6 1 (fun c => c.why.success)",
        "atCall 6 1 (fun c => c.protection)",
        "atCall 6 1 (fun c => c.exited.child.words.head? == some 13)",
        "atCall 6 3 (fun c => c.response == [11,0])",
        "seen 7 (fun o => o.remaining != 0)",
        "seen 7 (fun o => o.counter == 5600)",
        "seen 7 (fun o => o.gas == 98000)",
        "seen 7 (fun o => o.endState.size == 18)",
        "seen 7 (fun o => !o.endState.live.isEmpty)",
        "seen 7 (fun o => o.final.child.temp.head? == some 11)",
        "seen 7 (fun o => !o.entries.isEmpty)",
    )
    test = work / "WrongSibling.lean"
    test.write_text(setup + "".join(f"example : ¬ ({claim}) := by decide +kernel\n" for claim in claims))
    log = bridge["run"]([*bridge["LEAN"], test.name], work, LEAN_PATH=str(work))
    require(not log.strip(), "Unexpected negative control output")
    print(f"Refuted {len(claims)} false sibling claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected sibling modules")
    prerequisites(work)
    names = set()
    for name in MODULES:
        source = work / f"{name}.lean"
        original = HERE / source.name
        if name != "SiblingObserved":
            shutil.copyfile(original, source)
        require(source.read_bytes() == original.read_bytes(), f"Changed sibling module {name}")
        names.update(compile_module(work, name))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost sibling results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
