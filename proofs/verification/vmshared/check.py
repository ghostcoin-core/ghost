"""Check the shared account calls, rollback, settlement and journal proofs."""

import os
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
stateful = runpy.run_path(str(HERE.parent / "vmstateful/check.py"))
flow = stateful["flow"]
bridge, examples = flow["bridge"], flow["examples"]
require, compile_module = bridge["require"], flow["compile_module"]
PREREQUISITES = tuple(name for name in stateful["MODULES"]
                      if name not in ("StatefulObserved", "StatefulChecks", "StatefulEvidence"))
MODULES = (
    "SharedTable SharedContext SharedFrame SharedReplay SharedBridge SharedLocal SharedJournal "
    "SharedRevisions SharedReadback SharedFees SharedTrials SharedSeed SharedObserved SharedChecks SharedEvidence"
).split()
GENERATED = {"SharedTable", "SharedObserved"}
REQUIRED = {"Ghost.VMShared." + name for name in (
    "handlerExact entered routed codeOwner callContext sharedSlots funded grantSplit canonical "
    "senderDiff seedMirror initialPayer prepared peerReady targetAddress inspectState inspectPayer "
    "callback parentStep flagBranch continuation childFault callerBoundary childBoundary childLogs "
    "emitter logBound replayed outerBoundary replayUnique prior callDebit charge combinedBound "
    "parentOrder logCharges orderedLogs finished receiptState database localStore localHandler localStep "
    "localWalk localPlay single noRevision pay Kept.edits beforeCall markEntry noSend invokeBody "
    "failedChild sharedMirror resumed startChild memoryReady childDebit counterReady resumeReady "
    "retainedSlots settle publicAccount balanceTotal verified compiledJournal codeUnchanged "
    "sharedContext scopeOwner failedInner failedOuter conserved beforeSnapshot childRevisions "
    "finalRevisions revisionTrace counts outcomes contexts changes errors outerErrors branches "
    "compiled correspondence unique"
).split()}


def prerequisites(work, checked=None):
    # Standalone nested runs already compiled the frame and call modules
    # in vmstateful. Check their sources again before copying any objects.
    root = work.parent / "vmstateful"
    if checked is not None and not root.is_dir():
        root = checked
    stateful["prerequisites"](work, root)
    reuse = all((root / f"{name}.olean").is_file() and (root / f"{name}.lean").is_file()
                for name in PREREQUISITES)
    print(f"{'Reusing' if reuse else 'Rebuilding'} {len(PREREQUISITES)} stateful call prerequisites.")
    for name in PREREQUISITES:
        source = stateful["HERE"] / f"{name}.lean"
        dest = work / source.name
        if name != "StatefulTable":
            shutil.copyfile(source, dest)
        require(dest.read_bytes() == source.read_bytes(), f"Changed prerequisite {name}")
        if reuse:
            require((root / source.name).read_bytes() == source.read_bytes(),
                    f"Different checked stateful module {name}")
            shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")
        else:
            compile_module(work, name)


FIXTURE = flow["calls"]["FIXTURE"]


def changed_sources(work):
    # No theorem about the original call or storage rules is imported.
    setup = "import CallRules\nimport StoreRules\n" + FIXTURE
    cases = {
        "stipend": ("CallRules", "stipend : Nat := 2300", "stipend : Nat := 2301",
                    "bonus .callCode a = 2300"),
        "output": ("CallRules", "writeRevert := true", "writeRevert := false",
                   "(resume .callCode x).memory = [1,11,12,4]"),
        "clear": ("StoreRules", "cleanReset + 1900", "cleanReset + 1901",
                  "(storeQuote 9 9 0 false).add = 4800"),
        "sentry": ("StoreRules", "sentry : Nat := 2300", "sentry : Nat := 2301",
                   "(checkStore 2301 0 0 0 true).isSome = true"),
    }
    examples(work, "Baseline.lean", setup, [c[-1] for c in cases.values()], str(work), True)
    for label, (module, old, new, claim) in cases.items():
        root = work / label
        search = os.pathsep.join((str(root), str(work)))
        source = f"{module}.lean"
        baseline = (HERE.parent / "vmcalls" / source).read_text()
        actual = (root / source).read_text()
        require(baseline.count(old) == 1 and actual == baseline.replace(old, new),
                f"Check {label} projection")
        log = bridge["run"]([*bridge["LEAN"], "-o", f"{module}.olean", source], root, LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {label}")
        examples(root, "Mutation.lean", setup, [claim], search)
    print(f"Rejected {len(cases)} changed shared call projections.")


def negatives(work):
    setup = """import SharedEvidence
open Ghost.VMShared
open Ghost.VMFlow (addressLabel)
def seen (i : Nat) (expects : Output → Bool) :=
  (observed[i]?.map (fun t => expects t.observed)).getD false
def changed (i : Nat) (edit : Trial → Trial) :=
  (observed[i]?.map (fun t => check (edit t))).getD false
def early : Revisions := ⟨10,[3,6]⟩
"""
    claims = (
        "handlers.contains 241",
        "handlers.contains 250",
        "handlers.contains 242 = false",
        "handlers.contains 244 = false",
        "inherited .callCode",
        "inherited .delegate = false",
        "localOnly (.scope false .skip)",
        "localOnly (.pair .skip (.scope true (.edit (.address 9))))",
        "localOnly (.edit (.slot 1 2)) = false",
        "(layout early true true).ids = [3,6,11,10]",
        "(layout early true false).ids = [3,6,11]",
        "(layout early false true).ids = [3,6,11]",
        "(layout early false false).ids = []",
        "(layout early false false).next = 10",
        "(layout early true false).next = 11",
        "changed 0 (fun t => {t with cuts := {t.cuts with parent := 1}})",
        "changed 0 (fun t => {t with cuts := {t.cuts with inner := 1}})",
        "changed 1 (fun t => {t with cuts := {t.cuts with rest := 0}})",
        "changed 1 (fun t => {t with amount := 9})",
        "changed 1 (fun t => {t with observed := {t.observed with last := t.observed.prior}})",
        "changed 2 (fun t => {t with observed := {t.observed with scope := {t.observed.scope with amount := 5}}})",
        "seen 0 (fun o => o.report.callback.call.gas == 57300)",
        "seen 1 (fun o => o.report.gas == 92297)",
        "seen 2 (fun o => o.scope.address == 0x1031)",
        "seen 2 (fun o => o.scope.code == addressLabel 22)",
        "seen 2 (fun o => o.scope.caller == addressLabel 21)",
        "seen 2 (fun o => o.scope.amount == 5)",
        "seen 2 (fun o => o.report.callback.call.gas == 55000)",
        "seen 2 (fun o => o.report.final.child.balance == 123)",
        "seen 2 (fun o => o.report.final.parent.balance == 0)",
        "seen 3 (fun o => o.scope.caller == addressLabel 22)",
        "seen 3 (fun o => o.scope.amount == 0)",
        "seen 3 (fun o => o.report.callback.call.gas == 57300)",
        "seen 3 (fun o => o.report.callback.call.value == 82)",
        "seen 3 (fun o => o.report.entries.any (fun l => l.address == 0x1031))",
        "seen 3 (fun o => o.report.entries.any (fun l => l.index == 0))",
        "seen 3 (fun o => o.report.entries.any (fun l => l.address == addressLabel 21))",
        "seen 4 (fun o => o.report.response == [103,0])",
        "seen 5 (fun o => o.report.response == [0,0])",
        "seen 6 (fun o => o.report.final.parent.words == [0,7,0])",
        "seen 7 (fun o => o.report.final.parent.words == [0,7,77])",
        "seen 8 (fun o => o.report.entered.parent.temp == [0,0,0])",
        "seen 8 (fun o => o.report.exited.parent.temp == [32,0,0])",
        "seen 8 (fun o => o.report.exited.child.temp == [99,0,0])",
        "seen 8 (fun o => o.report.exited.parent.words == [0,7,0])",
        "seen 9 (fun o => o.report.exited.child.words == [9,0,99])",
        "seen 9 (fun o => o.report.final.child.warm == o.report.final.parent.warm)",
        "seen 9 (fun o => o.report.counter == 4800)",
        "seen 10 (fun o => o.report.final.refund == 7600)",
        "seen 11 (fun o => o.report.final.parent == o.report.exited.parent)",
        "seen 12 (fun o => o.report.counter == 7600)",
        "seen 13 (fun o => o.report.counter == 4800)",
        "seen 14 (fun o => o.report.counter == 0)",
        "seen 15 (fun o => o.report.durable.words == [0,7,99])",
        "seen 16 (fun o => o.report.exited.parent.words == [9,0,99])",
        "seen 16 (fun o => !o.report.exited.marked)",
        "seen 16 (fun o => o.returned.revisions.ids == [0,1])",
        "seen 17 (fun o => o.report.exited.refund == 7600)",
        "seen 17 (fun o => o.report.callback.call.child.left == 0)",
        "seen 17 (fun o => o.report.response.isEmpty)",
        "seen 18 (fun o => o.report.callback.call.child.left != 0)",
        "seen 18 (fun o => o.report.response == [103,0])",
        "seen 19 (fun o => o.report.counter == 4800)",
        "seen 20 (fun o => o.report.inner == .stop)",
        "seen 21 (fun o => o.report.callback.call.gas == 4604)",
        "seen 22 (fun o => o.report.inner == .noGas)",
        "seen 23 (fun o => o.report.callback.call.child.left == 0)",
        "seen 24 (fun o => o.report.final.parent.words == [9,0,99])",
        "seen 24 (fun o => o.report.final == o.report.exited)",
        "seen 24 (fun o => o.report.entries.length == 3)",
        "seen 25 (fun o => o.report.left == 0)",
        "seen 25 (fun o => o.returned.revisions.ids == [0])",
        "seen 25 (fun o => o.last.revisions.ids == [0,1])",
        "seen 26 (fun o => o.report.left != 0)",
        "seen 27 (fun o => o.report.counter == 7600)",
        "seen 28 (fun o => o.last.revisions.next == 0)",
        "seen 29 (fun o => o.returned.payer == o.last.payer)",
        "seen 30 (fun o => o.report.status)",
        "seen 31 (fun o => o.report.why == .reverted)",
        "seen 32 (fun o => !o.report.status)",
        "seen 33 (fun o => o.report.entries.length == 2)",
        "seen 34 (fun o => o.report.status)",
        "seen 35 (fun o => o.report.why == .badJump)",
        "seen 36 (fun o => o.report.inner == .stop)",
        "seen 37 (fun o => o.report.callback.call.child.left != 0)",
        "seen 38 (fun o => o.report.callback.call.gas == 67835)",
        "seen 39 (fun o => o.report.callback.call.gas == 65535)",
    )
    test = work / "WrongSharedCall.lean"
    test.write_text(setup + "".join(f"example : ¬ ({claim}) := by decide +kernel\n" for claim in claims))
    log = bridge["run"]([*bridge["LEAN"], test.name], work, LEAN_PATH=str(work))
    require(not log.strip(), "Unexpected negative control output")
    print(f"Refuted {len(claims)} false shared call claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected shared call modules")
    prerequisites(work)
    names = set()
    for name in MODULES:
        source = work / f"{name}.lean"
        original = HERE / source.name
        if name not in GENERATED:
            shutil.copyfile(original, source)
        require(source.read_bytes() == original.read_bytes(), f"Changed shared call module {name}")
        names.update(compile_module(work, name))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost shared call results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
