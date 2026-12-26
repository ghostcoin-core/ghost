"""Check the stateful calls, rollback, settlement and journal proofs."""

import os
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
flow = runpy.run_path(str(HERE.parent / "vmflow/check.py"))
bridge, examples = flow["bridge"], flow["examples"]
require, compile_module = bridge["require"], flow["compile_module"]
PREREQUISITES = flow["MODULES"][:flow["MODULES"].index("FlowTrials") + 1]
MODULES = (
    "StatefulTable StatefulSlots StatefulProgress StatefulOwnership StatefulWalk StatefulFrame "
    "StatefulCall StatefulTransfer StatefulJournal StatefulReplay StatefulStatic StatefulBridge "
    "StatefulBudget StatefulLogs StatefulReadback StatefulTrials StatefulObserved StatefulInspect "
    "StatefulChecks StatefulEvidence StatefulBranches StatefulFlag"
).split()
GENERATED = {"StatefulTable", "StatefulObserved"}
REQUIRED = {"Ghost.VMStateful." + name for name in (
    "pushOne jumpIf tailRoom flagBranch branchEnd continuation "
    "localRows localDispatch branchCases callerBoundary childBoundary childFault parentFault "
    "hiddenFocus invisible readParked parked storeParked summaryCells switched enterCounter "
    "leaveCounter same join resumeState handlerState progress untouched Other.trans otherEdit "
    "otherWork counterScoped storeScoped handlersScoped ownedStep protectedRows writerExact walked "
    "lastEvent lastDecreasing blockedOwned finishFrame played entered paidCall startChild childCredit "
    "memoryReady childDebit successLeft counterReady resumeReady isolate Local.preserve switchIn "
    "payLocal transfer switchOut failedChild failedView passedView resumeLedger dualReadback replayed "
    "cannotPass ended playUnique outerBoundary replayUnique Fixed.trans stableAdvance stableHandler "
    "stableStep staticWalk staticPlay staticResult callback parentStep parentResult staticChild prior "
    "callDebit charge combinedBound parentOrder logCharges movedFits settle publicAccount logIndex "
    "logPayloads logReferences orderedLogs emittedByChild parentOnly logBound readback receiptJournal "
    "rollbackChild rollbackBoth canonical sampleWords sampleState inspectLedger counts outcomes calls "
    "combined childErrors parentErrors reads protection compiled correspondence unique conserved "
    "database protectedWrite failedPair"
).split()}


def prerequisites(work, checked=None):
    flow["prerequisites"](work, checked)
    root = work.parent / "vmflow"
    if checked is not None and not root.is_dir():
        root = checked
    reuse = all((root / f"{name}.olean").is_file() and (root / f"{name}.lean").is_file()
                for name in PREREQUISITES)
    print(f"{'Reusing' if reuse else 'Rebuilding'} {len(PREREQUISITES)} frame prerequisites.")
    for name in PREREQUISITES:
        source = flow["HERE"] / f"{name}.lean"
        dest = work / source.name
        if name != "FlowTable":
            shutil.copyfile(source, dest)
        require(dest.read_bytes() == source.read_bytes(), f"Changed prerequisite {name}")
        if reuse:
            require((root / source.name).read_bytes() == source.read_bytes(),
                    f"Different checked frame module {name}")
            shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")
        else:
            compile_module(work, name)


FIXTURE = flow["calls"]["FIXTURE"]


def changed_sources(work):
    # No theorem about the original call or storage rules is imported.
    setup = "import CallRules\nimport StoreRules\n" + FIXTURE
    cases = {
        "stipend": ("CallRules", "stipend : Nat := 2300", "stipend : Nat := 2301",
                    "bonus .call a = 2300"),
        "output": ("CallRules", "writeRevert := true", "writeRevert := false",
                   "(resume .call x).memory = [1,11,12,4]"),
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
    print(f"Rejected {len(cases)} changed stateful call projections.")


def negatives(work):
    setup = """import StatefulEvidence
import StatefulFlag
open Ghost.VMStateful
open Ghost.VMFlow (World Program Machine Slot readSlot)
def resumeAt (to : UInt8) : Program := {code:=[96,to,87,0,0,91]}
def branch (to : UInt8) (success : Bool) :=
  selectedEnd (resumeAt to) {gas:=200,vm:={stack:=[7,9,if success then 1 else 0]}} [7,9] success
def pcOf : Ghost.VMFlow.Step → Option Nat
  | .next t => some t.vm.pc
  | .halt _ => none
def gasOf : Ghost.VMFlow.Step → Nat
  | .next t => t.gas
  | .halt h => (Ghost.VMFlow.usage h).left
def p : Program := {code:=[85],initial:=[(0,11),(1,13)]}
def zeroSlot : List Slot := [⟨0,⟨9,0⟩⟩,⟨1,⟨7,2⟩⟩]
def parked := park p [] zeroSlot
def ownSlots : List Slot := [⟨0,⟨11,99⟩⟩,⟨1,⟨13,44⟩⟩]
def stop (n : Nat) := {p with code:=[UInt8.ofNat n]}
def machine (gas : Nat) : Machine := {gas,vm:={stack:=[0,0]}}
def guarded (gas : Nat) := play p 20 true 0 (machine gas)
def seen (i : Nat) (accepts : Observed → Bool) :=
  (observed[i]?.map (fun t => accepts t.observed)).getD false
def changed (i : Nat) (n : Nat) : Bool :=
  (observed[i]?.map fun t => check {t with cuts:={t.cuts with parent:=n}}).getD false
def falseOutput (i : Nat) : Bool :=
  (observed[i]?.map fun t => check {t with observed:={t.observed with counter:=1}}).getD false
"""
    claims = (
        "writes.contains 84 = true",
        "writes.contains 93 = false",
        "writes.contains 164 = false",
        "allowed 241 = true",
        "allowed 250 = true",
        "allowed 255 = true",
        "allowed 86 = false",
        "allowed 87 = false",
        "allowed 91 = false",
        "allowed 32 = true",
        "allowed 49 = true",
        "allowed 50 = true",
        "allowed 71 = true",
        "allowed 242 = true",
        "allowed 244 = true",
        "allowed 254 = false",
        "seen 48 (fun x => x.inner == .badJump)",
        "seen 49 (fun x => x.inner == .stop)",
        "seen 49 (fun x => x.final.child.words == [0,13,0])",
        "seen 50 (fun x => !x.status)",
        "seen 51 (fun x => x.inner == .badJump)",
        "seen 52 (fun x => x.callback.call.child.result == .exception)",
        "seen 53 (fun x => x.status)",
        "seen 53 (fun x => x.why == .noGas)",
        "seen 54 (fun x => !x.status)",
        "seen 55 (fun x => x.status)",
        "allowed 85 = false",
        "denied true (stop 92) (machine 5000)",
        "denied false (stop 160) (machine 5000)",
        "denied true (stop 160) (machine 5000) = false",
        "readSlot p parked 0 = 0",
        "readSlot p parked 1 = 2",
        "readSlot p (park p ownSlots zeroSlot) 0 = 11",
        "readSlot p (park p ownSlots zeroSlot) 1 = 13",
        "readSlot p (park p ownSlots zeroSlot) 2 = 2",
        "Ghost.VMCalls.credits (Ghost.VMFlow.cells parked) = 0",
        "owned 12 (.edit (.slot 13 0))",
        "owned 12 (.edit (.storage 13 0 1))",
        "owned 12 (.edit (.transient 13 0 1))",
        "owned 12 (.edit (.refund 5)) = false",
        "owned 12 (.edit (.log 1 0)) = false",
        "owned 12 (.edit (.balance 12 3))",
        "(guarded 2300).map Frame.protection = some true",
        "(guarded 4999).map Frame.protection = some true",
        "(guarded 5000).map Frame.protection = some false",
        "(guarded 5000).map (fun x => x.costs.sum) = some 0",
        "(guarded 5555).map (fun x => x.costs.sum) = some 5000",
        "(walk p 20 true 1 (machine 5000)).isSome = true",
        "(walk p 20 false 1 (machine 5000)).isSome = false",
        "(play p 20 false 0 (machine 5000)).isSome = true",
        "pcOf (branch 5 true) = some 3",
        "pcOf (branch 5 false) = some 5",
        "pcOf (branch 1 true) = some 1",
        "pcOf (branch 1 false) = none",
        "pcOf (branch 91 true) = some 91",
        "pcOf (branch 255 false) = none",
        "gasOf (branch 5 true) = 190",
        "gasOf (branch 5 false) = 197",
        "gasOf (branch 3 true) = 187",
        "gasOf (branch 3 false) = 0",
        "gasOf (Ghost.VMFlow.step (resumeAt 5) {gas:=3}) = 3",
        "pcOf (Ghost.VMFlow.step (resumeAt 5) {gas:=3}) = some 1",
        "pcOf (Ghost.VMFlow.step (resumeAt 5) {gas:=2}) = some 2",
        "immediate (resumeAt 5) {gas:=9} = 96",
        "immediate (stop 96) {gas:=9} = 96",
        "changed 0 0",
        "changed 0 99",
        "falseOutput 0",
        "seen 0 (fun x => x.entered.child.words == x.entered.parent.words)",
        "seen 0 (fun x => x.entered.child.temp == x.entered.parent.temp)",
        "seen 0 (fun x => x.callback.call.gas == 57300)",
        "seen 1 (fun x => x.callback.call.gas == 55000)",
        "seen 1 (fun x => x.entered.parent.balance == 77)",
        "seen 1 (fun x => x.final.child.balance == 41)",
        "seen 2 (fun x => x.response.isEmpty)",
        "seen 3 (fun x => x.final.child.words == x.final.parent.words)",
        "seen 8 (fun x => x.entered.refund == 0)",
        "seen 8 (fun x => x.exited.refund == 4800)",
        "seen 8 (fun x => x.entries.length == 2)",
        "seen 8 (fun x => x.durable.slots == [11,13,0])",
        "seen 8 (fun x => x.exited.child.temp == [0,0,0])",
        "seen 9 (fun x => x.counter == 4800)",
        "seen 10 (fun x => x.counter == 14400)",
        "seen 16 (fun x => x.entered == x.exited)",
        "seen 16 (fun x => x.exited.child.balance == 118)",
        "seen 16 (fun x => x.exited.child.warm == [true,false,true])",
        "seen 16 (fun x => !x.exited.marked)",
        "seen 16 (fun x => x.callback.call.child.left == 0)",
        "seen 16 (fun x => x.response.isEmpty)",
        "seen 17 (fun x => decide (x.callback.call.child.left > 0))",
        "seen 22 (fun x => x.callback.call.child.result == .success)",
        "seen 23 (fun x => x.callback.call.child.result == .exception)",
        "seen 24 (fun x => x.final == x.exited)",
        "seen 24 (fun x => x.final.child.balance == x.exited.child.balance)",
        "seen 24 (fun x => x.final.marked)",
        "seen 24 (fun x => x.left == 0)",
        "seen 24 (fun x => x.entries.length == 2)",
        "seen 25 (fun x => decide (x.left > 0))",
        "seen 25 (fun x => !x.final.marked)",
        "seen 28 (fun x => x.final.refund == 4800)",
        "seen 30 (fun x => x.status)",
        "seen 31 (fun x => x.callback.call.gas == 65535)",
        "seen 32 (fun x => x.callback.call.value == 1)",
        "seen 32 (fun x => x.final.child.warm == [false,false,false])",
        "seen 34 (fun x => x.exited.child.warm == [true,true,false])",
        "seen 36 (fun x => x.callback.call.child.result == .success)",
        "seen 37 (fun x => x.callback.call.child.result == .exception)",
        "seen 38 (fun x => x.protection)",
        "seen 39 (fun x => !x.protection)",
        "seen 39 (fun x => x.exited.refund == 9600)",
        "seen 40 (fun x => !x.protection)",
        "seen 41 (fun x => x.exited.child.temp == [32,0,0])",
        "seen 46 (fun x => x.exited.count == 2)",
        "seen 47 (fun x => x.protection)",
    )
    test = work / "WrongStatefulCall.lean"
    test.write_text(setup + "".join(f"example : ¬ ({claim}) := by decide +kernel\n" for claim in claims))
    log = bridge["run"]([*bridge["LEAN"], test.name], work, LEAN_PATH=str(work))
    require(not log.strip(), "Unexpected negative control output")
    print(f"Refuted {len(claims)} false stateful call claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected stateful call modules")
    prerequisites(work)
    names = set()
    for name in MODULES:
        source = work / f"{name}.lean"
        original = HERE / source.name
        if name not in GENERATED:
            shutil.copyfile(original, source)
        require(source.read_bytes() == original.read_bytes(), f"Changed stateful call module {name}")
        names.update(compile_module(work, name))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost stateful call results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
