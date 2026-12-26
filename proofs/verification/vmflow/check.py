"""Check executable VM flow, journal replay and account settlement."""

import os
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
calls = runpy.run_path(str(HERE.parent / "vmcalls/check.py"))
bridge, examples = calls["bridge"], calls["examples"]
require, compile_module = bridge["require"], calls["compile_module"]
PREREQUISITES = {
    "vmcalls": ("CallTypes CallRules StoreRules CallPaths CallGas CallTrace CallReturn CallStack "
                "CallJournal CallEffects CallStorage CallRefund").split(),
    "gasfees": "GasTerms GasRules Prepayment Settlement".split(),
    "txgate": "TxGateLayout Schemes".split(),
    "intrinsic": ("IntrinsicTypes IntrinsicRules IntrinsicCounts IntrinsicArithmetic IntrinsicAuth "
                  "IntrinsicBudget IntrinsicEntry").split(),
}
MODULES = (
    "FlowTypes FlowTable FlowRules FlowProfile FlowBytes FlowWorld FlowBranch FlowValid FlowStep "
    "FlowRun FlowMeter FlowReceipt FlowAccount FlowMirror FlowEdits FlowJournal FlowTrials "
    "FlowObserved FlowChecks"
).split()
GENERATED = {"FlowTable", "FlowObserved"}
REQUIRED = {"Ghost.VMFlow." + name for name in (
    "inventory linked handler plainCost dynamicCost storageRows jumps stopTag supportExact "
    "paddedSize encodeSize bigEndian wordRoundTrip writeLength sliceResult expansion "
    "focusCons readCons writeSame writeOther replaceCell appendClean focused storeCost "
    "index resumed taken rejectedJump targetExact skipTarget jumpPayload "
    "beginFrame Valid.gasBound failed noGas stop implicitStop advanceWith flatStep loadStep "
    "storeStep memoryStep enter stepExact sound complete unique terminates location branchTags "
    "faultEvent executed noData total paidAdvance payment paidStore noChild paidMemory paidHandler "
    "paidStep charges telescope revertResult exceptionalResult successResult settle publicRun "
    "warmExact accountReady accountRun storeView mirrorStore mirrorWarm mirrorTransient "
    "counterEditOnly quoteOnly mirrorPrice mirrorAdvance mirrorPlain mirrorLoad mirrorWrite "
    "mirrorMemory mirrorHandler mirrorStep mirrorRun receiveMirror journalResult accountJournal "
    "fixtureFee canonical fixtures compiled realFrames"
).split()}


def prerequisites(work):
    calls["prerequisites"](work)
    # A trusted fresh sibling stage can supply matching checked objects.
    for package, modules in PREREQUISITES.items():
        root = work.parent / package
        reuse = all((root / f"{name}.olean").is_file() and (root / f"{name}.lean").is_file()
                    for name in modules)
        print(f"{'Reusing' if reuse else 'Rebuilding'} {len(modules)} {package} prerequisites.")
        for name in modules:
            source = HERE.parent / package / f"{name}.lean"
            dest = work / source.name
            if name not in ("CallRules", "StoreRules", "GasRules", "IntrinsicRules"):
                shutil.copyfile(source, dest)
            require(dest.read_bytes() == source.read_bytes(), f"Changed prerequisite {name}")
            if reuse:
                require((root / source.name).read_bytes() == source.read_bytes(),
                        f"Different checked {package} module {name}")
                shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")
            else:
                compile_module(work, name)


def changed_sources(work):
    setup = "import FlowTable\nopen Ghost.VMFlow\n"
    cases = {
        "jump": (".plain .jump 8", ".plain .jump 9", "decode 86 = .plain .jump 8"),
        "branch": (".plain .jumpi 10", ".plain .jumpi 11", "decode 87 = .plain .jumpi 10"),
        "target": (".plain .stack 1,", ".plain .stack 2,", "decode 91 = .plain .stack 1"),
        "add": (".plain .add 3", ".plain .sub 3", "decode 1 = .plain .add 3"),
        "less": (".plain .lt 3", ".plain .gt 3", "decode 16 = .plain .lt 3"),
    }
    examples(work, "Baseline.lean", setup, [c[-1] for c in cases.values()], str(work), True)
    for label, (old, new, claim) in cases.items():
        root = work / label
        search = os.pathsep.join((str(root), str(work)))
        source = "FlowTable.lean"
        baseline = (HERE / source).read_text()
        actual = (root / source).read_text()
        require(baseline.count(old) == 1 and actual == baseline.replace(old, new),
                f"Check {label} projection")
        log = bridge["run"]([*bridge["LEAN"], "-o", "FlowTable.olean", source], root, LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {label}")
        examples(root, "Mutation.lean", setup, [claim], search)
    print(f"Rejected {len(cases)} changed execution projections.")


def negatives(work):
    setup = """import FlowChecks
open Ghost.VMFlow
def program (code : List UInt8) : Program := {code}
def result (bytes : List UInt8) (gas fuel : Nat) :=
  run (program bytes) fuel (start (program bytes) gas)
def exitWhy (code : List UInt8) (gas : Nat) :=
  (result code gas 32).map (fun tr => tr.halt.why)
def path (code : List UInt8) (gas : Nat) :=
  (result code gas 32).map (fun tr => tr.events.map Event.pc)
def account : Program := {code:=[0], value:=7, initial:=[(1,9)]}
def offer : Ghost.GasFees.Offer := ⟨1000,20,4,7,7⟩
def outcome (why : Reason) : Halt := ⟨why,80,{counter:=300,slots:=[⟨1,⟨9,0⟩⟩]},[42]⟩
def observedGas (why : Reason) := (receipt offer 17 (outcome why)).gas
def shown (why : Reason) := receipt offer 17 (outcome why)
def storage (why : Reason) := finalSlot account (outcome why) 1
def charged (code : List UInt8) (gas : Nat) :=
  (result code gas 32).map (fun tr => (usage tr.halt).left)
"""
    claims = (
        "supported (program [0xf1]) = true",
        "supported (program [96,0xf1]) = false",
        "supported (program [0xfe]) = false",
        "exitWhy [0] 0 = none",
        "exitWhy [95] 1 = some .stop",
        "exitWhy [95] 2 = some .noGas",
        "exitWhy [87] 0 = some .noGas",
        "exitWhy [254] 3 = some .stop",
        "exitWhy [96,4,86,96,91] 20 = some .stop",
        "exitWhy [95,96,99,87,0] 15 = some .badJump",
        "exitWhy [96,1,96,99,87,0] 16 = some .stop",
        "exitWhy [91,95,86] 30 = some .badJump",
        "exitWhy [95,81] 5 = some .stop",
        "exitWhy [95,95,85] 2304 = some .stop",
        "exitWhy [95,95,253] 4 = some .returned",
        "path [96] 3 = some [0,1]",
        "path [127,1,2] 3 = some [0,3]",
        "path [96,4,86,0,91,0] 12 = some [0,2,3,4,5]",
        "(result [91,95,86] 30 2).isSome = true",
        "charged [96,4,86,96,91] 20 = some 9",
        "charged [95,95,253] 12 = some 0",
        "charged [95,84,95,84,0] 3000 = some 0",
        "charged [95,81,0] 20 = some 15",
        "padded [1,2,3] 1 4 = [2,3]",
        "encode 2 258 = [2,1]",
        "prewarmed 22 [⟨23,[1]⟩] = [1]",
        "initialCost {code:=[0],data:=[0,1]} [] 62744 = 83776",
        "(usage (outcome .reverted)).counter = 300",
        "(usage (outcome .invalid)).left = 80",
        "(usage (outcome .returned)).counter = 0",
        "transfer account (outcome .reverted) = 7",
        "storage .stop = 9",
        "storage .reverted = 0",
        "storage .badJump = 0",
        "observedGas .returned = 620",
        "observedGas .reverted = 736",
        "observedGas .invalid = 920",
        "(shown .reverted).status = true",
        "(shown .reverted).output = []",
        "(shown .invalid).output = [42]",
        "(shown .stop).cumulative = 736",
    )
    # Prove each negation in the kernel. Printing failed reductions of entire
    # VM traces uses much more memory than checking the negated statements.
    test = work / "WrongFlow.lean"
    test.write_text(setup + "".join(f"example : ¬ ({claim}) := by decide +kernel\n" for claim in claims))
    log = bridge["run"]([*bridge["LEAN"], test.name], work, LEAN_PATH=str(work))
    require(not log.strip(), "Unexpected negative control output")
    print(f"Refuted {len(claims)} false VM flow and settlement claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected flow modules")
    prerequisites(work)
    names = set()
    for name in MODULES:
        source = work / f"{name}.lean"
        original = HERE / source.name
        if name not in GENERATED:
            shutil.copyfile(original, source)
        require(source.read_bytes() == original.read_bytes(), f"Changed flow module {name}")
        names.update(compile_module(work, name))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost VM flow and settlement results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
