"""Verify nested calls, storage charges and their retained journal effects."""

import os
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
memory = runpy.run_path(str(HERE.parent / "vmmemory/check.py"))
bridge = memory["bridge"]
require = bridge["require"]
examples = memory["examples"]
PREREQUISITES = {
    "rollback": "JournalState Snapshot UndoProofs RevisionSearch RollbackTrace".split(),
    "vmstack": memory["PREREQUISITES"],
    "vmmemory": ("MemTypes MemRules MemTable MemMath MemRanges MemCost MemRows MemDynamic "
                 "MemForward MemCharge MemProof MemGrowth").split(),
}
MODULES = (
    "CallTypes CallRules StoreRules CallPaths CallGas CallTrace CallReturn CallStack "
    "CallJournal CallEffects CallStorage CallRefund CallFixture CallObserved CallChecks"
).split()
GENERATED = {"CallRules", "StoreRules", "CallObserved"}
REQUIRED = {"Ghost.VMCalls." + name for name in (
    "constants priced allCalls member restored frozenFirst writeStop depthFirst policyValue balance missing "
    "exactChild nested boundary hasChildAtLimit context "
    "costs stipendCovered grantExact netCost successful reverted exceptional restoredGrant creditBound "
    "parentGas resumeGas fullReturn noCredit frameBound nestedGas chainBound depthAtMost "
    "copyZero emptyOutput copySegments lowRegion readRegion writeRegion regions inputLength outputLength response "
    "rows popPush nextStep frameStep returnsToFrame "
    "snapshotProject nestedScopes restoreParent keepChild warmView noSnapshot skipCode failed succeeded "
    "parentFailed failedSettlement "
    "storeConstants storeSentry clearOriginal restoreCleared restoreCreated cellBound cellUpdate covered "
    "sumAppend replace counterRoom afterDebit quotedCounter fullCounter storeTrace cleanCells fromClean "
    "storeFrame addRetained combine settleStores counterChange chargeMatches countersMatch attemptedStore childCounter "
    "warmedCounter settledRefund "
    "counts compiled compiledJournal compiledCall compiledReplay storeCounts compiledStores paidStores"
).split()}


def compile_module(work, name):
    log = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", f"{name}.lean"],
                        work, LEAN_PATH=str(work))
    return bridge["check_axioms"](log, name)


def prerequisites(work, checked=None):
    # Reuse only the sibling stages of a trusted fresh run. Standalone
    # invocations can rebuild all dependencies directly from their sources.
    for package, modules in PREREQUISITES.items():
        root = work.parent / package
        if checked is not None and not root.is_dir():
            root = checked
        reuse = all((root / f"{name}.olean").is_file() for name in modules)
        print(f"{'Reusing' if reuse else 'Rebuilding'} {len(modules)} {package} prerequisites.")
        for name in modules:
            source = HERE.parent / package / f"{name}.lean"
            if name == "Snapshot":
                generated = work / "snapshot" / source.name
            elif name in ("VMRules", "VMTable", "MemRules", "MemTable"):
                generated = work / source.name
            else:
                generated = source
            require(generated.read_bytes() == source.read_bytes(), f"Changed prerequisite {name}")
            if reuse:
                require((root / source.name).read_bytes() == source.read_bytes(),
                        f"Different checked {package} module {name}")
                shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")
            else:
                if generated != work / source.name:
                    shutil.copyfile(generated, work / source.name)
                compile_module(work, name)


FIXTURE = """open Ghost.VMCalls
def p : Parent := ⟨1024,7,5,9,false,false⟩
def q : Parent := ⟨1025,8,7,1,false,false⟩
def a : Ghost.VMMemory.Args := fun i => [50000,8,1,0,1,1,3][i]?.getD 0
def x : Child := ⟨.revert,7,[11,12]⟩
def charge : Ghost.VMMemory.Outcome := ⟨.enter,9,⟨32,3⟩,100⟩
def resume (k : Kind) (x : Child) := finish k a charge [1,2,3,4] (childResult x)
"""


def changed_sources(work):
    # No theorem about the original call or storage rules is imported.
    setup = "import CallRules\nimport StoreRules\n" + FIXTURE
    cases = {
        "depth": ("CallRules", "callDepth : Nat := 1024", "callDepth : Nat := 1023",
                  "dispatch .call p {} a = .entered q"),
        "comparison": ("CallRules", "p.depth > callDepth", "p.depth ≥ callDepth",
                       "dispatch .static p {} a = .entered (callee .static p {} a)"),
        "stipend": ("CallRules", "stipend : Nat := 2300", "stipend : Nat := 2301",
                    "bonus .callCode a = 2300"),
        "burn": ("CallRules", "keepRevertGas := true", "keepRevertGas := false",
                 "(resume .call x).gas = 16"),
        "return": ("CallRules", "writeRevert := true", "writeRevert := false",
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
        baseline = (HERE / source).read_text()
        actual = (root / source).read_text()
        require(baseline.count(old) == 1 and actual == baseline.replace(old, new),
                f"Check {label} projection")
        log = bridge["run"]([*bridge["LEAN"], "-o", f"{module}.olean", source], root, LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {label}")
        examples(root, "Mutation.lean", setup, [claim], search)
    print(f"Rejected {len(cases)} changed call and storage projections.")


def negatives(work):
    setup = "import CallChecks\n" + FIXTURE + """open Ghost.Rollback
def j : Reference := ⟨{},[],0⟩
def body := Work.pair (.edit (.refund 11)) (.scope false (.edit (.refund 22)))
def trial (e : Exit) := copyRun j (effects a (.entered q) {x with result:=e} .skip body)
def slotStart := copyRun j (.pair (.edit (.create 3)) (.edit (.storage 3 1 9)))
def tentativeState (gas : Nat) (ro : Bool) :=
  (copyRun slotStart (storeWork gas ro ⟨9,9⟩ 0 0 3 1 false)).current.ledger.view
def prepay : Site := ⟨.call,a,{warm:=false},⟨32,3⟩,100000⟩
"""
    claims = (
        "dispatch .call p {} a = .refused .depth",
        "dispatch .call q {} a = .entered (callee .call q {} a)",
        "dispatch .call q {canPay:=false} a = .refused .funds",
        "dispatch .call p {policy:=true,canPay:=false} a = .refused .funds",
        "dispatch .call {p with readOnly:=true} {} a = .entered q",
        "dispatch .static {p with frozen:=true} {permitted:=false} a = .refused .depth",
        "dispatch .call p {present:=false} (fun _ => 0) = .noCode",
        "dispatch .callCode p {canPay:=false} a = .entered (callee .callCode p {} a)",
        "dispatch .delegate p {canPay:=false} a = .refused .funds",
        "(callee .delegate p {} a).caller = p.self",
        "(callee .callCode p {} a).self = address a",
        "(callee .static p {} a).readOnly = false",
        "(callee .delegate p {} a).value = a 2",
        "exitMode true false = false",
        "bonus .callCode a = 0",
        "bonus .delegate a = 2300",
        "grant prepay = (debit prepay).child",
        "(debit prepay).gas + grant prepay = prepay.gas",
        "(resume .call x).flag = 1",
        "(resume .call x).memory = [1,2,3,4]",
        "(resume .call x).memory = [1,11,12,0]",
        "(resume .call x).returnData = []",
        "(resume .call {x with result:=.exception}).memory = [1,11,12,4]",
        "(resume .call {x with result:=.exception}).gas = 16",
        "(resume .call {x with result:=.success}).gas = 9",
        "settleChild 17 x (.refused .depth) = some ⟨none,0,[]⟩",
        "settleChild 17 x .missing = none",
        "(trial .revert).current.ledger.view.refund = 22",
        "(trial .exception).current.ledger.view.warm 8 = false",
        "(trial .success).current.ledger.view.refund = 11",
        "(trial .revert).next = 0",
        "(trial .revert).live.length = 1",
        "(copyRun j (.scope true (effects a (.entered q) x .skip body))).current.ledger.view.warm 8 = true",
        "(tentativeState 2301 false).refund = 0",
        "(tentativeState 2300 false).refund = 4800",
        "(((tentativeState 5000 true).objects 3).getD {}).storage 1 = 0",
        "(((tentativeState 5000 false).objects 3).getD {}).storage 1 = 9",
        "(checkStore 2300 1 1 1 true).isSome = true",
        "(storeQuote 0 0 8 false).cost = 20000",
        "(storeQuote 9 9 0 true).add = 15000",
        "(storeQuote 9 0 9 true).update 4800 = some 4800",
        "(storeQuote 9 0 8 true).update 4799 = some 0",
        "(storeQuote 0 8 0 true).restore = 20000",
        "(storeQuote 9 8 9 true).restore = 4800",
        "applyCharges 0 [storeQuote 9 9 0 false,storeQuote 9 0 9 true] = some 0",
    )
    examples(work, "WrongCall.lean", setup, claims, str(work))
    print(f"Rejected {len(claims)} false call and refund claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected call modules")
    prerequisites(work)
    names = set()
    for name in MODULES:
        source = work / f"{name}.lean"
        original = HERE / source.name
        if name not in GENERATED:
            shutil.copyfile(original, source)
        require(source.read_bytes() == original.read_bytes(), f"Changed call module {name}")
        names.update(compile_module(work, name))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost call and storage refund results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
