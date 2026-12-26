"""Check account journal proofs, compiled traces and deliberate changes."""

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
    "AccountValues AccountRules AccountReverse AccountWrites AccountHistory AccountLifecycle "
    "AccountTouches AccountDirties AccountMoney AccountCalls AccountNonce AccountPayment "
    "AccountFees AccountTrials AccountObserved AccountOrder AccountOuter AccountFeeTrials "
    "AccountPayments AccountChecks"
).split()
GENERATED = {"AccountRules", "AccountCalls", "AccountObserved", "AccountPayments"}
REQUIRED = {"Ghost.AccountJournal." + name for name in (
    "readAt putBack restoreAt restoreCache restoreReset liveIff undoCounts Extension.refl "
    "Extension.trans Extension.restore appendReversible createReversible ensureReversible ensured "
    "setLive putObject setReversible nonceReversible destructReversible writable addReversible "
    "writeReversible writesReversible rewindWrites extraIff extraBound restoreEarlier absentId "
    "snapshotWrites startValid saveValid writeValid restoreSaved oneCommand history accountIsolation "
    "newAccount replacedAccount resurrect finalAt finalDeleted finalKept destructed destructFinal "
    "finalInvalidates addZeroMissing subZeroMissing touchEmpty touchNonempty touchMany revertTouches "
    "dropCounts countAppend reverseCounts countedRewind countedFinal countedStep countedRun "
    "dirtyHistory countedEmpty deleteAfterHistory putBalance createBalance ensureBalance setBalance "
    "nonceBalance addWord subWord ensureInfo setInfo addInfo subInfo paidCounter payInfo "
    "sendCredits callCredits failedFrame prepayLedger transferLedger settlementLedger retainedSteps "
    "refundKeeps refundTail transferNonce callNonce transactionNonce callApplied transactionAccounts "
    "failureState failedOwnFee runWrites callProgram programExact frameShape transactionShape "
    "enclosingRollback compiledJournal compiledStale compiledPayments compiledClear"
).split()}


def compile_module(work, name, source=HERE):
    path = work / f"{name}.lean"
    original = source / path.name
    if name not in GENERATED:
        shutil.copyfile(original, path)
    require(path.is_file() and path.read_bytes() == original.read_bytes(),
            f"Missing or changed module {name}")
    output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                           work, LEAN_PATH=str(work))
    return bridge["check_axioms"](output, name)


def dependencies(work):
    # A standalone run builds the fee and ledger imports from source.
    # The integrated run has just checked these in a sibling directory.
    previous = work.parent / "gasfees"
    source = HERE.parent / "gasfees"
    fee_modules = "GasTerms GasRules Prepayment Settlement RetainedGas PublicCall GasOutcome".split()
    if previous.is_dir():
        for name in fee_modules:
            require((previous / f"{name}.lean").read_bytes() == (source / f"{name}.lean").read_bytes(),
                    f"Review the {name} dependency")
        for obj in previous.glob("*.olean"):
            shutil.copyfile(obj, work / obj.name)
    else:
        runpy.run_path(str(source / "check.py"))["ledger"](work)
        for name in fee_modules:
            compile_module(work, name, source)
    for name in ("JournalState", "Snapshot", "RevisionSearch"):
        compile_module(work, name, HERE.parent / "rollback")


def drift(work):
    changed = work / "modified"
    original = (HERE / "AccountRules.lean").read_text()
    extracted = (changed / "AccountRules.lean").read_text()
    require(extracted == original.replace("if marked then", "if !marked then"),
            "Expected only an inverted destruction marker test")
    for name in ("JournalState", "Snapshot", "RevisionSearch"):
        shutil.copyfile(work / f"{name}.olean", changed / f"{name}.olean")
    compile_module(changed, "AccountValues")
    compile_module(changed, "AccountRules", changed)
    shutil.copyfile(HERE / "AccountReverse.lean", changed / "AccountReverse.lean")
    result = subprocess.run([*bridge["LEAN"], "AccountReverse.lean"], cwd=changed, text=True,
                            env={**os.environ, "LEAN_PATH": str(changed)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == 1 and "unsolved goals" in result.stdout
            and "case none" in result.stdout and "case some" in result.stdout
            and result.stdout.count("⊢ False") == 2,
            "Expected restoreReset to reject the changed Go marker test.\n" + result.stdout)
    print("Both reset cases rejected an inverted Go destruction marker test.")


def negatives(work):
    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    for name, claim in (
        ("Carry", "balances (nodeWrite funded (.make 101)) 101 = 0"),
        ("Zero", "(nodeWrite {} (.add 7 0)).journal.entries.length = 1"),
        ("Sub", "(nodeWrite {} (.sub 7 0)).journal.entries.length = 2"),
        ("Empty", "(nodeWrite funded (.add 101 0)).journal.entries.length = 3"),
        ("Touch", "(nodeRevert many 0).map (fun s => nodeDirty s.current 3) = some 0"),
        ("Mark", "nodeMarked {marker := some none, obj := {origin := some 9}} = some (some 9)"),
        ("Cache", "(nodeRestoreCache {accountOrigin := some none} {}).accountOrigin = none"),
        ("Old", "(nodeLive gone.journal.values 101).isSome = true"),
        ("Recreate", "balances (nodeWrite gone (.make 101)) 101 = 29"),
        ("Created", "balances (nodeWrite funded (.restricted 101)) 101 = 1000"),
        ("Restricted", "balances (nodeWrite (nodeFinal funded false) (.restricted 101)) 101 = 0"),
        ("Sibling", "(nodeRevert twice 0).map (fun s => s.live.length) = some 1"),
        ("Reuse", "(nodeRevert twice 0).map DB.nextId = some 0"),
        ("Missing", "(nodeRevert twice 2).isSome = true"),
        ("Debit", "balances (nodePrepaid funded 101 offer) 101 = 0"),
        ("Refund", "(nodeUsage {} .exceptional 11).left = 11"),
        ("Fee", "balances (nodePay {} 101 101 offer ⟨20,0⟩) 101 = 100"),
        ("Failure", "failed.map (fun p => balances p.1.current 102) = some 7"),
        ("Nonce", "failed.map (fun p => nonceAt p.1.current 101) = some 0"),
        ("Counter", "failed.map (fun p => p.2.counter) = some 9"),
    ):
        test = f"Wrong{name}.lean"
        (bad / test).write_text(
            "import AccountChecks\nopen Ghost.AccountJournal\n"
            "def funded := nodeWrite {} (.set 101 1000)\n"
            "def gone := nodeFinal (writes funded [.destruct 101,.add 101 29]) false\n"
            "def one := (nodeSnapshot {}).2\n"
            "def twice := (nodeSnapshot one).2\n"
            "def many := execute one [.add 3 0,.add 3 0]\n"
            "def offer : Ghost.GasFees.Offer := ⟨100,10,3,2,7⟩\n"
            "def failed := nodeTransaction ⟨funded,[],0⟩ 101 102 101 offer [.refund 9] .reverted 20\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, claim)


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected account modules")
    dependencies(work)
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(REQUIRED == seen, f"Changed account results {sorted(REQUIRED ^ seen)}")
    drift(work)
    negatives(work)
    print(f"Checked {len(seen)} account journal results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
