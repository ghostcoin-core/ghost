"""Kernel-check the counter projections, histories and compiled observations."""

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
MODULES = (
    "TotalLimb TotalValue TotalBytes TotalOps TotalCodec TotalArith TotalState TotalAccess "
    "TotalRead TotalWrite TotalPost TotalRun TotalPersistence TotalFrame TotalEscrow "
    "TotalPolicy TotalMoves TotalSupply TotalSamples TotalObserved TotalReplay "
    "TotalAmounts TotalRoutes TotalGuard TotalWire TotalCharge TotalReveals TotalStream TotalBackstop "
    "TotalParsed TotalGoSlot TotalGoRun TotalGoLedger TotalGoPolicy TotalPolicyWire "
    "TotalFeeHistory TotalLifecycle"
).split()
GENERATED = {"TotalOps", "TotalAccess", "TotalObserved", "TotalRoutes"}
REQUIRED = {"Ghost.TotalWords." + name for name in (
    "power addLimb subLimb carry64 borrow64 "
    "valueLt valueWords fitsWords sameValue wordsValue zeroValue largest truncation "
    "octetsFit readAfterWrite eqOctets writeAfterRead storageFits allZeros "
    "setBytes bytesSet readValue writeValue writeExact exactBytes equalWords slotValue slotEq distinctSlots "
    "carryChain borrowChain carryOut compareLt compareGt sumFits difference "
    "bounded bookFits missing initial exactWrite frameWrite nonceWrite "
    "totalsExact hiddenResult hiddenRefused hiddenCovered hiddenBound createEmpty activateCells activateNonce missingNonce "
    "addFailed subFailed addOk subOk otherRead "
    "creditResult releaseResult lockResult takeResult actionResult "
    "runResult executeAppend ledgerAppend success stop settledResult failedPrefix discard "
    "afterAdd afterSub afterAction afterProgram afterCleanup settledCleanup "
    "sameFrame combineFrame addFrame actionFrame programFrame committedFrame positiveStable "
    "credit release locked openIff openRollback posted recommitRollback "
    "policyExecution policyStorage policyReconciled policyAndOpening policyNoCreation "
    "sameBook joinBooks ordinary ordinaryStorage movement movements "
    "branchProgram branchStorage retainedHidden storageEquation sameHeight "
    "viewOf priorNonce nonceOf compiledRule compared "
    "rowCount checkedSamples sameSample acceptAndReject failingLock failingRecommit "
    "storageLength fullHigh halfHigh highParts highExact decodedHigh amountRoom readExact readLimit "
    "needExact readNeed reserveExact debitFits coinGate policyGate dataGate postedReserve "
    "directRelease storedDeposit storedDataDeposit storedCoin storedData policyLedger storedPolicy "
    "noRoom revealSplit revealGate revealOK revealRoom fromSupply sufficient balance exactBudget "
    "exactDebit flattenWrites determined retainedGuard retainedBudget exactRemaining exhausted "
    "retainedClean headEight wireLength groupWire wireGroup acceptedWire wrongLength rejectedWire "
    "canonicalBytes acceptedCost allSmall uniqueWire "
    "natProjection rustWord extractedRust extractedGo goAccepted goZero rustGoDecoded "
    "slotStart slotSettled slotWidth payStep returnStep debitStep closeStep slotStep "
    "fieldsBalanced slotEnabled fieldsStep fieldsTrace "
    "postRoom tracePosted ledgerIff jointResult "
    "validOpen openLedger acceptedBalance acceptedAccounting ledgerAccepted noOverpay "
    "routeSequence chargedThenLocked routeCovered routeLedger "
    "routeSlots routeBalance routeReadback routeNonce "
    "operationsValid exampleExecuted examplePolicy lifecycleCount lifecycleReplay exampleClosed "
).split()}

# The same examples must hold for the original projection and fail for
# each changed one. No candidate uses the original module's compiled object.
OPS = {
    "add": "value (addOverflow (words (radix-1)) (words 1)).1 = radix",
    "sub": "value (sub (words radix) (words 1)) = radix - 1",
    "borrow": "(ltFlag (words (radix^3)) (words 1)).val = 0",
    "greater": "(gtFlag (words 1) (words 0)).val = 1",
    "encoding": "value (set32 (bytes32 (words 9))) = 9",
    "slot": "totalEscrow.val = 2",
}
ACCOUNT = {
    "reader": "value (totals seed).1 = 9",
    "escrow": "value (held seed) = 0",
    "order": "(hidden seed).isSome = true",
    "hidden": "(hidden seed).map value = some 9",
    "activate": "(activated none).nonce = 1",
    "carry": "(addTotal none totalIn (words 1)).isSome = true",
    "guard": "(subTotal seed totalIn (words 4)).isSome = true",
    "debit": "read (subTotal seed totalIn (words 4)) totalIn = 5",
}
ROUTES = {
    "unchecked": "value (need (words (radix-1)) (words 1)) = radix",
    "width": "(readAmount (bytes32 (words (2^96)))).isSome = false",
    "reserve": "value reserveAmount = Ghost.Opening.nodeReserve",
    "coin": "coinCompare (words 2) (words 1) (words 9) = 0",
    "policy": "policyCompare (words 2) (words 1) (words 9) = 0",
    "data": "dataCompare (words 0) = 1",
    "opening": "openSlot (words 7) = [.release (words 7), .lock (words 7)]",
    "paid": "revealPolicy (words 0) (words 1) = [.release (words 1)]",
    "coinIn": "deposit (words 1) = [.credit (words 1)]",
    "coinOut": "revealCoin (words 1) (words 2) = [.release (words 3)]",
    "dataIn": "depositData = [.credit reserveAmount]",
    "paySlot": "(operate sampleSlot (.pay 2)) = [.take (words 2)]",
    "debitSlot": "(operate sampleSlot (.debit 0 9 3)) = [.take (words 3)]",
    "closeSlot": "(operate sampleSlot .close) = [.take (words 9)]",
    "backSlot": "(operate sampleSlot (.recommit 5)) = [.take (words 5),.credit (words 5)]",
    "dataOut": "revealData = [.release reserveAmount]",
}
SLOT = "def sampleSlot : Ghost.Escrow.Slot := ⟨0,true,0,9,9,0,0,0,0,0,0,0,0,0,0⟩\n"
SEED = "def seed : Store := some (write empty (slot totalIn) (bytes32 (words 9)))\n"


def compile_module(work, name):
    log = bridge["run"]([*bridge["LEAN"], "-o", name + ".olean", name + ".lean"],
                        work, LEAN_PATH=str(work))
    return bridge["check_axioms"](log, name)


def supply(work):
    # check-ledger supplies these objects from this same run. Standalone
    # checks build fresh dependencies from the same sources.
    if (work / "SupplyEquation.olean").exists():
        return
    runpy.run_path(str(HERE.parent / "gasfees/check.py"))["ledger"](work)
    for directory, name in (("emission", "MachineReward"), ("chain", "Blocks"),
                            ("chain", "SupplyEquation")):
        shutil.copyfile(HERE.parent / directory / (name + ".lean"), work / (name + ".lean"))
        compile_module(work, name)


def examples(work, text, claims, fail):
    source = text + "\n"
    first = source.count("\n") + 1
    source += "".join(f"example : {claim} := by decide\n" for claim in claims)
    path = work / "ExamplesOfTotals.lean"
    path.write_text(source)
    paths = os.pathsep.join([str(work), str(work.parent)]) if fail else str(work)
    r = subprocess.run([*bridge["LEAN"], path.name], cwd=work, text=True, check=False,
                       env={**os.environ, "LEAN_PATH": paths}, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if not fail:
        require(r.returncode == 0, r.stdout)
        return
    lines = re.findall(r"^ExamplesOfTotals\.lean:(\d+):\d+: error: Tactic .decide. proved", r.stdout, re.M)
    require(r.returncode == 1 and r.stdout.count(": error") == r.stdout.count("\nis false\n") ==
            len(claims) and list(map(int, lines)) == list(range(first, first + len(claims))),
            f"Expected only rejected statements in {work.name}.\n{r.stdout}")


def drift(work):
    changes = runpy.run_path(str(HERE / "project.py"))["CHANGES"]
    require(changes.keys() == (OPS | ACCOUNT | ROUTES).keys(), "Missing changed counter coverage")
    for name, checks, seed in (("TotalOps", OPS, ""), ("TotalAccess", ACCOUNT, SEED),
                               ("TotalRoutes", ROUTES, SLOT)):
        suffix = "\nopen Ghost.TotalWords\n" + seed
        examples(work, f"import {name}\n" + suffix, list(checks.values()), False)
        for label, claim in checks.items():
            changed = (work / label / f"{name}.lean").read_text()
            require(changed != (HERE / f"{name}.lean").read_text(), label)
            examples(work / label, changed + suffix, [claim], True)
            print(f"Rejected changed projection {label} at its witness.", flush=True)


def reject(work):
    claims = [
        "value reserveAmount = 0",
        "(readAmount (bytes32 (words (2^96-1)))).isSome = false",
        "(readAmount (bytes32 (words (2^96)))).isSome = true",
        "coinCompare (words 1) (words 2) (words 3) = 1",
        "policyCompare (words 2) (words 2) (words 3) = 0",
        "dataCompare reserveAmount = 1",
        "volume [.coin (words 4) (words 2), .policy (words 3) (words 1)] = 9",
        "reserved [.coin (words 4) (words 2), .policy (words 3) (words 1)] = 4",
        "removed [.coin (words 4) (words 2), .policy (words 3) (words 1)] = 10",
        "value (words limit) = limit",
        "bigValue (slot totalIn) = 1",
        "slot totalIn = slot totalOut",
        "slot totalEscrow = slot totalOut",
        "value (set32 (bytes32 (words (radix+5)))) = 5",
        "(addOverflow (words (limit-1)) (words 1)).2.val = 0",
        "(addOverflow (words (limit-2)) (words 1)).2.val = 1",
        "(ltFlag (words radix) (words radix)).val = 1",
        "value (sub (words (radix^3)) (words 1)) = 0",
        "value (sub (words 0) (words 1)) = 0",
        "hidden none = none",
        "(hidden seed).map value = some 0",
        "read seed totalOut = 9",
        "read (subTotal seed totalIn (words 4)) totalIn = 4",
        "(subTotal seed totalIn (words 9)).isSome = false",
        "(subTotal seed totalIn (words 10)).isSome = true",
        "(addTotal none totalIn (words 0)).map Account.nonce = some 0",
        "(activated (some {empty with nonce := 7})).nonce = 1",
        "(settle false none [.credit (words 1)]).isSome = true",
        "(ledger ⟨0,limit-1,0⟩ (opening 1)).isSome = true",
        "(ledger ⟨0,0,limit-1⟩ (opening 1)).isSome = true",
        "(ledger ⟨0,0,0⟩ [.take (words 1)]).isSome = true",
        "(ledger ⟨limit-1,1,1⟩ [.take (words 1),.credit (words 1)]).isSome = true",
        "(ledger ⟨7,3,4⟩ (opening 2)) = some ⟨7,5,4⟩",
        "(ledger ⟨7,3,4⟩ [.take (words 4)]) = some ⟨7,3,4⟩",
        "recorded.length = 51",
        "policyRows.length = 5",
        "exampleFields.openFlag = true",
        "exampleFields.actionNonce = 1",
        "(book (exampleEnd operations)).held = 19",
        "(book (exampleEnd operations)).incoming = 100",
        "(book (exampleEnd operations)).outgoing = 60",
        "(hidden (exampleEnd operations)).map value = some 57",
        "exampleRow operations = exampleRow (operations.take 4)",
        "(parse []).isSome = true",
        "(parse (List.replicate 31 0)).isSome = true",
        "(parse (List.replicate 33 0)).isSome = true",
        "(parse (wire (bytes32 (words (2^96-1))))).isSome = false",
        "(parse (wire (bytes32 (words (2^96))))).isSome = true",
        "(parse (wire (bytes32 (words (2^95))))).map value = some 1",
    ]
    examples(work, "import TotalLifecycle\nopen Ghost.TotalWords\n" + SEED, claims, True)
    print(f"Rejected {len(claims)} false accounting claims.")


def main(work):
    require(work != HERE, "Use an isolated counter directory")
    require({p.stem for p in HERE.glob("*.lean")} == set(MODULES), "Review counter module set")
    supply(work)
    # The separate code proof job re-extracts these same sources and
    # exercises the correspondence checks. Build only the four dependencies.
    for name in ("ExtractedGo", "ExtractedRust", "RustBuilderProofs", "GoCoreProofs"):
        dep = name + ".lean"
        shutil.copyfile(HERE.parent / "codeproofs" / dep, work / dep)
        compile_module(work, name)
    seen = set()
    for name in MODULES:
        path = work / (name + ".lean")
        source = HERE / path.name
        if name not in GENERATED:
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), "Changed counter projection " + name)
        seen.update(compile_module(work, name))
    require(seen == REQUIRED, f"Unexpected counter results {sorted(seen ^ REQUIRED)}")
    drift(work)
    reject(work)
    print(f"Checked {len(seen)} results for stored amounts.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
