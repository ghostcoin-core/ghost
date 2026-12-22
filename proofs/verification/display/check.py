"""Kernel checks for a payment on the selected branch."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "PaymentBatch BatchRows BatchCases CheckedPages CoinHistory CoinStream CoinResume "
    "CurrentBlock ConfirmHistory DisplayPayment HintWindow DisplayRows DisplayCases "
).split()
REQUIRED = {"Ghost.Display." + name for name in (
    "uniqueCoinAncestor receiptHistory streamPositions sealedCoinHistory latestCoinPath "
    "checkedCoinResume resumedCoinHistory holderRowsStable amountCountOnce "
    "checkedSlice kept renewed lostView sources selected stable moved retired fork shortened missing noEvidence "
    "beforeStart joined keeps heldThrough origin afterLoss newProof afterDisagreement "
    "afterReplacement grounded backed inclusion success retained paidOnce positionAndSize "
    "exactWindow width limited inRange newestFirst unique hit absent allRows replacement declined "
    "oldBranchBack exactReplyIds orderedCost evidenceBudget continueReading batchReader "
).split()}


def main(work):
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the node")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    samples = (HERE / "CoinSamples.lean").read_text()
    (work / "CoinSamples.lean").write_text(samples)
    run([*bridge["LEAN"], "CoinSamples.lean"], work, LEAN_PATH=str(work))
    for label, statement, reason in (
        ("WrappedCounter", "readBlocks ⟨0,2^32-1⟩ [[last]] = some ⟨0,0⟩",
         "a wrapped full-tree count"),
        ("RolloverMidBlock", "(readBlocks ⟨0,2^32-1⟩ [[last,nextTree]]).isSome",
         "a rollover inside a block"),
        ("EarlyAdvance", "(readBlocks ⟨0,2^32-1⟩ [[nextTree]]).isSome",
         "an early change of tree"),
        ("ReservedSlot", "(readBlocks ⟨255,2^32-1⟩ [[atSlot 255 (2^32-1)]]).isSome",
         "use of the reserved final global slot"),
        ("DoubleOpen", "(consumeFrames code [2] [[start,paid],[spent]]).isSome",
         "opening the same batch twice"),
        ("AbsentFinal", "consumeFrames code [1,2] [[start,paid]] = some []",
         "finishing without the last checked batch"),
        ("ChangedBoundaries", "(consumeFrames code [1,2] [[start],[paid,spent]]).isSome",
         "changed batch boundaries during local opening"),
        ("FirstMatch", "selectedPath [[earlier],[],[newest,paidOut],[]] = some 7",
         "keeping an earlier match across batches"),
        ("ExpiredSelection", "selectedPath [[earlier,newest],[paidOut,waiting]] = some 19",
         "falling back to an earlier coin while a newer one waits"),
        ("SpentSelection", "selectedPath [[earlier],[newest],[paidOut]] = some 29",
         "using a spent match for a path"),
        ("ParentSkip", "earlierCoins view spent [[start]] = some start",
         "skipping the immediate parent"),
        ("OtherCursor", "earlierCoins view spent [[{paid with receipts := 3}]] = some {paid with receipts := 3}",
         "altering a committed receipt under the same ancestor label"),
        ("EmptyBatch", "earlierCoins view spent [[],[paid,start]] = some start",
         "an empty ancestor batch"),
        ("LookupNotEmpty", "(restoreCoins view {start with roots := (3,8,5)} []).isSome",
         "a nonempty lookup root at the recovery boundary"),
        ("MarkerNotEmpty", "(restoreCoins view {start with roots := (3,4,10)} []).isSome",
         "a nonempty marker root at the recovery boundary"),
        ("SkippedBlock", "(restoreCoins view start [spent]).isSome",
         "an incomplete forward receipt path"),
        ("IntermediateSpend", "(restoreCoins {view with markerRoot := fun xs => if xs = [original] then 0 else view.markerRoot xs} start [paid,spent]).isSome",
         "an intermediate marker mismatch despite a correct final root"),
        ("SaltOmitted", "restoreCoins view start [paid,spent] = some (spent,[original,{remainder with appended := {remainder.appended with salt := none}}])",
         "dropping a receipt salt from the remainder"),
    ):
        file = f"{label}.lean"
        (bad / file).write_text(samples + f"\nexample : {statement} := by decide\n")
        bridge["must_reject"](bad, file, reason)
    resume = "import CoinResume\n" + samples + """
def again := atSlot 0 2
def priorTip : CoinHeader := ⟨14,13,3,(11,12,10),3⟩
def newTip : CoinHeader := ⟨15,14,4,(11,12,10),0⟩
def bestAt (n : Nat) := [start,paid,spent,priorTip,newTip][n]?
def branchView : CoinEvidence :=
  {view with header := fun k => if k = 15 then newTip else if k = 14 then priorTip else view.header k
             entries := fun r => if r = 3 then [again] else view.entries r
             markerRoot := fun xs => if remainder ∈ xs then 10 else 5}
def branchHistory (h : CoinHeader) :=
  if h = priorTip ∨ h = newTip then [original,remainder,again] else history h
example : ValidCoins branchView
    (fun h => h = start ∨ h = paid ∨ h = spent ∨ h = priorTip ∨ h = newTip) branchHistory := by
  constructor <;> intro h present <;> rcases present with rfl | rfl | rfl | rfl | rfl <;> decide
def tailBlocks := [spent,priorTip,newTip]
def continued (best : Nat → Option CoinHeader) (hs : List CoinHeader) :=
  resumeCoins branchView best paid priorTip [original] ⟨0,1⟩ hs
def values (r : Nat) := if r = 1 ∨ r = 3 then [40] else []
example : replayCoins branchView start [paid] = some (paid,[original],⟨0,1⟩) := by decide
example : continued bestAt tailBlocks =
    some (newTip,[original,remainder,again],⟨0,3⟩) := by decide
example : continued bestAt tailBlocks =
    replayCoins branchView start (paid :: tailBlocks) := by decide
example : amountCount values 40 [start,paid] + amountCount values 40 tailBlocks = 2 := by decide
"""
    (work / "ResumeCases.lean").write_text(resume)
    run([*bridge["LEAN"], "ResumeCases.lean"], work, LEAN_PATH=str(work))
    for label, statement, reason in (
        ("OtherBoundary", "(continued (fun n => if n = 1 then some {paid with id := 71} else bestAt n) tailBlocks).isSome",
         "resuming past a replaced settled block"),
        ("OtherOldTip", "(continued (fun n => if n = 3 then some {priorTip with id := 72} else bestAt n) tailBlocks).isSome",
         "resuming past a replaced prior tip"),
        ("MissingOverlap", "(continued bestAt [priorTip,newTip]).isSome",
         "skipping the first previously unsettled block"),
        ("TipCursor", "(resumeCoins branchView bestAt paid priorTip [original] ⟨0,3⟩ tailBlocks).isSome",
         "resuming from the tip position instead of the settled position"),
        ("ResumedRoot", "(resumeCoins {branchView with markerRoot := fun xs => if xs = [original,remainder] "
         "then 0 else branchView.markerRoot xs} bestAt paid priorTip [original] ⟨0,1⟩ tailBlocks).isSome",
         "ignoring a wrong intermediate spent root during a resume"),
        ("OldMatchSpent", "holderRows (fun x => x == original) (fun _ => 17) [original,remainder] = [(original,false)]",
         "keeping an old match unspent after its marker appears"),
        ("NewMatch", "holderRows (fun _ => true) (fun _ => 19) [original,again] = [(original,false)]",
         "omitting a new match from the holder's results"),
        ("CountOverlap", "amountCount values 40 [start,paid,spent,priorTip] + amountCount values 40 tailBlocks = 2",
         "counting through the old tip and then counting its last two blocks again"),
    ):
        file = f"{label}.lean"
        (bad / file).write_text(resume + f"\nexample : {statement} := by decide\n")
        bridge["must_reject"](bad, file, reason)
    (bad / "OldSalt.lean").write_text(
        "import CheckedPages\nopen Ghost.Display\n"
        "example : matchesReceipts [⟨0,0,[1],[2],some [3]⟩] [⟨0,0,[1],[2],none⟩] = true := by decide\n")
    bridge["must_reject"](bad, "OldSalt.lean", "reusing an old salt for a matching leaf")
    (bad / "Stale.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : recheck (some first) (movedHint false) = some first := by decide\n")
    bridge["must_reject"](bad, "Stale.lean", "keeping an old success on a new branch")
    (bad / "HintAlone.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : recheck none (movedHint false) = some later := by decide\n")
    bridge["must_reject"](bad, "HintAlone.lean", "completing from a hint alone")
    (bad / "NoView.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : recheck (some first) ⟨none,some later,true⟩ = some later := by decide\n")
    bridge["must_reject"](bad, "NoView.lean", "displaying success after losing agreement")
    (bad / "Unconfirmed.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : recheck none ⟨some reorg,some first,true⟩ = some first := by decide\n")
    bridge["must_reject"](bad, "Unconfirmed.lean", "using a different block at the same height")
    (bad / "TooMany.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : (candidates (branch (2^48) 1)).length = 17 := by decide\n")
    bridge["must_reject"](bad, "TooMany.lean", "a seventeenth fallback block")
    (bad / "Back.lean").write_text(
        "import DisplayCases\nopen Ghost.Display\n"
        "example : observe (some first) [movedHint false,⟨some (branch 100 60),none,false⟩] = some first := by decide\n")
    bridge["must_reject"](bad, "Back.lean", "reviving an old confirmation without evidence")
    (bad / "Duplicate.lean").write_text(
        "import PaymentBatch\nopen Ghost.Display\n"
        "example : fitsBatch 1 3 [1,2,2] = true := by decide\n")
    bridge["must_reject"](bad, "Duplicate.lean", "a repeated reply for a missing slot")
    (bad / "ResetBudget.lean").write_text(
        "import PaymentBatch\nopen Ghost.Display\n"
        "example : payBytes 8 ([3,4] ++ [3]) = some 5 := by decide\n")
    bridge["must_reject"](bad, "ResetBudget.lean", "starting the byte budget again mid-block")
    print(f"Checked {len(seen)} payment confirmation results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
