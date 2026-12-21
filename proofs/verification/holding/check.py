"""Kernel checks for one-time holding requests."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "ChallengeTime ChallengeBook DeadlineQueue ActiveRequest HoldView HoldEvidence OneAnswer "
    "HoldSamples HoldCases "
).split()
REQUIRED = {"Ghost.HoldCheck." + name for name in (
    "saturated before openIff cannotAccept issueIff liveUntouched issued verifyIff consume refused "
    "atMostOne pruneCredit cost account fromEmpty withoutIssue replayExcluded add popExact "
    "cleanExact retained orderPreserved emptyAfterIdle stableDeadline usedBeforeExpiry frozen "
    "staysConsumed finishRequired retry newWindow expiryNeverRenews trackedInsert exactRoots "
    "twoNewer checkedSub currentIff reuse acceptedIff changedState statement parameters "
    "fingerprintMatches commonStatement fresh answerMeans afterUse freshSlot keepOther noChange "
    "separate once completeCycle nextBlock changed compared single expiredDuring cap tied "
    "separateIssues "
).split()}


def main(work):
    observed = work / "HoldObserved.lean"
    require(observed.is_file(), "Missing answers from the Rust verifier")
    seen = set()
    for name in MODULES:
        if name == "HoldCases":
            data = run([*bridge["LEAN"], "-o", "HoldObserved.olean", observed.name], work,
                       LEAN_PATH=str(work))
            require(not data.strip(), "Unexpected declarations in the recorded cases")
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
    (bad / "Second.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : (run none events).accepted = 2 := by decide\n")
    bridge["must_reject"](bad, "Second.lean", "a second answer to one outstanding request")
    (bad / "Never.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : (verify true true 1 1 none).1 = .accepted := by decide\n")
    bridge["must_reject"](bad, "Never.lean", "an unissued request")
    (bad / "Changed.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : matchesView (sampleView 7) trial = true := by decide\n")
    bridge["must_reject"](bad, "Changed.lean", "a changed spent-marker root")
    (bad / "Tree.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : matchesView (sampleView 5) trial = true := by decide\n")
    bridge["must_reject"](bad, "Tree.lean", "a changed data root")
    (bad / "Network.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : matchesView (sampleView 1) trial = true := by decide\n")
    bridge["must_reject"](bad, "Network.lean", "a switched network")
    (bad / "Depth.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : matchesView (sampleView 2) trial = true := by decide\n")
    bridge["must_reject"](bad, "Depth.lean", "an unsettled tree")
    (bad / "Expires.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : (verify true true 19 20 (some ⟨20,false⟩)).1 = .accepted := by decide\n")
    bridge["must_reject"](bad, "Expires.lean", "an answer crossing its deadline")
    (bad / "Short.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : deadline (maxTime - 1) 3 = 1 := by decide\n")
    bridge["must_reject"](bad, "Short.lean", "a deadline wrapping around")
    (bad / "Used.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : (issue 7 3 (some ⟨8,true⟩)).1 = true := by decide\n")
    bridge["must_reject"](bad, "Used.lean", "an early reissue of a used value")
    (bad / "Failed.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : (verify true false 5 5 (some ⟨8,false⟩)).2 = some ⟨8,true⟩ := by decide\n")
    bridge["must_reject"](bad, "Failed.lean", "a bad answer consuming a live request")
    (bad / "Tied.lean").write_text(
        "import HoldCases\nopen Ghost.HoldCheck\n"
        "example : (clean 12 14 [(12,1),(12,3),(13,2),(14,4)]).length = 3 := by decide\n")
    bridge["must_reject"](bad, "Tied.lean", "keeping a tied expired deadline")
    print(f"Checked {len(seen)} data holding request results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
