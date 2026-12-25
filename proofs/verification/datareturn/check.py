"""Kernel checks for verified data recovery."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "RecoveredFile StreamedFile RecoveredNote RecoveredStatus RefreshRange RefreshHistory RecoveredDecision "
    "CheckedRange RecoveryExamples "
).split()
REQUIRED = {"Ghost.Recovery." + name for name in (
    "sizes separateChains actualBytes injective sizeLimit partition saved recover contentIdentity "
    "readBounds remainingExact feedIff streamCost streamedIff unchangedFile readerMatchesIff readerIdentity "
    "readerFrames readerCases "
    "fieldsIff acceptIff accepted repeated conflict noDuplicates freshRead wrongHistory found "
    "fromReceipt retainedAt noPurposeWithoutReceipts covers splice reaches contiguous unambiguous "
    "splitAt lastOf newest shifted replacement snoc retreat reverseSteps uniqueTail joins "
    "interrupted savedPrefix afterReplacement sameAsReplay provesPurpose onePurpose noRelease "
    "fileAndDecision compatIff visitIff acceptIffRange noWrap exactTip prefixRequired refreshWork "
    "correctReplay memoryLimit refreshCases associatedBytes storedLengths purposeCases noteCases "
    "fieldChecks changedPurpose "
).split()}


def main(work):
    observed = work / "RecoveryObserved.lean"
    require(observed.is_file(), "Missing cases from the Rust client")
    seen = set()
    for name in MODULES:
        if name == "RecoveryExamples":
            data = run([*bridge["LEAN"], "-o", "RecoveryObserved.olean", observed.name], work,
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
    bridge["reject_examples"](bad, "import RecoveryExamples\nopen Ghost.Recovery\n", (
        ("Prior", "accept (chosen 10) start (branch 9) = true",
         "accepting the old branch after replacement"),
        ("Forgot", "accept (chosen 9) start ((branch 9).drop 1) = true", "a missing first block"),
        ("Stale", "readAt ⟨1,12⟩ (report ⟨1,11⟩ .unspent none) = some (.unspent,none)",
         "status from a different tip"),
        ("Missing", "purpose (.spent 1) none = some 1", "a marker set treated as proof of release"),
        ("Wrong", "purpose (.spent 1) (some [2,1]) = some 1", "reading the following receipt"),
        ("ChangedSalt", "scan absent ⟨some 9,42⟩ (some validNote) = .found", "a changed public salt"),
        ("Duplicate", "scan (fun _ => some (42,3)) validLeaf (some validNote) = .found",
         "a repeated opening counted twice"),
        ("Conflict", "scan (fun _ => some (42,4)) validLeaf (some validNote) = .skip",
         "an inconsistent length silently ignored"),
        ("Short", "sizeResult 64 = 103", "a file missing a tag byte"),
        ("Late", "sizeResult 274877906880 ≠ 0", "a copy above the block counter bound"),
        ("Leftover", "rewind [] (branch 9) 0 = [(4,1)]", "retaining a discarded branch log"),
    ))
    for name, events, reason in (
        ("ExtraByte", "[.piece 5 [], .piece 6 []]", "accepting data after the declared length"),
        ("ShortRead", "[]", "accepting EOF before one declared byte"),
        ("FailedProbe", "[.piece 5 [], .failure]", "ignoring a failed EOF check"),
    ):
        (bad / (name + ".lean")).write_text(
            "import StreamedFile\nopen Ghost.Recovery\n"
            f"example : streamedInput 1 {events} = .accepted (fileInput [5]) := by decide\n")
        bridge["must_reject"](bad, name + ".lean", reason)
    print(f"Checked {len(seen)} authenticated recovery results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
