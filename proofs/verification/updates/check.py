"""Kernel checks for source and numbered releases."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "SourceRecord Installer ReleaseTrust SavedFloor UpdateLog Hybrid Independent Inventory Choice Rebuild Site RecordRows UpdateCases "
).split()
REQUIRED = {"Ghost.Updates." + name for name in (
    "eligibleRecord oneRecordIff selectedRecord receiptConflict checkedBuild sameTarget "
    "floorMirror floorSigned conditions noDowngrade automatic sameAuthority sameApproval legacy "
    "newerMirror staleCheck decoded fixedMetadata both numbered fresh unconfigured expired notYet "
    "authorized boundPair localAuthority sameBytes notOlderApproval unchanged through afterSave "
    "interrupted resumable uniqueRetry recordBeforeRun rejected advances monotone splitLog recorded "
    "located authenticRun anchored afterFirst interruptedFloor initial previous enrolledState "
    "newReceipt highMirror lateReader interruptedExample rotate atExpiry needsBoth legacyBlocked "
    "heldThroughHandoff acrossRefreshes "
    "versionOrder singleChallenge independentRebuild publishedInventory publishedByName onlyCurrentDraft "
    "completeBuilds rebuiltPublication onlyMatchingDraft boundOfflinePublication "
    "explicitChoice onlyRequested manualStaysPut withoutConsent noUpdaterEnrollment "
    "exactBootstrap enrolledTrace withdrawnAfterSave "
    "advanceDespiteLoss signedContents olderBelow authorizedRotation cannotRelabel "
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
    bridge["reject_examples"](bad, "import UpdateCases\nopen Ghost.Updates\n", (
        ("NoPin", "authentic fixture none 200 first = true", "an unconfigured authority"),
        ("Unsigned", "authentic {fixture with offline := fun _ _ => false} (some 1) 200 first = true",
         "a release signature without offline approvals"),
        ("Rewind", "admits (state 5 7) 5 true ⟨6,1,1⟩ = true", "lowering the floor after interruption"),
        ("Substitute", "admits (state 7 7) 7 true ⟨7,1,2⟩ = true",
         "a different installer at the same build"),
        ("Expired", "authentic fixture (some 1) 2592100 first = true",
         "an approval at its expiry second"),
        ("Enroll", "admits (state 5 0) 5 true ⟨7,1,1⟩ = true", "automatic enrollment"),
        ("Replaced", "admits (state 7 7) 7 true ⟨8,2,2⟩ = true", "a new authority on an enrolled node"),
        ("OldAsset", "ready fixture (some 1) 200 (state 7 7) true {second with asset := 1} true = true",
         "an asset from the old release"),
        ("UnverifiedProgram", "ready fixture (some 1) 200 (state 7 7) true second false = true",
         "different running installer code"),
        ("Reissued", "authentic fixture (some 1) 200 {first with build := 8} = true",
         "substituting unparsed metadata"),
    ))
    bootstrap = (
        "import UpdateCases\nimport Hybrid\nopen Ghost.Updates\n"
        "def passBoth : Approvals := ⟨fixture.offline,fixture.offline⟩\n")
    (work / "Authorized.lean").write_text(bootstrap +
        "example : bootstrap fixture passBoth (some 1) 200 7 1 first = some 1 := by decide\n")
    run([*bridge["LEAN"], "Authorized.lean"], work, LEAN_PATH=str(work))
    for name, keys, number, digest, why in (
        ("ClassicalOnly", "{passBoth with hashBased := fun _ _ => false}", 7, 1, "missing hash-based approval"),
        ("HashOnly", "{passBoth with classical := fun _ _ => false}", 7, 1, "missing classical approval"),
        ("UnauthenticatedBuild", "passBoth", 8, 1, "a different expected build"),
        ("DifferentFile", "passBoth", 7, 2, "a different expected installer"),
    ):
        path = name + ".lean"
        (bad / path).write_text(bootstrap +
            f"example : bootstrap fixture ({keys}) (some 1) 200 {number} {digest} first = some 1 := by decide\n")
        bridge["must_reject"](bad, path, why)
    offline = (
        "import Independent\nimport Site\nimport UpdateCases\nopen Ghost.Updates\n"
        "def ticket : Recovery := ⟨1,42⟩\n"
        "def record : Review := ⟨1,ticket,ticket,ticket,⟨0,0,6⟩,⟨0,0,7⟩,1,1,(⟨0,0,7⟩,1)⟩\n")
    (work / "Offline.lean").write_text(offline + (work / "offline-rows.txt").read_text() +
        "example : witnessed ticket ticket ticket 10 1809 = true := by decide\n")
    run([*bridge["LEAN"], "Offline.lean"], work, LEAN_PATH=str(work))
    for name, term, why in (
        ("Replayed", "witnessed ⟨1,43⟩ ticket ticket 10 11", "a reused recovery challenge"),
        ("Late", "witnessed ticket ticket ticket 10 1810", "the recovery deadline"),
        ("RecoveryOnly", "permits fixture 1 1 (.recover ticket)", "recovery as installer approval"),
        ("OtherPair", "permits fixture 1 1 (.install {record with second := ⟨2,42⟩})",
         "a recovery response from a different pair"),
        ("Rebuild", "permits fixture 1 1 (.install {record with rebuilt := 2})",
         "different rebuilt bytes despite the same displayed confirmation"),
        ("StaleTag", "permits fixture 1 1 (.install {record with previous := ⟨0,0,7⟩})",
         "an independently recorded floor equal to the candidate"),
    ):
        path = f"Offline{name}.lean"
        (bad / path).write_text(offline + f"example : {term} = true := by decide\n")
        bridge["must_reject"](bad, path, why)
    sites = (
        "import Site\nopen Ghost.Updates\n"
        'def draft (web : Bool) (page pin : Nat) : Site := '
        '⟨web, [("index.html",page),("pin.json",pin)],10⟩\n'
        'def check (web : Bool) (page run pin : Nat) := '
        'canPublish 7 ⟨run,draft web page 3⟩ (draft web page pin) (draft web 1 2) 5 5\n')
    (work / "Refresh.lean").write_text(sites +
        "example : check true 1 7 3 := by unfold check; decide\n")
    run([*bridge["LEAN"], "Refresh.lean"], work, LEAN_PATH=str(work))
    for name, args, why in (
        ("Page", "true 9 7 3", "a changed entry page with a current statement"),
        ("Wallet", "false 1 7 3", "a rotating path in the wallet"),
        ("Attempt", "true 1 8 3", "a statement from another run"),
        ("Pin", "true 1 7 4", "a checkpoint changed after verification"),
    ):
        path = f"Altered{name}.lean"
        (bad / path).write_text(sites + f"example : check {args} := by unfold check; decide\n")
        bridge["must_reject"](bad, path, why)
    rebuilding = (HERE / "RebuildCases.lean").read_text()
    (work / "RebuildCases.lean").write_text(rebuilding)
    run([*bridge["LEAN"], "RebuildCases.lean"], work, LEAN_PATH=str(work))
    for name, change, why in (
        ("Source", "source := {spec with revision := 32}", "another node revision"),
        ("Companion", "source := {spec with companion := 49}", "an incorrect dashboard pin"),
        ("Platform", "source := {spec with target := 12}", "another release target"),
        ("Host", "host := 12", "a different native platform"),
        ("GoTarget", "goTarget := 12", "a different Go target"),
        ("NodeTool", "nodeCompiler := 1", "a node built with a different Go version"),
        ("DashTool", "dashboardCompiler := 1", "a dashboard built with the module minimum"),
        ("Node", "node := some 3", "a changed node digest"),
        ("Dash", "dashboard := some 3", "a changed dashboard digest"),
        ("MissingDash", "dashboard := none", "an absent dashboard result"),
    ):
        path = f"ChangedBuild{name}.lean"
        # An agreeing last build must not repair a disagreement in the middle.
        (bad / path).write_text(
            rebuilding + "\nexample : compareBuilds spec firstRead "
            + "{firstRead with " + change + "} [firstRead] = some programs := by decide\n"
        )
        bridge["must_reject"](bad, path, why)
    run([*bridge["LEAN"], "SourceExamples.lean"], work, LEAN_PATH=str(work))
    source = "import SourceRecord\nopen Ghost.Updates\ndef h : SourceHashes := ⟨11,12,13,14,15,0⟩\n"
    bridge["reject_examples"](bad, source, (
        ("UntrustedEvent", "matchesBuild 15 [(false,h)] .linuxARM 14", "a non-push source event"),
        ("MissingRecord", "matchesBuild 15 [] .linuxARM 14", "an absent source record"),
        ("OtherArchive", "matchesBuild 16 [(true,h)] .linuxARM 14", "a different source archive"),
        ("OtherTarget", "matchesBuild 15 [(true,h)] .linuxARM 13", "another target's executable"),
        ("OtherRebuild", "matchesBuild 15 [(true,h)] .linuxARM 9", "a mismatched local build"),
        ("Conflict", "matchesBuild 15 [(true,h),(true,{h with darwinAMD := 10})] .linuxARM 14",
         "a conflict on another platform"),
        ("ExtraMetadata", "matchesBuild 15 [(true,h),(true,{h with metadata := 1})] .linuxARM 14",
         "conflicting subject metadata with identical digests"),
    ))
    run([*bridge["LEAN"], "ChoiceRows.lean"], work, LEAN_PATH=str(work))
    publication = (HERE / "InventoryCases.lean").read_text()
    (work / "InventoryCases.lean").write_text(publication)
    run([*bridge["LEAN"], "InventoryCases.lean"], work, LEAN_PATH=str(work))
    for name, term, why in (
        ("NoOptIn", 'optIn "" ""', "a default daily schedule"),
        ("Veto", 'optIn "1" "1"', "a daily schedule despite an explicit veto"),
        ("ManualTimer", "!(requests false [(.timer,finishRetry)]).isEmpty",
         "a timer on a manual installation"),
        ("OldUpdater", "!(requests true [(.oldUpdater,finishRetry)]).isEmpty",
         "an old updater on an opted-in installation"),
        ("NoBinding", "offlinePublication fixture verifiedPair (some 1) 200 2 17 staged candidateRef none first",
         "an unbound installer"),
        ("OfflineRoot", "publishSample candidateRef {verifiedPair with hashBased := fun _ _ => false} staged",
         "an offline release missing one of its approvals"),
        ("OtherDraft", "publishSample candidateRef verifiedPair (⟨18,7,true⟩ :: staged)",
         "an offline release with another draft at the same version"),
        *((f"Binding{field}", f"publishSample {{candidateRef with {field} := 42}} verifiedPair staged",
           f"a different {field} in the signed context") for field in ("version", "revision", "run", "artifact")),
        ("MovedAsset", "recordedPublication {files with live := [(installer,15),(approval,13)]}",
         "two uploads exchanging identities"),
        ("SameID", "recordedPublication {files with draft := [(installer,13),(approval,13)], live := [(installer,13),(approval,13)]}",
         "reusing one upload identity"),
        ("SameName", "recordedPublication {files with expected := [approval,approval], draft := [(approval,13),(approval,15)], live := [(approval,13),(approval,15)], signed := [approval.subject,approval.subject]}",
         "an ambiguous local filename"),
        ("WrongLength", "recordedPublication {files with live := [({installer with size := 257},13),(approval,15)]}",
         "a different uploaded length"),
        ("ExtraSubject", "recordedPublication {files with signed := installer.subject :: files.signed}",
         "a repeated signed subject"),
        ("MissingSubject", "recordedPublication {files with signed := [installer.subject]}",
         "a missing signed subject"),
        ("WrongSubject", "recordedPublication {files with signed := [(installer.name,81),(approval.name,71)]}",
         "exchanging signed file digests"),
        ("WrongTag", "recordedPublication {files with signedRevision := 42}",
         "a signed record for a different revision"),
        ("StillMutable", "recordedPublication {files with immutable := false}",
         "a mutable release"),
        ("Twice", "beforePublishing 17 24 (ours :: versions) 3 4 5 [6]",
         "a duplicated draft identifier"),
        ("AlreadyLive", "beforePublishing 17 24 [⟨17,24,false⟩] 3 4 5 [6]",
         "excluding an already published version"),
        ("AnotherDraft", "beforePublishing 17 24 (versions ++ [⟨22,24,true⟩]) 3 4 5 [6]",
         "another draft of the selected version on a later page"),
        ("HigherVersion", "beforePublishing 17 24 (versions ++ [⟨22,25,false⟩]) 3 4 5 [6]",
         "a higher published version on a later page"),
        ("NoReviewer", "beforePublishing 17 24 versions 3 4 5 [3,4,5]",
         "reviews only by the publishing and building accounts"),
    ):
        path = f"Refuse{name}.lean"
        (bad / path).write_text(publication + f"\nexample : {term} = true := by decide\n")
        bridge["must_reject"](bad, path, why)
    print(f"Checked {len(seen)} release and publishing results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
