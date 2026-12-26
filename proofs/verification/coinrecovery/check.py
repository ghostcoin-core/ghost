"""Kernel-check the coin scan model, compiled examples and false claims."""

from hashlib import sha256
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]
MODULES = (
    "Links Notes Matches Markers Status Records Stream Scan Refresh Reads Replay Observed Fixtures Examples"
).split()
REQUIRED = {"Ghost.CoinRecovery." + name for name in (
    "fallback malformedFirst contentsIff openedIff skippedIff discardedAt commitValue "
    "trackedIff freshIndex repeatSame repeatConflict firstRetained distinctStep distinctAll retainedAll "
    "conflictAll discardOrder spendIff spendThroughTip insertEntries undoInsert ledgerExact undoTrial retainPrefix "
    "chooseIff finalOnly spentIff zeroIff waitingIff settledIff laterSpend exactContext wrongContext ownedIff "
    "ownedEvidence validRecord exactPosition uniquePosition cannotRollSameBlock rollFinal markerFresh "
    "recordsCons recordsExact distinctSpends orNone ensureIff genesisIff gateIff streamIff publicIff "
    "rejectionPoint rootOrder publication allSpends uniqueSpends openedHeight openingStable openedStable "
    "rowsBook applyStable suspendedPaths stageProjection projections scanProjections discardedHistory "
    "markerHistory noRepeatAuthorities successIff acceptedIff commitOnly rollback rollbackLeaves wrongSession "
    "publicFirst conflictLast tipStamped usedSinceSave successfulRange recordIndependence packetIndependence "
    "publicIndependence readsExact sameReadCount storedProjection throughSaved laterOnly captured refreshSaved "
    "newCapture replay equalToReplay evidenceAppend storedBoundary fromFullReplay fromRefresh checkedPrefix "
    "twoScans selectedMarkers compiledScans compiledRefreshes compiledRollover compiledChoices"
).split()}

FALSE_CLAIMS = (
    ("WrongFormat", "readNote ⟨.malformed,true,.unrelated⟩ = .unrelated",
     "a malformed current note falling back to the shorter encoding"),
    ("HiddenDiscard", "runFull [[9],[],[]] 0 0 = [3,0,0,0]",
     "silently deleting a malformed note instead of reporting the discard"),
    ("ChangedValue", "inspectNote 1 (event 0 7) = .skip", "ignoring an inconsistent published amount"),
    ("Repeated", "(runFull [[1,2],[],[]] 0 0)[2]? = some 2", "counting a duplicate as two coins"),
    ("EarlyConflict", "runFull [[1,3],[],[]] 0 0 = [1,10,0]",
     "stopping the public stream on a private conflict"),
    ("MaskError", "runFull [[1,3],[],[]] 3 5 = [3,10,0]",
     "hiding a later public root mismatch behind a private conflict"),
    ("RootOrder", "runFull start 3 19 = [3,9,3]", "checking the marker root before the coin root"),
    ("Short", "(full start 0 9).2.success = true", "accepting an incomplete history"),
    ("Sentinel", "recordCheck { count := noPosition, width := capacity-1 } 2 "
     "{ event (capacity-1) 1 with tree := 255 } = none", "using the reserved global position"),
    ("Spend", "(runFull [[1],[4],[]] 0 0)[8]? = some 4", "a recently spent coin remaining settled"),
    ("UnsettledFinal", "choose 5 2 (some ⟨3,10⟩) (some ⟨4,9⟩) = some ⟨3,10⟩",
     "using the current tree when the final root is too recent"),
    ("Stale", "ownedAt ⟨1,10,7⟩ ⟨1,11,7⟩ (.settled ⟨2,8⟩) (some 4) = some (some (⟨2,8⟩,4))",
     "using a path at a different tip"),
    ("Checkpoint", "(runRefresh [[5],[6],[23],[]] 5 4).2[0]? = some 5",
     "committing a provisional prefix after an error"),
    ("Replaced", "(runRefresh [[],[]] 0 0).1[16]? = some 1",
     "carrying a spend from a replaced suffix"),
    ("Trim", "(runRefresh [[5],[6]] 0 0).2[1]? = some 4",
     "retaining tail markers past the saved boundary"),
    ("Undo", "entries (rewindTo (fun _ _ => 0) (inserted [⟨0,0,0,0⟩] 0 4 2) 1) = [(4,2)]",
     "leaving a removed marker behind"),
)


def main(work):
    source = projection["extract"](projection["pinned"]())
    require((work / "observe.rs").read_text() == source, "Changed Rust extraction")
    require((work / "CoinLinks.lean").read_text() == projection["shared"](), "Changed shared range proof")
    require(sha256((work / "CoinObserved.lean").read_bytes()).hexdigest() == projection["OBSERVATIONS"],
            "Changed Rust observations")
    seen = set()
    bad = work / "negative"
    bad.mkdir()
    for module in MODULES:
        name = "Coin" + module
        dest = work / f"{name}.lean"
        if module not in ("Links", "Observed"):
            shutil.copyfile(HERE / dest.name, dest)
        obj = name + ".olean"
        output = bridge["run"]([*bridge["LEAN"], "-o", obj, dest.name], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
        shutil.copyfile(work / obj, bad / obj)
    require(seen == REQUIRED, f"Unexpected coin scan results {sorted(seen ^ REQUIRED)}")
    bridge["reject_examples"](bad, "import CoinExamples\nimport CoinReads\n"
                             "open Ghost.CoinRecovery Ghost.CoinRecovery.Fixtures\n", FALSE_CLAIMS)
    print(f"Checked {len(seen)} coin recovery results and rejected {len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
