"""Kernel checks and negative controls for block validation."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
REQUIRED = {"Ghost.Validation." + name for name in (
    "firstClear firstRejected issueIff compareIff clearAppend clearOne issueRejected comparisonRejected "
    "sidecarsIff firstIndex scanStops scanCounts withdrawalsIff gasIff ancestorIff "
    "ancestorRefusal bodyIff bodyRejectedIff countZero randomXBodyIff withdrawalsRejected gasRejected "
    "shareDigest shareTail shareAll sameStateCheck failedRead publishedValues savedLoads "
    "rootLayout presenceLayout fieldMembership allFields absentIff noLookupsIff "
    "checkFieldIff fieldsIff clearCons treesIff presenceIff headerTreesIff treeReadFirst "
    "fieldRejected presenceRejected stateIff stateRejectedIff treeRejectedIff headerRejectedIff randomXStateIff "
    "validationIff bodyStops bodyDifferential stateDifferential maskCoverage "
    "maskDifferential presenceDifferential"
).split()}


def main(work):
    seen = set()
    for name in ("ValidationTypes", "ValidationLayout", "First", "Body", "Trees",
                 "Validation", "SharedRead", "ValidationRows", "ValidationCases"):
        path = work / f"{name}.lean"
        source = HERE / path.name
        if name not in {"ValidationLayout", "ValidationRows"}:
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"Review {name} against the node")
        result = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](result, name))
    require(seen == REQUIRED, f"Changed validation results {sorted(seen ^ REQUIRED)}")
    for name, claim in [
        ("Loaded", "(obtainTree (some 3) (.ok 4)).toOption = some 4"),
        ("ReadError", "(obtainTree none (.error 2)).toOption = some 0"),
        ("Reload", "loads (some 1) (some 2) = 1"),
        ("Sidecar", "firstSidecar 0 [⟨2, false⟩, ⟨1, true⟩, ⟨1, true⟩] = some (.sidecar 2)"),
        ("Quotient", "blobCheck gasPerBlob ⟨false, false, (0,0), (0,0), none, none, "
                     "[⟨1, false⟩], some 262144, true, true⟩ = none"),
        ("Ancestor", "ancestor ⟨false, false, (0,0), (0,0), none, none, [], none, false, true⟩ "
                     "= some .unknownAncestor"),
        ("Order", "validateState (fixturePost 127 1 63) = some .stateRoot"),
        ("Read", "validateState (fixturePost 1 1 16) = some (.mismatch .coinTreeRoot)"),
        ("Lookup", "validateState (fixturePost 15 0 0) = none"),
        ("Digest", "validateState (fixturePost 127 64 0) = none"),
        ("London", "first (presenceChecks true (fixturePost 7 0 0).roots) = none"),
    ]:
        test = f"Reject{name}.lean"
        (work / test).write_text(
            f"import ValidationCases\nimport SharedRead\nopen Ghost.Validation\nexample : {claim} := by decide\n")
        bridge["must_reject"](work, test, claim)
    print(f"Checked {len(seen)} validator results against the selected node.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
