"""Rebuild both statement projections in isolation and check the Lean proofs."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODULES = (
    "FieldLaw RevealEquations Conservation MarkerStep SpendOnce OpeningLayout NodeWire "
    "Opening Wire Retained Accounting Leaf Membership Identity Change Interval Index Holding Content Binding "
    "Sample SampleValues Examples Outcomes BoundCases RootStep RootIndex Branch BranchCases"
).split()
REQUIRED = {
    *("Ghost." + t for t in "amountBytes conservation sequenceConservation emptyCannotPay".split()),
    *("Ghost.Root." + t for t in (
        "locate lowest keepEarlier dropFirst moveIsRebuild atFork probePrefix answer eligible orphanExcluded "
        "backedByHeader stillChecksOnSide movingView mismatchedEntry faultRefused walkOK fallback "
        "lookupBounds canonicalCost canonicalHit"
    ).split()),
    *("Ghost.Spend." + t for t in (
        "recordedOccupied recordedOnce accounting spendOnce alreadyUsed consumed "
        "releaseExcludesRevoke firstWins separateAccounts"
    ).split()),
    *("Ghost.Opening." + t for t in (
        "sameBytes sameDigest verifiedMarker privateHold framing headers amountFields connectMarker "
        "charged sameSlot rollback recorded retainedAttempt onePerOpening previouslyUsed uniqueWin "
        "dataExclusive claimExcludesPayout coinValue budget oneInputBudget feeSplit sharedBalance "
        "noPartialChange dataReserveSettlement recode commitmentFormats leafLink hiddenMessage "
        "actualChange actualInput equalLeaf traceRoot memberRoot sameOpening onePerCommitment "
        "recordMatches consumesChange changeBudget between exactInsert indexAgreement "
        "absenceExcludesSpend privateGap authenticatedInputs holdingUnspent holdingDoesNotSpend "
        "dataEffects noHoldAfterRetainedUse Sample.canonical Sample.stable Sample.constrains "
        "contentFormat dataContentMatches holdContentMatches sameContent purposeMeans decision "
        "logUnique revokeRulesOutRelease bindingFormat bindingDigest fieldsAgree paymentBound "
        "dataBound holdingBound differentPurpose separateDomains inHistory selectedRoot "
        "replayAppend branchState alignedAfter supportedAppend incomingRoots supportedSound origin "
        "checkedAfter checkedAlways retainedOrigin oneAfterReorg noReleaseAfterReorg"
    ).split()),
    *("Ghost.Opening.Samples." + t for t in (
        "coinFields dataFields checkedPayments checkedData allReachable alternatives charges "
        "actualWins exactChange changePaid positiveSpend retainedExamples "
        "exampleContent releaseContent coinsBound actionsBound alternativeBindings "
        "startOK takesPayment takesReplacement observedReorg droppedRoot singlePaid commitThen"
    ).split()),
}
LEAN = ["lean", "-j1", "-t0", "-DmaxRecDepth=8192", "-DwarningAsError=true"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(args, directory, **env):
    result = subprocess.run(args, cwd=directory, env={**os.environ, **env},
                            stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def rust(work, node, lib, mode):
    root = work / mode
    root.mkdir()
    dest = root / "proofs"
    run([sys.executable, "-B", HERE / "stage-opening.py", mode, node, lib, dest], root)
    projection = root / "OpeningLayout.lean"
    out = run(["cargo", "test", "--locked", "--lib", "--",
               "air::amount_check::", "--test-threads=1"], dest,
              GHOST_PROJECTION=str(projection), CARGO_TARGET_DIR=str(root / "cargo"),
              CARGO_PROFILE_TEST_OPT_LEVEL="0", CARGO_PROFILE_TEST_DEBUG="0",
              CARGO_PROFILE_TEST_INCREMENTAL="false")
    for test in ("ordinary_amount_constraints_match_the_checked_equations",
                 "opening_check::project_openings"):
        require(out.splitlines().count(f"test air::amount_check::{test} ... ok") == 1,
                f"{mode} did not execute {test}")
    require(projection.read_bytes() == (HERE / projection.name).read_bytes(),
            f"{mode} statement layout changed")
    require((root / "SampleValues.lean").is_file(), "Missing example traces")
    print(f"Checked the {mode} statement projection and all rows of seven synthetic cases.", flush=True)
    return projection


def check_axioms(log, name):
    found = set()
    for line in log.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        require(m, f"Unexpected output for {name}: {line}")
        deps = set(m[2].split(", ")) if m[2] else set()
        require(deps <= AXIOMS, f"{m[1]} uses unexpected axioms {deps - AXIOMS}")
        found.add(m[1])
    return found


def drift(work):
    # Mutate a *generated* source after all digest checks. The first
    # marker byte comes from the root in this copy. The route theorem
    # must reject it even with freshly rebuilt dependencies.
    bad = work / "mismatch"
    bad.mkdir()
    for name in ("Opening", "OpeningLayout", "MarkerStep", "SpendOnce", "FieldLaw",
                 "Conservation", "RevealEquations"):
        shutil.copyfile(work / f"{name}.olean", bad / f"{name}.olean")
    wire = (work / "NodeWire.lean").read_text()
    correct = "  if i < 64 then .envelope (11 + (i - 32)) else"
    require(wire.count(correct) == 1, "Review the changed marker mapping")
    change = "  if i = 32 then .envelope nodeRoot else\n" + correct
    (bad / "NodeWire.lean").write_text(wire.replace(correct, change))
    run([*LEAN, "-o", "NodeWire.olean", "NodeWire.lean"], bad, LEAN_PATH=str(bad))
    source = "import Opening\nimport NodeWire\n"
    # Reuse the exact mapping definitions in the theorem under test.
    route = (work / "Wire.lean").read_text()
    prefix = route[route.index("namespace Ghost.Opening"):route.index("theorem framing")]
    test = route[route.index("theorem coinMarkerRoute"):route.index("theorem coinRemainderRoute")]
    (bad / "Misrouted.lean").write_text(source + prefix + test + "\nend Ghost.Opening\n")
    result = subprocess.run([*LEAN, "Misrouted.lean"], cwd=bad,
                            env={**os.environ, "LEAN_PATH": str(bad)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    require(result.returncode == 1 and "decide" in result.stdout and "false" in result.stdout,
            "Expected the marker theorem to reject the altered mapping.\n" + result.stdout)
    print("The kernel rejected the deliberately misrouted marker byte.")


def fork_drift(work):
    # Move the common ancestor outside the accepted interval in a
    # scratch copy and rerun the exact public boundary assertions.
    bad = work / "boundary"
    bad.mkdir()
    source = (work / "RootStep.lean").read_text()
    require(source.count("n ≤ fork") == 1, "Review the first-height comparison")
    (bad / "RootStep.lean").write_text(source.replace("n ≤ fork", "n < fork"))
    run([*LEAN, "-o", "RootStep.olean", "RootStep.lean"], bad, LEAN_PATH=str(bad))
    route = (work / "RootIndex.lean").read_text()
    test = route[route.index("theorem atFork"):route.index("theorem probePrefix")]
    (bad / "Excluded.lean").write_text(
        "import RootStep\nnamespace Ghost.Root\n" + test + "\nend Ghost.Root\n")
    result = subprocess.run([*LEAN, "Excluded.lean"], cwd=bad,
                            env={**os.environ, "LEAN_PATH": str(bad)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    require(result.returncode == 1 and "decide" in result.stdout and "false" in result.stdout,
            "Expected the boundary assertion to reject an exclusive fork.\n" + result.stdout)
    print("The kernel rejected the deliberately excluded common ancestor.")


def main(work, node, library):
    current = rust(work, node, HERE.parent, "current")
    pinned = rust(work, node, library, "pinned")
    require(current.read_bytes() == pinned.read_bytes(), "The two proof libraries disagree")
    shutil.copyfile(pinned, work / pinned.name)
    samples = current.with_name("SampleValues.lean")
    require(samples.read_bytes() == pinned.with_name(samples.name).read_bytes(),
            "The examples differ between the two proof libraries")
    shutil.copyfile(samples, work / samples.name)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        if not path.exists():
            shutil.copyfile(HERE / path.name, path)
        expected = samples if name == "SampleValues" else HERE / path.name
        require(path.read_bytes() == expected.read_bytes(), f"{name} disagrees with the source")
        print(f"Checking {name}", flush=True)
        output = run([*LEAN, "-o", f"{name}.olean", path.name], work, LEAN_PATH=str(work))
        seen.update(check_axioms(output, name))
    require(REQUIRED <= seen, f"Missing kernel results {sorted(REQUIRED - seen)}")
    drift(work)
    fork_drift(work)
    print("Checked the retained-use and accounting theorems against both projections.")


if __name__ == "__main__":
    main(*(Path(x).resolve() for x in sys.argv[1:]))
