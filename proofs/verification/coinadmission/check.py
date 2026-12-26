"""Kernel-check public payment guards and link the existing recovery, plan and encoder."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]
rules = projection["CONTROLS"]
CHANGES, FALSE_CLAIMS, PRELUDE = (rules[name] for name in ("CHANGES", "FALSE_CLAIMS", "EXAMPLES"))

PARENTS = {
    "coinrecovery": (
        "CoinLinks CoinNotes CoinMatches CoinMarkers CoinStatus CoinRecords CoinStream CoinScan CoinRefresh CoinReplay"
    ).split(),
    "revealencoding": (
        "EncodingTypes ExtractedEncoding EncodingChecks EncodingLayout EncodingSlices EncodingResult"
    ).split(),
}
SHARED = {"Ghost.Claim." + name for name in (
    "partPlan fullPlan claimPlan approved conserved builderBalance destinations holderEvidence payoutNumber "
    "zeroOnlyAfterFull lastNumber intentUnique"
).split()}
MODULES = (
    "PayTypes ExtractedPayment PayChecks PayNumbers PayChoices PayPacket PayHistory PayOrigin "
    "PayCases ObservedPayment PayExamples"
).split()
GENERATED = {f"Ghost.CoinAdmission.check{i}" for i in range(66)} | {"Ghost.CoinAdmission.observedEach"}
REQUIRED = {"Ghost.CoinAdmission." + name for name in (
    "appended approvalIff approvedAt approvedWords arithmetic balance changedRoot checkedDifference "
    "clearIff compiledAmounts compiledDecisions completeCalls constructorIff exactFields exactPlan "
    "fieldValue fromDecision fromRefresh fullIff historyToPacket initialSource initialZero injective "
    "mappedIff matchingIff openingIff packStep packedSize packetBudget partialBounds partialIff pass "
    "passPrefix plannedIff positiveChangeExists postIff prependAppend priceIff readAtTip readPacked "
    "receiptBudget rejection replacement replacementSpend reservedIff retainedOrOpened sameStatus "
    "selectedRoot settledIff spentFirst submissionIff widths wrongContext zeroWord"
).split()}


def parents(work, bad):
    # Use the checked objects from sibling directories of this fresh run.
    for package, names in PARENTS.items():
        root = work.parent / package
        for module in names:
            filename = module + ".lean"
            obj = module + ".olean"
            checked = (root / filename).read_text()
            if module == "CoinLinks":
                require(checked == projection["RECOVERY"]["shared"](), "Review imported range rules")
            elif module == "ExtractedEncoding":
                require(projection["digest"](checked) == projection["ENCODING"]["LOWERED"],
                        "Review imported encoding rules")
            else:
                require(checked == (HERE.parent / package / filename).read_text(), f"Review checked {filename}")
            shutil.copyfile(root / obj, work / obj)
            shutil.copyfile(root / obj, bad / obj)

    # Recheck the standalone plan here. No browser or extra build stage.
    shutil.copyfile(HERE.parent / "claim/ClaimPolicy.lean", work / "ClaimPolicy.lean")
    output = bridge["run"]([*bridge["LEAN"], "-o", "ClaimPolicy.olean", "ClaimPolicy.lean"],
                           work, LEAN_PATH=str(work))
    require(bridge["check_axioms"](output, "ClaimPolicy") == SHARED, "Review claim policy results")
    shutil.copyfile(work / "ClaimPolicy.olean", bad / "ClaimPolicy.olean")


def controls(work, bad):
    base = "import ExtractedPayment\n" + PRELUDE
    base += "".join(f"example : {claim} := by decide\n" for *_, claim in CHANGES)
    (bad / "Baseline.lean").write_text(base)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    for label, *_, claim in CHANGES:
        variant = (work / label / "ExtractedPayment.lean").read_text()
        test = f"Altered{label}.lean"
        (bad / test).write_text(variant + PRELUDE + f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, f"the altered {label} rule")
    bridge["reject_examples"](bad, "import PayCases\nopen Ghost.CoinAdmission Ghost.CoinAdmission.Fixture\n", FALSE_CLAIMS)


def main(work):
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Review changed sources")
    for name, text in parts.items():
        require((work / name).read_text() == text, f"Review staged {name}")
    require((work / "parser/src/main.rs").read_bytes() == (HERE / "extract.rs").read_bytes(),
            "Review admission translation")
    for name in projection["PINS"]:
        projection["pinned"](work, name)
    projection["changes"](work, parts)
    bad = work / "negative"
    bad.mkdir()
    parents(work, bad)
    seen = set()
    for module in MODULES:
        source, obj = module + ".lean", module + ".olean"
        if source not in projection["PINS"]:
            shutil.copyfile(HERE / source, work / source)
        log = bridge["run"]([*bridge["LEAN"], "-o", obj, source], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](log, module))
        shutil.copyfile(work / obj, bad / obj)
    expected = REQUIRED | GENERATED
    require(seen == expected, f"Review admission results {sorted(seen ^ expected)}")
    controls(work, bad)
    print(f"Checked {len(REQUIRED)} local results, {len(SHARED)} payment-plan results, "
          "66 compiled cases, 7 amount checks, "
          f"{len(CHANGES)} rule changes and {len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py WORK")
    main(Path(sys.argv[1]).resolve())
