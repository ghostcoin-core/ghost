"""Connect the checked data visitor and encoder to the native request gates."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
visitor = runpy.run_path(str(HERE.parent / "datavisitor/check.py"))
require = bridge["require"]
rules = projection["CONTROLS"]
CHANGES, FALSE_CLAIMS, PRELUDE = (rules[name] for name in ("CHANGES", "FALSE_CLAIMS", "EXAMPLES"))

PARENTS = {
    "datavisitor": (
        "VisitTypes ExtractedVisitor VisitFields VisitTrace VisitWire VisitBlock VisitSpends VisitOpenings"
    ).split(),
    "revealencoding": (
        "EncodingTypes ExtractedEncoding EncodingChecks EncodingLayout EncodingSlices EncodingResult EncodingFixtures"
    ).split(),
}
MODULES = (
    "AdmissionTypes ExtractedAdmission AdmissionOrder AdmissionRules AdmissionWire AdmissionRecovery "
    "AdmissionCases ObservedAdmission AdmissionExamples"
).split()
REQUIRED = {"Ghost.DataAdmission." + name for name in (
    "afterPrefix allCalls allGates alreadySpent approvalIff beforeOwner beforeWitness callsAtFailure "
    "compiledDecisions currentIff differentQuote feeBytes feeIff feeUnique firstError holdFromWire "
    "holdIff missingRoot ownerBeforePrice packetFields packetWidths pass quoteIff receiptToPacket "
    "recordFields refreshed releaseFromWire releaseIff replacement requestWords retainedSpend sameStatus "
    "sameTip selectedBytes sharedFeeError sharedStatus singleTip stale statusIff submissionIff "
    "successfulHold successfulRequest"
).split()}


def parents(work, bad):
    # All parent checks run first in fresh sibling directories. Validate
    # transitive inputs with the same checks the visitor uses to import them.
    model = visitor["projection"]
    parts = model["source"]()
    require(model["source_digest"](parts) == model["SOURCE"], "Review visitor sources")
    visitor["parents"](work, parts, bad)
    for package, names in PARENTS.items():
        root = work.parent / package
        for module in names:
            filename = module + ".lean"
            obj = module + ".olean"
            checked = (root / filename).read_text()
            if module == "ExtractedVisitor":
                model["pinned"](root, filename)
            elif module == "ExtractedEncoding":
                require(projection["digest"](checked) == projection["ENCODING"]["LOWERED"],
                        "Review imported encoding rules")
            else:
                require(checked == (HERE.parent / package / filename).read_text(), f"Review checked {filename}")
            shutil.copyfile(root / obj, work / obj)
            shutil.copyfile(root / obj, bad / obj)


def controls(work, bad):
    base = "import ExtractedAdmission\n" + PRELUDE
    base += "".join(f"example : {claim} := by decide\n" for *_, claim in CHANGES)
    (bad / "Baseline.lean").write_text(base)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    for label, *_, claim in CHANGES:
        variant = (work / label / "ExtractedAdmission.lean").read_text()
        test = f"Altered{label}.lean"
        (bad / test).write_text(variant + PRELUDE + f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, f"the altered {label} rule")
    bridge["reject_examples"](bad, "import AdmissionCases\n" + PRELUDE, FALSE_CLAIMS)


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
    require(seen == REQUIRED, f"Review admission results {sorted(seen ^ REQUIRED)}")
    controls(work, bad)
    print(f"Checked {len(REQUIRED)} local results including 70 compiled cases, "
          f"{len(CHANGES)} rule changes and {len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py WORK")
    main(Path(sys.argv[1]).resolve())
