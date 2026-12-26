"""Compose two checked readers and verify the exact native data callbacks."""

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
    "receiptread": (
        "HeaderTypes ExtractedHeader HeaderInteger HeaderPrefix ExtractedRead ReadFields ReadTopics "
        "ReadVisits ReadOrdering ReadFailure ReadKinds ExtractedFields ReadLayout ReadRecords ReadBlock ReadFixtures"
    ).split(),
    "datarecovery": (
        "RecoveryLinks ExtractedData DataIndex DataRecord DataStream DataReplay DataTrial DataLifecycle "
        "DataOpenings DataSpends DataFixtures"
    ).split(),
}
MODULES = (
    "VisitTypes ExtractedVisitor VisitFields VisitTrace VisitWire VisitBlock VisitSpends VisitOpenings "
    "VisitCases ObservedCall ObservedHistory"
).split()
REQUIRED = {"Ghost.DataVisitor." + name for name in (
    "actualSpends added allGood allParsed appendEvent atSlot callbackAppend callbackSpend cleanPacket "
    "cleanStream commitOrigin dataRowFields decodeEquals emittedAsLogs endToEnd entriesAppend eventOrigin "
    "exactOpenings fixedNames fromAction fromActions fromBytes fromSelection logSizes markerUnique "
    "onError oneGood openingSource originated packetEntries parseIff purposeFromWire purposeIff "
    "rawEntries replaced replayGood resultOrder rootBeforeCalls rowBounds spendBytes spendEvent "
    "spendInBlock spendOrigin spendWidth streamBatch tipEntries topicBound unspentFromWire validEvents "
    "visitBatch visitResult visitsInOrder windowPackets"
).split()}
GENERATED = {"Ghost.DataVisitor." + name + str(i) for name, count in (
    ("Call", 17), ("History", 13)) for i in range(count)}


def parents(work, parts, bad):
    # The two preceding checks build these modules in the same isolated
    # invocation. Match checked source and translations before importing.
    reader = projection["READER"]
    data = projection["RECOVERY"]
    for package, names in PARENTS.items():
        root = work.parent / package
        for module in names:
            filename = module + ".lean"
            obj = module + ".olean"
            if package == "receiptread" and module.startswith("Header"):
                text = (HERE.parent / "headerparse" / filename).read_text()
            elif module == "RecoveryLinks":
                text = parts[filename]
            elif module == "ExtractedData":
                text = (root / filename).read_text()
                require(projection["digest"](text) == data["TRANSLATION"], "Review imported data guards")
            elif filename in reader["FORMS"]:
                text = reader["pinned"](root, filename)
            else:
                text = (HERE.parent / package / filename).read_text()
            require((root / filename).read_text() == text, f"Review checked {filename}")
            shutil.copyfile(root / obj, work / obj)
            shutil.copyfile(root / obj, bad / obj)


def controls(work, bad):
    base = "import ExtractedVisitor\n" + PRELUDE
    base += "".join(f"example : {claim} := by decide\n" for *_, claim in CHANGES)
    (bad / "Baseline.lean").write_text(base)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    for label, *_, claim in CHANGES:
        variant = (work / label / "ExtractedVisitor.lean").read_text()
        test = f"Altered{label}.lean"
        (bad / test).write_text(variant + PRELUDE + f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, f"the altered {label} rule")
    bridge["reject_examples"](bad, "import VisitCases\n" + PRELUDE, FALSE_CLAIMS)


def main(work):
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Review changed sources")
    for name, text in parts.items():
        require((work / name).read_text() == text, f"Review staged {name}")
    require((work / "parser/src/main.rs").read_bytes() == (HERE / "extract.rs").read_bytes(),
            "Review visitor translation")
    for name in projection["PINS"]:
        projection["pinned"](work, name)
    projection["changes"](work, parts)
    bad = work / "negative"
    bad.mkdir()
    parents(work, parts, bad)
    seen = set()
    for module in MODULES:
        source, obj = module + ".lean", module + ".olean"
        if source not in projection["PINS"]:
            shutil.copyfile(HERE / source, work / source)
        log = bridge["run"]([*bridge["LEAN"], "-o", obj, source], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](log, module))
        shutil.copyfile(work / obj, bad / obj)
    expected = REQUIRED | GENERATED
    require(seen == expected, f"Review data visitor results {sorted(seen ^ expected)}")
    controls(work, bad)
    print(f"Checked {len(REQUIRED)} local visitor proofs, {len(GENERATED)} compiled comparisons, "
          f"{len(CHANGES)} rule changes and {len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py WORK")
    main(Path(sys.argv[1]).resolve())
