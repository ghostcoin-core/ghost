"""Replay receipt decoding, kernel comparisons and contrary examples."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]
CHANGES = projection["CHANGES"]
FALSE_CLAIMS = projection["controls"]["FALSE_CLAIMS"]
PRELUDE = "\nopen Ghost.HeaderParse Ghost.ReceiptRead\n"
MODULES = (
    "HeaderTypes ExtractedHeader HeaderInteger HeaderPrefix ExtractedRead ReadFields ReadTopics "
    "ReadVisits ReadOrdering ReadFailure ReadKinds ExtractedFields ReadLayout ReadRecords ReadBlock ReadFixtures ObservedRead"
).split()
REQUIRED = {"Ghost.ReceiptRead." + name for name in (
    "advances allPreserved allTopics appendEvents batchIff blockIff coinIff commitRead commonHead "
    "deferredBlock deferredFold deferredIff holdGate holdOrdered holdReceipt holdRecord "
    "cursorBound cut deterministic emissions emitExact emitsLength eventIndex failedNoRecords fieldLimit "
    "finish firstStop fullPayload gasBound gateIff headIff headNumbers headWidth lastCut lastFieldIff "
    "layoutIff lengths logIff logWidths malformedAfter noHiddenCalls oneIff policyRead prefixSize "
    "pushValid readFieldIff readTopicsIff receiptIff recordsAppend rejectedAfter revealRead roomBound "
    "sameGas scanComplete scanLogsComplete scanLogsSound scanPrefix scanSound shortRead singleDeposit "
    "slicesFit statusIff stepScan stepSmaller stripIff takeLogIff topicWidths traceIff withFieldIff"
).split()}
IMPORTED = {"Ghost.HeaderParse." + name for name in (
    "split_exact digit_nonzero short_shape long_shape read_sound direct_label long_label "
    "read_complete read_exact canonical_nonempty canonical_size canonical_unique shiftOr digits_eq "
    "integer_cons integer_bound integer_width fold_fits length_fits link_fits minimal_lower minimal_zero "
    "minimal_length integer_head integer_injective canonical_integer_unique zero_padded"
).split()}
GENERATED = {"Ghost.ReceiptRead." + name + str(i) for name, count in (
    ("native", 47), ("batch", 3)) for i in range(count)}


def controls(work, bad):
    base = "import ExtractedFields\n" + PRELUDE
    base += "".join(f"example : {claim} := by decide\n" for *_, claim in CHANGES)
    (bad / "Baseline.lean").write_text(base)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    for label, filename, *_, claim in CHANGES:
        variant = (work / label / filename).read_text()
        prelude = "\nopen Ghost.HeaderParse\n" if filename == "ExtractedHeader.lean" else PRELUDE
        test = f"Altered{label}.lean"
        (bad / test).write_text(variant + prelude + f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, f"the altered {label} rule")
    bridge["reject_examples"](bad, "import ObservedRead\n" + PRELUDE, FALSE_CLAIMS)


def main(work):
    native = projection["source"]()
    require(projection["source_digest"](native) == projection["SOURCE"], "Review changed sources")
    for filename, text in native.items():
        require((work / filename).read_text() == text, f"Changed projection for {filename}")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs"),
                          ("fixtures.go", "fixtures.go")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    for filename in projection["PINS"]:
        projection["pinned"](work, filename)
    projection["variants"](work, native)

    seen = set()
    bad = work / "negative"
    bad.mkdir()
    for module in MODULES:
        source, obj = module + ".lean", module + ".olean"
        if source not in native and source not in projection["PINS"]:
            shutil.copyfile(HERE / source, work / source)
        log = bridge["run"]([*bridge["LEAN"], "-o", obj, source], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](log, module))
        shutil.copyfile(work / obj, bad / obj)
    expected = REQUIRED | GENERATED | IMPORTED
    require(seen == expected, f"Changed receipt results {sorted(seen ^ expected)}")
    controls(work, bad)
    print(f"Checked {len(REQUIRED)} local receipt proofs, {len(IMPORTED)} shared results, "
          f"{len(GENERATED)} compiled comparisons, {len(CHANGES)} rule changes and "
          f"{len(FALSE_CLAIMS)} false statements.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py WORK")
    main(Path(sys.argv[1]).resolve())
