"""Replay the kernel checks, native comparisons and contrary examples."""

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
PRELUDE = "\nopen Ghost.Opening Ghost.CommitBody\n"
MODULES = (
    "BodyShared BodyTypes ExtractedRust ExtractedGo BodyCodec BodyAdmission BodyDeposit "
    "BodyReceipt BodyHandoff BodyFixtures ObservedBody"
).split()
REQUIRED = {"Ghost.CommitBody." + name for name in (
    "acceptedIff acceptedPrepared afterFields amountBound amountIff amountRefusal applied asArray "
    "assignment bounds coinRule debitGuard decodeDeposit decodedWidths effects extendPrefix fieldsOfFrame "
    "fpBytes frameBuilt frameIff frameImage gatesAgree goEncoder goOperand layout layouts noAssignment "
    "nonzeroIff notRouted noteRoundTrip octetAppend octetSlice okIff parseDeposit parseIff payloadOctets "
    "payloadWidth poolRoute prepareResult preparedBytes preparedDeposit preparedHandoff preparedIff "
    "preparedParse receiptAmount receiptBytes reconstruct recordPieces recorded rejectFingerprint "
    "rejectFrame rejectTag representsUnique reserveRule roundTrip rustConstructor rustCopiesFit "
    "rustDataValue rustOperand sliceEq stateRoute submitted typedBytes typedWidths wireInjective "
    "wordLayout wordUnique"
).split()}
GENERATED = {"Ghost.CommitBody.native" + name + str(i) for name, count in (
    ("Body", 8), ("Value", 10), ("Gate", 12)) for i in range(count)}
IMPORTED = {"Ghost.Opening." + name for name in (
    "readEqual vectorInjective wordRoundTrip sameAmount depositSizes depositEntry sameArray "
    "payloadUnique receiptSizeOfDeposit"
).split()}


def controls(work, bad):
    base = "import ExtractedRust\nimport ExtractedGo\n" + PRELUDE
    base += "".join(f"example : {claim} := by decide\n" for *_, claim in CHANGES)
    (bad / "Baseline.lean").write_text(base)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    for label, file, *_, claim in CHANGES:
        variant = projection["changed_path"](work / label, file)
        test = f"Altered{label}.lean"
        (bad / test).write_text(variant.read_text() + PRELUDE + f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, f"the altered {label} rule")
    bridge["reject_examples"](bad, "import BodyFixtures\n" + PRELUDE, FALSE_CLAIMS)


def main(work):
    native = projection["rust_sources"]()
    require(projection["source_digest"](native) == projection["SOURCE"], "Review changed sources")
    for filename, text in native.items():
        require((work / filename).read_text() == text, f"Changed projection for {filename}")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs"), ("extract.go", "extract.go")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    for _, filename, text in projection["overlay_files"]():
        require((work / filename).read_text() == text, f"Changed Go comparison {filename}")
    for filename in projection["PINS"]:
        projection["pinned"](work, filename)
    samples, _ = projection["rust_bytes"]((work / "native.txt").read_text())
    require((work / "cases.json").read_text() == projection["case_json"](samples), "Changed native cases")
    projection["check_variants"](work)

    seen = set()
    bad = work / "negative"
    bad.mkdir()
    for module in MODULES:
        source, obj = module + ".lean", module + ".olean"
        if module not in ("BodyShared", "ExtractedGo", "ExtractedRust", "ObservedBody"):
            shutil.copyfile(HERE / source, work / source)
        log = bridge["run"]([*bridge["LEAN"], "-o", obj, source], work, LEAN_PATH=str(work))
        names = bridge["check_axioms"](log, module)
        seen.update(names)
        shutil.copyfile(work / obj, bad / obj)
    expected = REQUIRED | GENERATED | IMPORTED
    require(seen == expected, f"Changed commitment results {sorted(seen ^ expected)}")
    controls(work, bad)
    print(f"Checked {len(REQUIRED)} local commitment proofs, {len(IMPORTED)} shared results, "
          f"{len(GENERATED)} compiled comparisons, {len(CHANGES)} rule changes and "
          f"{len(FALSE_CLAIMS)} false statements.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py WORK")
    main(Path(sys.argv[1]).resolve())
