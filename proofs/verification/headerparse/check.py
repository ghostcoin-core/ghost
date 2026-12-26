"""Kernel checks for the native header parser, source correspondence and replay."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]

MODULES = (
    "HeaderTypes ExtractedHeader HeaderInteger HeaderPrefix HeaderSpans HeaderScan HeaderRules "
    "HeaderDecode HeaderReaders HeaderMachine HeaderReplay ObservedHeader HeaderExamples"
).split()

REQUIRED = {"Ghost.HeaderParse." + name for name in (
    "accepted_valid advance_all bounded_records canonical_integer_unique canonical_nonempty "
    "canonical_size canonical_unique checked_exact checks_valid collect_exact complete_scan conforms_iff "
    "count_first cursor_exact decode_exact digit_nonzero digits_eq direct_label failure_exact fee_bounds "
    "fee_range fees_exact first_integer_error flat_unique fold_fits framed_length header_count "
    "header_replay input_preserved inspect_exact int_priority integer_bound integer_cons integer_head "
    "integer_injective integer_width layout length_fits link_bounds link_fits long_label long_shape "
    "machine_accepts machine_decode machine_exact malformed minimal_length minimal_lower minimal_zero "
    "next_exact next_progress noncanonical outer_exact overlong parse_error parse_exact position_count "
    "prefix_arithmetic prefix_replay read_complete read_exact read_positions read_sound reader_errors "
    "receipt_exact root_sizes roots_exact rule_count same_receipt saved_values scan_complete scan_empty "
    "scan_exact scan_failure scan_sound scan_unique shape_checked shiftOr short_shape size_priority "
    "slot_valid span_exact split_exact trailing_first unique_values unique_wire valid_number within_exact "
    "word_independent zero_padded "
).split()}

PRELUDE = "\nopen Ghost.HeaderParse\n"

ORIGINAL = {
    "Number": "numberSlot = 8",
    "Transactions": "txSlot = 4",
    "Fee": "feeSlot = 15",
    "Extra": "rules[12]? = some (.bytes 32)",
    "Literal": "redundant false 1 127",
    "Length": "¬tooSmall 56",
    "End": "fitsEnd 2 2",
    "Width": "intError (.int 1) [1] = none",
}

FALSE_CLAIMS = (
    ("Empty", "readPart [] ≠ none", "accepting an empty prefix"),
    ("Zero", "intError (.int 8) [0] = none", "encoding integer zero with a zero byte"),
    ("EmptyInt", "intError (.int 8) [] ≠ none", "refusing an empty integer"),
    ("Redundant", "readPart [129,127] ≠ none", "using a string prefix for a literal"),
    ("High", "readPart [129,128] = none", "refusing the one-byte value 128"),
    ("List", "readPart [193,1] = none", "applying a string-only guard to lists"),
    ("Small", "readPart (184 :: 55 :: List.replicate 55 2) ≠ none", "using a long tag for length 55"),
    ("Long", "readPart (184 :: 56 :: List.replicate 56 2) = none", "refusing length 56"),
    ("Leading", "readPart (185 :: 0 :: 56 :: List.replicate 56 2) ≠ none", "using a padded length"),
    ("Five", "¬invalidLength 1 5", "allowing a five-byte length"),
    ("Short", "readPart [130,1] ≠ none", "accepting a short payload"),
    ("Cut", "readWithin 20 1 [129] [128] ≠ none", "counting a byte outside the outer list"),
    ("Carry", "checkedSpan (2^32-1) 1 1 (2^32-1) (2^32-1) ≠ none", "wrapping the item end"),
    ("BadOuter", "decode [128] = .error .itemCount", "reading an outer string as a list"),
    ("WrongCount", "decode [192] = .error .rlp", "treating an empty list as malformed framing"),
    ("Trailing", "decode [193,192,1] = .error .itemCount", "checking nesting before trailing bytes"),
    ("Overlap", "decode [193,129,128] = .error .trailing", "checking trailing bytes before framing"),
    ("Late", "decode (216 :: (List.replicate 23 1 ++ [129])) = .error .itemCount",
     "ending the scan at field 23"),
    ("Cap", "(collect 0 (List.replicate 24 ⟨false,[],[1]⟩)).saved.length = 24", "retaining extra fields"),
    ("Endian", "integer [1,2] = 513", "using little-endian numbers"),
    ("Size", "sizeOK (.fixed 32) (List.replicate 31 1) = true", "shortening a fixed field"),
    ("Error", "intError (.int 1) [0,1] = some .integerRange", "checking width before a leading zero"),
    ("Charge", "feeSlot = 14", "taking the preceding field for the base fee"),
    ("Index", "slot [[1],[2]] 1 = [1]", "selecting the preceding slot"),
)


def controls(work, bad, units, observations):
    baseline = "import ExtractedHeader\n" + PRELUDE
    baseline += "".join(f"example : {p} := by decide\n" for p in ORIGINAL.values())
    (bad / "Baseline.lean").write_text(baseline)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    require(set(ORIGINAL) == {c[0] for c in projection["CHANGES"]}, "Missing source control")
    for label, _, _, before, after in projection["CHANGES"]:
        other = projection["read_units"](work / label)
        require(other == projection["changed"](units, before, after), f"Changed {label} projection")
        require((work / label / "ObservedHeader.lean").read_text() != observations, f"No change for {label}")
        changed, = (text for name, text in other.items() if text != units[name])
        name = f"Altered{label}.lean"
        (bad / name).write_text(changed + PRELUDE + f"example : {ORIGINAL[label]} := by decide\n")
        bridge["must_reject"](bad, name, f"the altered Rust {label} decision")
    bridge["reject_examples"](bad, "import HeaderExamples\n" + PRELUDE, FALSE_CLAIMS)


def main(work):
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Review changed header parser")
    for name, text in parts.items():
        require((work / name).read_text() == text, f"Changed {name} projection")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    units = projection["read_units"](work)
    digest = projection["digest"]
    require(digest(units["ExtractedHeader"]) == projection["TRANSLATION"], "Changed header rules")
    observations = (work / "ObservedHeader.lean").read_text()
    require(digest(observations) == projection["OBSERVED"], "Changed compiled header observations")
    bad = work / "negative"
    bad.mkdir()
    seen = set()
    for module in MODULES:
        src = module + ".lean"
        if module not in units and module != "ObservedHeader":
            shutil.copyfile(HERE / src, work / src)
        obj = module + ".olean"
        output = bridge["run"]([*bridge["LEAN"], "-o", obj, src], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, module))
        shutil.copyfile(work / obj, bad / obj)
    require(seen == REQUIRED, f"Changed header results {sorted(seen ^ REQUIRED)}")
    controls(work, bad, units, observations)
    print(f"Checked {len(seen)} header results, {len(ORIGINAL)} altered decisions and "
          f"{len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
