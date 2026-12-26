"""Kernel-check the archived reader and reject altered rules and observations."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = ["Frozen" + name for name in
           "Layout Request Prefix Span Read Complete Trace Trials Bridge Rows Proof".split()]
RESULTS = """
clipped_min same_when_representable last_at_maximum rejected_first gate_exact positive_in_bounds
index_bounds same_entries same_normalized exact_entries first_after_trim file_offset
no_room same_cut both_limits first_kept no_limit fit_prefix fit_budget
index_length row_endpoint indexed_valid valid_front same_span span_link emit_bytes gather_bytes
span_bytes exact_storage empty_last gather_readable spans_readable
full_view append_isolated next_view separate_at separate_exact all_checked first_failure
first_read_error complete_read
plan_front retained_valid map_cut archive_order physical_error_first decode_error_first
all_fitting archive_success index_error complete_request header_limit incomplete_headers returned_headers
emit_earlier disk_step same_pending identical_spans same_read_trace caps_exact
accepted window_length machine_index loaded_window physical_exact indexed_request one_run one_archived_item
""".split()
REQUIRED = {"Ghost.FrozenRange." + x for x in RESULTS + [f"observed{i:02d}" for i in range(1, 29)]}


def controls(work):
    bridge["reject_examples"](work, """import FrozenRows
import FrozenTrace
open Ghost.FrozenRange
""", [
        ("BadEnd", "previous 10 9 max64 = 1", "assuming the old endpoint always fits"),
        ("Zero", "gate true false false false 4 0 0 0 = .ready 0", "accepting zero requested items"),
        ("Closed", "gate true true false false 0 0 0 0 = .bounds", "reordering the closed-table check"),
        ("Short", "clipped 10 9 max64 = 2", "growing past the last item"),
        ("Trim", "(observe removedFile ⟨3,2,0,.normal⟩).output = .ok []", "accepting a deleted file"),
        ("Hidden", "(observe hiddenEntry ⟨4,1,0,.normal⟩).output = .ok [[8,9,10,11,12]]",
         "returning a hidden row"),
        ("Initial", "normalize 0 [⟨0,4⟩,⟨1,3⟩] = [⟨0,4⟩,⟨1,3⟩]", "retaining the metadata as a row"),
        ("Cross", "origin ⟨0,7⟩ ⟨1,5⟩ = 7", "carrying the prior file offset"),
        ("Oversize", "diskPlan id 4 0 0 [7,0] = []", "dropping the oversized first row"),
        ("Extra", "diskPlan id 4 0 0 [7,0] = [7,0]", "reading past an oversized row"),
        ("Exact", "diskPlan id 4 0 0 [3,1,4] = [3]", "rejecting an exact fit"),
        ("Unlimited", "diskPlan id 0 0 0 [3,1,4] = [3]", "treating zero as a byte cap"),
        ("Decoded", "(observe packedArchive ⟨0,2,40,.normal⟩).output = "
         "(observe packedArchive ⟨0,2,50,.normal⟩).output", "omitting the decoded-size check"),
        ("Final", "(observe rawArchive ⟨0,1,0,.missing 0⟩).output = .ok [[]]",
         "skipping the final zero-byte read"),
        ("Early", "(observe rawArchive ⟨0,2,1,.missing 0⟩).output = .failed (.missing 0)",
         "flushing an empty range after clipping"),
        ("Partial", "(observe rawArchive ⟨0,8,0,.missing 1⟩).output = .ok [[],[1,2,3]]",
         "returning a prefix after a file error"),
        ("Length", "(observe rawArchive ⟨1,8,0,.short 1⟩).output = .failed (.read 1 0 5 1)",
         "reporting only the first row of the failed span"),
        ("Append", "appendBacking [3,4,5] 0 1 [6] = [3,6,5]", "allowing an append into the next row"),
        ("Range", "headerSuffix [[1]] 2 (.ok [[2]]) = [[1],[2]]", "publishing incomplete frozen headers"),
        ("Order", "headerSuffix [[1]] 2 (.ok [[2],[3]]) = [[1],[2],[3]]",
         "leaving headers in ascending order"),
    ])
    source = (work / "FrozenLayout.lean").read_text()
    for name, old, new, statement in [
        ("Width", "indexBytes : Nat := 6", "indexBytes : Nat := 8", "indexBytes = 6"),
        ("Cap", "2097152", "1048576", "headerBudget = 2097152"),
        ("Bounds", "hidden > start", "hidden ≥ start", "outOfBounds 10 4 4 3 = false"),
        ("Clamp", "count > (items - start)", "count < (items - start)", "clip 2 10 9 = true"),
        ("Offset", "relative = 0", "relative ≠ 0", "baseEntry 0 = true"),
        ("Extra", "used > budget", "used ≥ budget", "diskFull 8 8 = false"),
        ("Join", "next = file", "next ≠ file", "extendSpan 1 2 3 3 = true"),
        ("Last", "index < (entries - 1)", "index ≤ (entries - 1)", "skipSpan 0 2 3 = false"),
        ("Append", "(offset, stop, stop)", "(offset, stop, stop + 1)", "rawView 3 0 = (3,3,3)"),
        ("Headers", "received ≠ count", "received = count", "headerMismatch 1 2 = true"),
    ]:
        require(source.count(old) == 1, f"Review the generated predicate {old}")
        test = f"ChangedFrozen{name}.lean"
        (work / test).write_text(source.replace(old, new) +
                                  f"\nopen Ghost.FrozenRange\nexample : {statement} := by decide\n")
        bridge["must_reject"](work, test, f"changing {old} to {new}")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected archived read modules")
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        if name not in {"FrozenLayout", "FrozenRows"}:
            shutil.copyfile(HERE / path.name, path)
        require(path.is_file() and path.read_bytes() == (HERE / path.name).read_bytes(),
                f"Rerun project.py and review {name}")
        output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                               work, LEAN_PATH=str(work))
        proven = bridge["check_axioms"](output, name)
        require(not seen.intersection(proven), f"Duplicate theorem in {name}")
        seen.update(proven)
    require(seen == REQUIRED, f"Unexpected archived read results {sorted(seen ^ REQUIRED)}")
    controls(work)
    print(f"Checked {len(RESULTS)} archive laws and 28 compiled observations.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
