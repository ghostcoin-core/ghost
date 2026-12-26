"""Rebuild direct dependencies, check the step proofs and require failing controls."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]

PARENTS = {
    "headerparse": ("HeaderTypes ExtractedHeader HeaderInteger HeaderPrefix HeaderSpans HeaderScan "
                    "HeaderRules HeaderDecode HeaderReaders").split(),
    "best": "ActivePath BranchWalk CommonBranch Selection".split(),
    "clock": ["StepAddition"],
}
MODULES = (
    "StepTypes ExtractedStep StepExtension StepPublish StepAdd StepHistory StepSerial StepPlan "
    "StepGroup StepBatch StepRoutes StepInheritance StepReplay ObservedStep StepExamples"
).split()

REQUIRED = {"Ghost.HeaderStep." + name for name in (
    "add_exact admitted_prefix aligned_selection batch_consistent batch_exact batch_failure batch_prefix "
    "batch_replay before_exact case_counts check_before_clock checks_serial compatible compatible_tail "
    "complete_exact complete_iff connected_step disconnected drift_exact duplicate duplicate_checks "
    "extension_errors extension_exact extension_limb fallback first_failure fixture_key fixture_routes "
    "fixture_work flush_serial fresh_record fresh_route gather_inherits gathered gathered_prefix "
    "grouped_serial held_after indexed inserted_route join_steps keep_prior key_counts lookup_cons "
    "lookup_current lookup_id no_duplicate_ids no_group no_key number_exact one_worker parallel_serial "
    "parsed_amount parsed_name parsed_parent parser_replay planned planned_prefix prefix_exact "
    "prefix_sound preserves publication publish_consistent published_extension published_fork "
    "published_record published_side published_tip published_total raw_error raw_exact raw_record "
    "reachable ready_result ready_step regular_key retained run_steps same_id saved_follows_regular "
    "saved_key seal_outcome segment_congr segment_serial selected_child selection shared_gather "
    "shared_plan step_count step_held step_stores step_total tip_progress trusted"
).split()}

PRELUDE = "\nopen Ghost.HeaderStep\n"

ORIGINAL = {
    "Time": "badTime 1 1",
    "Limit": "outOfRange (2^63)",
    "Value": "wrong 1 2",
    "Tie": "loses 7 7",
    "Saved": "saved = false",
    "Window": "batchLimit = 8",
    "Workers": "¬shortInput 2 2",
    "Run": "¬shortRun 2",
}

FIXTURE = """
def ctx := inputs 50
def base := initial 0 2
def h := proposal ⟨2,1,1,1,1⟩
def i := proposal ⟨3,2,2,2,1⟩
def j := proposal ⟨4,3,3,3,1⟩
def bad := proposal ⟨200,2,2,2,1⟩
def future := proposal ⟨3,2,2,53,1⟩
def fork := proposal ⟨5,1,1,50,10⟩
def tie := proposal ⟨5,1,1,2,1⟩
def seq := serial ctx base
def groupedCase := batch ctx 2 base
"""

FALSE_CLAIMS = (
    ("Malformed", "addBytes (fun _ => []) ctx regular base [192] = .error .unknownParent",
     "consulting the parent before parsing"),
    ("Duplicate", "(seq [h,h]).state.held.length = 3", "re-inserting a held header"),
    ("Unknown", "(seq [i]).error = some .number", "checking numbering before parent lookup"),
    ("Order", "(seq [proposal ⟨2,1,2,0,0⟩]).error = some .difficulty", "checking difficulty before numbering"),
    ("Overflow", "¬badNumber (2^64-1) 0", "wrapping the next height"),
    ("Equal", "(seq [proposal ⟨2,1,1,0,1⟩]).error = none", "accepting an unchanged timestamp"),
    ("Bound", "¬outOfRange (2^63)", "including the timestamp limit"),
    ("Clock", "ahead ctx 52", "excluding the final allowed timestamp"),
    ("Saturate", "ahead (inputs (2^64-1)) 52", "wrapping the drift limit"),
    ("Weight", "(seq [h,i]).state.tip.total = 3", "dropping a work increment"),
    ("Unchecked", "(serial ctx (initial 0 (2^256-1)) [h]).error = none", "accepting an overflowing sum"),
    ("Earlier", "(seq [h,proposal ⟨200,2,2,53,1⟩]).error = some .tooFarAhead",
     "testing clock drift before the supplied check"),
    ("Skip", "(seq [h,bad]).error = none", "bypassing the regular check"),
    ("SavedGate", "gate ctx saved bad ≠ none", "requiring the external check during saved replay"),
    ("Tie", "(seq [h,tie]).state.tip.id = 5", "selecting a tied branch"),
    ("Shorter", "(seq [h,i,j,fork]).state.tip.id = 4", "retaining a longer, lighter branch"),
    ("Cut", "(seq [h,i,j,fork]).added.getLast? = some (.reorganised 1 3)",
     "swapping removed and added suffix counts"),
    ("Hidden", "lookup (seq [h,i,j,fork]).state.held 4 = none", "discarding a displaced route"),
    ("Count", "(seq [h,i,i,j]).added.length = 3", "omitting duplicate outcomes from the prefix"),
    ("Failed", "(groupedCase [h,bad,j]).state.held.length = 3", "publishing the failed member"),
    ("After", "(groupedCase [h,bad,j]).error = some .unknownParent", "letting a later error win"),
    ("ClockCut", "(plan ctx 2 base.held [h,future,j]).length = 3", "extending a future run"),
    ("Early", "(plan ctx 2 base.held [h,future,j]).length = 1", "excluding the first future member"),
    ("Repeated", "(plan ctx 2 base.held [h,i,proposal ⟨2,3,3,3,1⟩]).length = 3",
     "including a duplicate within a group"),
    ("Split", "(plan ctx 2 base.held [h,tie]).length = 2", "grouping siblings"),
    ("Solo", "(plan ctx 1 base.held [h,i]).length = 2", "grouping under a single worker"),
)


def controls(work, bad, lean, observations):
    baseline = "import ExtractedStep\n" + PRELUDE
    baseline += "".join(f"example : {p} := by decide\n" for p in ORIGINAL.values())
    (bad / "Baseline.lean").write_text(baseline)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    require(set(ORIGINAL) == {c[0] for c in projection["CHANGES"]}, "Missing source control")
    for label, _, _, before, after in projection["CHANGES"]:
        changed = (work / label / "ExtractedStep.lean").read_text()
        require(changed == projection["alter"](lean, before, after), f"Changed {label} projection")
        require((work / label / "ObservedStep.lean").read_text() != observations, f"No change for {label}")
        name = f"Altered{label}.lean"
        (bad / name).write_text(changed + PRELUDE + f"example : {ORIGINAL[label]} := by decide\n")
        bridge["must_reject"](bad, name, f"the altered Rust {label} decision")
    bridge["reject_examples"](bad, "import StepExamples\n" + PRELUDE + FIXTURE, FALSE_CLAIMS)


def main(work):
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Review the header transition")
    for name, text in parts.items():
        require((work / name).read_text() == text, f"Changed {name} projection")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs"),
                          ("../headerparse/extract.rs", "parser/src/bin/parent.rs")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    digest = projection["digest"]
    parent = (work / "ExtractedHeader.lean").read_text()
    require(digest(parent) == projection["PARSER"]["TRANSLATION"], "Changed parent projection")
    lean = (work / "ExtractedStep.lean").read_text()
    require(digest(lean) == projection["TRANSLATION"], "Changed decisions")
    observations = (work / "ObservedStep.lean").read_text()
    require(digest(observations) == projection["OBSERVED"], "Changed compiled results")
    bad = work / "negative"
    bad.mkdir()

    def build(root, name):
        src, obj = name + ".lean", name + ".olean"
        if name not in {"ExtractedHeader", "StepAddition", "ExtractedStep", "ObservedStep"}:
            shutil.copyfile(root / src, work / src)
        text = bridge["run"]([*bridge["LEAN"], "-o", obj, src], work, LEAN_PATH=str(work))
        shutil.copyfile(work / obj, bad / obj)
        return bridge["check_axioms"](text, name)

    parents = set()
    for package, modules in PARENTS.items():
        for module in modules:
            parents.update(build(HERE.parent / package, module))
    require({"Ghost.HeaderParse.parse_exact", "Ghost.HeaderParse.failure_exact", "Ghost.Best.winner",
             "Ghost.Best.reorganises", "Ghost.Clock.noWrap"} <= parents, "Missing direct parent results")
    seen = set()
    for module in MODULES:
        seen.update(build(HERE, module))
    require(seen == REQUIRED, f"Changed transition results {sorted(seen ^ REQUIRED)}")
    controls(work, bad, lean, observations)
    print(f"Checked {len(seen)} header step results, {len(ORIGINAL)} altered decisions and "
          f"{len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
