"""Check reachability, equality, work and traces for the lookup cache."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]

MODULES = (
    "CacheRows ExtractedCache CacheInvariant CacheStop CacheRead CacheHistory CacheWork "
    "CacheReplay ObservedCache CacheExamples"
).split()

REQUIRED = {"Ghost.CacheCut." + name for name in (
    "rowEq sweepAt parentStep indexMono indexGrow indexZero newValid sweepWidth sweepOutside coldBulk "
    "sweepValid effect stopIff stopUnchanged stopParent skippedStop cutExact fullValid cutValid bulkValid "
    "childPresent retainsRefl retainsTrans emptyEarlier publishRetains publishValid cloneValid idleClone "
    "invariant actualDepth parentRequiresChild exactUpdate sameRead afterAppend afterRewind "
    "atMostFull staysBlank nextLevel coldActive coldDelta coldState totalVisits incomingShift budgetStep "
    "coldBound twoColdIndexes sourceReachable sourceShared topDownCopy bottomUpNotOrdered bottomUpDifference "
    "replayExact"
).split()}

ALTERED = (
    ("Width", "sameWidth &&", "!sameWidth &&", "(⟨1,fun _ => none⟩ : Row Nat) 0 1"),
    ("Low", "previous.isNone", "previous.isSome", "(⟨2,fun i => if i = 0 then some 7 else none⟩ : Row Nat) 0 1"),
    ("Edge", "edge.isNone", "edge.isSome", "(⟨2,fun i => if i = 1 then some 7 else none⟩ : Row Nat) 0 1"),
)

FALSE_CLAIMS = (
    ("Cold", "visits (cold Nat) 0 1 depth = 40", "a cold sweep continuing through all rows"),
    ("Width", "visits (cold Nat) 0 8 depth = 1", "stopping on the first changed width"),
    ("AtBoundary", "index 8 2 = index 7 2", "an unchanged row at a power of two"),
    ("Alias", "(changeRow (firstRow 0) 0 0).2 = true", "treating the second take alone as sufficient"),
    ("Sparse", "(cut depth secondRow 0 1 1).slot 0 = some 23", "retaining a parent after child invalidation"),
    ("Clone", "(copied source topDown 1).slot 0 = some 23", "copying a parent populated after its row was read"),
    ("Reverse", "(copied source bottomUp 0).slot 0 = some 17", "an early child snapshot inheriting a later fill"),
    ("AlwaysValid", "(cut depth (copied source bottomUp) 0 1 1).slot 0 = none", "ignoring the copy-order premise"),
    ("TooLittle", "budget 8192 depth ≤ 8192", "one visit per entry for every cold insertion"),
    ("WrongDepth", "depth = 32", "using the separate commitment tree depth"),
)


def main(work):
    src = projection["source"]()
    require((work / "cache.rs").read_text() == src, "Changed cache extraction")
    require((work / "instrumented.rs").read_text() == projection["instrument"](src), "Changed instrumentation")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    digest = projection["digest"]
    program = (work / "ExtractedCache.lean").read_text()
    require(digest(program) == projection["PROGRAM"], "Changed translation")
    require(digest((work / "ObservedCache.lean").read_text()) == projection["CASES"], "Changed probes")
    bad = work / "negative"
    bad.mkdir()
    seen = set()
    for module in MODULES:
        src = module + ".lean"
        if module not in ("ExtractedCache", "ObservedCache"):
            shutil.copyfile(HERE / src, work / src)
        obj = module + ".olean"
        output = bridge["run"]([*bridge["LEAN"], "-o", obj, src], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, module))
        shutil.copyfile(work / obj, bad / obj)
    require(seen == REQUIRED, f"Changed cache results {sorted(seen ^ REQUIRED)}")
    for label, old, new, args in ALTERED:
        name = f"Bad{label}.lean"
        variant = (work / name).read_text()
        require(variant != program and variant == program.replace(old, new), f"Wrong {label} control")
        (bad / name).write_text(variant + "\nopen Ghost.CacheCut\n"
                                f"example : (changeRow {args}).2 = false := by decide\n")
        bridge["must_reject"](bad, name, f"the modified Rust {label} comparison")
    bridge["reject_examples"](bad, "import CacheExamples\nopen Ghost.CacheCut\n", FALSE_CLAIMS)
    print(f"Checked {len(seen)} cache results and rejected {len(FALSE_CLAIMS)+len(ALTERED)} false claims.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
