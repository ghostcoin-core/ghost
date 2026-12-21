"""Kernel checks for ordered marker linkage."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "IndexKeys LinkInsert StrictWalk Reachable FullTraversal LinkRows MarkerProjection MarkerTrace "
    "LinkCases "
).split()
REQUIRED = {"Ghost.Links." + name for name in (
    "oneKey zeroOnly bounded emptyChain updated survives noSkip unused linkInsert allLinked parity "
    "onePosition oneExtra lastLink doesNotMove endpoints rises join noLoop distinct deterministic "
    "toward reaches fromSentinel visible closes oneLength commonRank strictRank orderAgrees greatest "
    "onlyLast complete validPlan sameAt reflects realizeBase realizeStep realizeSuffix realizeAll "
    "coins documents coinHistory dataHistory recordedComplete sample "
).split()}


def main(work):
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the node")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    (bad / "Broken.lean").write_text(
        "import LinkCases\nopen Ghost.Links\n"
        "example : step beginRows [(0,17,2,0),(17,0,0,9)] 0 17 9 = true := by decide\n")
    bridge["must_reject"](bad, "Broken.lean", "a dangling successor index")
    (bad / "EarlyEnd.lean").write_text(
        "import LinkCases\nopen Ghost.Links\n"
        "example : step beginRows [(0,0,0,0),(17,0,0,9)] 0 17 9 = true := by decide\n")
    bridge["must_reject"](bad, "EarlyEnd.lean", "an unreachable new marker")
    (bad / "Repeated.lean").write_text(
        "import LinkCases\nopen Ghost.Links\n"
        "example : validAt oneRow 1 17 = true := by decide\n")
    bridge["must_reject"](bad, "Repeated.lean", "the same marker twice")
    (bad / "Cycle.lean").write_text(
        "import LinkCases\nopen Ghost.Links\n"
        "example : step beginRows [(0,17,1,0),(17,17,1,9)] 0 17 9 = true := by decide\n")
    bridge["must_reject"](bad, "Cycle.lean", "a second cycle")
    (bad / "Changed.lean").write_text(
        "import LinkCases\nopen Ghost.Links\n"
        "example : step oneRow [(0,17,1,0),(17,19,2,8),(19,0,0,0)] 1 19 0 = true := by decide\n")
    bridge["must_reject"](bad, "Changed.lean", "changing an earlier output position")
    (bad / "WrongGap.lean").write_text(
        "import LinkCases\nopen Ghost.Links\n"
        "example : validAt oneRow 0 18 = true := by decide\n")
    bridge["must_reject"](bad, "WrongGap.lean", "skipping the true predecessor")
    (bad / "ZeroKey.lean").write_text(
        "import LinkCases\nopen Ghost.Links\n"
        "example : validAt oneRow 0 0 = true := by decide\n")
    bridge["must_reject"](bad, "ZeroKey.lean", "charging the sentinel")
    print(f"Checked {len(seen)} marker linkage results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
