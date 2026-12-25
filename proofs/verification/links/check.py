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
    bridge["reject_examples"](bad, "import LinkCases\nopen Ghost.Links\n", (
        ("Broken", "step beginRows [(0,17,2,0),(17,0,0,9)] 0 17 9 = true", "a dangling successor index"),
        ("EarlyEnd", "step beginRows [(0,0,0,0),(17,0,0,9)] 0 17 9 = true", "an unreachable new marker"),
        ("Repeated", "validAt oneRow 1 17 = true", "the same marker twice"),
        ("Cycle", "step beginRows [(0,17,1,0),(17,17,1,9)] 0 17 9 = true", "a second cycle"),
        ("Changed", "step oneRow [(0,17,1,0),(17,19,2,8),(19,0,0,0)] 1 19 0 = true",
         "changing an earlier output position"),
        ("WrongGap", "validAt oneRow 0 18 = true", "skipping the true predecessor"),
        ("ZeroKey", "validAt oneRow 0 0 = true", "charging the sentinel"),
    ))
    print(f"Checked {len(seen)} marker linkage results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
