"""Kernel checks for ordered reveal aggregation."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "LayerEquations ActiveWires LayerModel ActiveExecution ChildLinks OrderedBatches BindOrder "
    "NonemptyLayer LayerExamples "
).split()
REQUIRED = {"Ghost.Layers." + name for name in (
    "inactive active bit follows zeroTail initial size noHole takeNext takePrev appendValid "
    "emittedLength stutter cut selected activeExecution closed firstRow leafOK ordinarySum emitted "
    "indexAndStart nestOK ordered onesOnly uniqueLength readBack dimensions batch root shrink "
    "agreesWithNode shorten rightInduction sameOrder verifiedOrder eachChecked unequalCount zeroRows "
    "packRows ignoreCopies firstBatch otherBatch assembled wrapped nonempty recorded validDigit "
    "trialBinds orderedExample "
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
    (bad / "Off.lean").write_text(
        "import LayerExamples\nopen Ghost.Layers\n"
        "example : select decimal 0 81 3 = 81 := by decide\n")
    bridge["must_reject"](bad, "Off.lean", "a padded slot changing the running digest")
    (bad / "On.lean").write_text(
        "import LayerExamples\nopen Ghost.Layers\n"
        "example : select decimal 1 81 3 = 3 := by decide\n")
    bridge["must_reject"](bad, "On.lean", "an active slot being ignored")
    (bad / "Reordered.lean").write_text(
        "import LayerExamples\nopen Ghost.Layers\n"
        "example : [1,3,4].foldl trial.absorb joined.port.first ⟨0,by decide⟩ = 314 := by decide\n")
    bridge["must_reject"](bad, "Reordered.lean", "swapping two distinct inputs")
    (bad / "Hole.lean").write_text(
        "import LayerExamples\nopen Ghost.Layers\n"
        "example : pack decimal 3 2 = [1,0,1] := by decide\n")
    bridge["must_reject"](bad, "Hole.lean", "resuming after inactive padding")
    (bad / "Over.lean").write_text(
        "import LayerExamples\nopen Ghost.Layers\n"
        "example : capacity = 233 := by decide\n")
    bridge["must_reject"](bad, "Over.lean", "one reveal over capacity")
    (bad / "Lost.lean").write_text(
        "import LayerExamples\nopen Ghost.Layers\n"
        "example : joined.port.count = 2 := by decide\n")
    bridge["must_reject"](bad, "Lost.lean", "counting batches instead of their children")
    (bad / "ZeroTag.lean").write_text(
        "import LayerExamples\nopen Ghost.Layers\n"
        "example : b.index = 0 := by decide\n")
    bridge["must_reject"](bad, "ZeroTag.lean", "reusing the first batch index")
    (bad / "Skip.lean").write_text(
        "import LayerExamples\nopen Ghost.Layers\n"
        "example : shape 8 7 = (8,7,127,53) := by decide\n")
    bridge["must_reject"](bad, "Skip.lean", "reversing the active mask")
    print(f"Checked {len(seen)} ordered layer results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
