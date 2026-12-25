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
    bridge["reject_examples"](bad, "import LayerExamples\nopen Ghost.Layers\n", (
        ("Off", "select decimal 0 81 3 = 81", "a padded slot changing the running digest"),
        ("On", "select decimal 1 81 3 = 3", "an active slot being ignored"),
        ("Reordered", "[1,3,4].foldl trial.absorb joined.port.first ⟨0,by decide⟩ = 314",
         "swapping two distinct inputs"),
        ("Hole", "pack decimal 3 2 = [1,0,1]", "resuming after inactive padding"),
        ("Over", "capacity = 233", "one reveal over capacity"),
        ("Lost", "joined.port.count = 2", "counting batches instead of their children"),
        ("ZeroTag", "b.index = 0", "reusing the first batch index"),
        ("Skip", "shape 8 7 = (8,7,127,53)", "reversing the active mask"),
    ))
    print(f"Checked {len(seen)} ordered layer results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
