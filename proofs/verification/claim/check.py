"""Kernel checks for claim and payout choices."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "ClaimPolicy ClaimRetained ClaimBackup ClaimExamples "
).split()
REQUIRED = {"Ghost.Claim." + name for name in (
    "partPlan fullPlan claimPlan approved conserved builderBalance destinations holderEvidence "
    "payoutNumber zeroOnlyAfterFull lastNumber intentUnique packetBudget predictedChange "
    "protectedClaim authenticatedNext afterClaim paidNoReuse exactlyOnce observed passes bounded "
    "answered unasked limitOfCheck browserNative feeBoundary validTransfer badBackup noWrap oneUnit "
    "feeCeiling sample "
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
    (bad / "Empty.lean").write_text(
        "import ClaimExamples\nopen Ghost.Claim\n"
        "example : plan first quote (.claim 2 none) = some ⟨0,0,⟨2,0,96⟩⟩ := by decide\n")
    bridge["must_reject"](bad, "Empty.lean", "a native claim without a backup")
    (bad / "Same.lean").write_text(
        "import ClaimExamples\nopen Ghost.Claim\n"
        "example : plan first quote (.claim 1 (some 1)) = some ⟨0,0,⟨1,0,96⟩⟩ := by decide\n")
    bridge["must_reject"](bad, "Same.lean", "a claim to the old key")
    (bad / "Different.lean").write_text(
        "import ClaimExamples\nopen Ghost.Claim\n"
        "example : plan first quote (.claim 2 (some 3)) = some ⟨0,0,⟨2,0,96⟩⟩ := by decide\n")
    bridge["must_reject"](bad, "Different.lean", "a backup of another key")
    (bad / "Wrapped.lean").write_text(
        "import ClaimExamples\nopen Ghost.Claim\n"
        "example : plan last quote (.full 7) = some ⟨7,96,⟨1,0,0⟩⟩ := by decide\n")
    bridge["must_reject"](bad, "Wrapped.lean", "a wrapped payment number")
    (bad / "Fee.lean").write_text(
        "import ClaimExamples\nopen Ghost.Claim\n"
        "example : plan first ⟨4,3⟩ (.full 7) = some ⟨7,96,⟨1,1,0⟩⟩ := by decide\n")
    bridge["must_reject"](bad, "Fee.lean", "exceeding the approved fee")
    (bad / "Lost.lean").write_text(
        "import ClaimExamples\nopen Ghost.Claim\n"
        "example : plan first quote (.claim 2 (some 2)) = some ⟨0,0,⟨2,0,95⟩⟩ := by decide\n")
    bridge["must_reject"](bad, "Lost.lean", "losing one unit on a claim")
    (bad / "Out.lean").write_text(
        "import ClaimExamples\nopen Ghost.Claim\n"
        "example : plan first quote (.claim 2 (some 2)) = some ⟨1,1,⟨2,0,95⟩⟩ := by decide\n")
    bridge["must_reject"](bad, "Out.lean", "paying out on a high-level claim")
    (bad / "Prompt.lean").write_text(
        "import ClaimExamples\nopen Ghost.Claim\n"
        "example : wrong ⟨1,17,24⟩ id (fun i => if i = 17 then 0 else i) = [] := by decide\n")
    bridge["must_reject"](bad, "Prompt.lean", "accepting a wrong prompted word")
    (bad / "All.lean").write_text(
        "import ClaimExamples\nopen Ghost.Claim\n"
        "example : wrong ⟨1,17,24⟩ id (fun i => if i = 12 then 0 else i) = [12] := by decide\n")
    bridge["must_reject"](bad, "All.lean", "assuming all words were checked")
    print(f"Checked {len(seen)} claim and payout results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
