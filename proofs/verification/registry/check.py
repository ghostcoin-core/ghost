"""Kernel checks for recorded keys and public-root coverage."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "LiveBinding RootCursor RootCoverage PublicBlock RegistryRows RegistryExamples "
).split()
REQUIRED = {"Ghost.Registry." + name for name in (
    "nodeEq exactScheme exactKey noZero boundMessage noSubstitution noRescue beforeSunset remaining "
    "cursor noTrailing fromStart exactPosition carrier snapshotEq coverage forEach changedKey "
    "atMostOne listExactly oneRoot paymentCovered noRepeated noOmission noEmpty rows mixedBlock "
    "stopped expired ordinary exampleRead noPermit wrongOrder wrongField changed "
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
    (bad / "Prior.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : process given 17 true (.payment first :: pairBlock) = true := by decide\n")
    bridge["must_reject"](bad, "Prior.lean", "a payment before its root")
    (bad / "Forgot.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : process given 17 true [.root pairRoot,.payment first] = true := by decide\n")
    bridge["must_reject"](bad, "Forgot.lean", "an unused second entry")
    (bad / "Duplicate.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : process given 17 true (.root pairRoot :: pairBlock) = true := by decide\n")
    bridge["must_reject"](bad, "Duplicate.lean", "two roots")
    (bad / "After.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : process given 17 false pairBlock = true := by decide\n")
    bridge["must_reject"](bad, "After.lean", "the sunset scheme after retirement")
    (bad / "Missing.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : check true {first with recorded := 0} = true := by decide\n")
    bridge["must_reject"](bad, "Missing.lean", "a missing key")
    (bad / "Claim.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : check true {first with declared := 3} = true := by decide\n")
    bridge["must_reject"](bad, "Claim.lean", "switching the declared scheme")
    (bad / "Swap.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : scan true pairRoot.items 0 [second,first] = true := by decide\n")
    bridge["must_reject"](bad, "Swap.lean", "reordering payments")
    (bad / "Extra.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : scan true pairRoot.items 0 [first,second,first] = true := by decide\n")
    bridge["must_reject"](bad, "Extra.lean", "an additional payment")
    (bad / "Unknown.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : process given 19 true pairBlock = true := by decide\n")
    bridge["must_reject"](bad, "Unknown.lean", "a different network")
    (bad / "Hash.lean").write_text(
        "import RegistryExamples\nopen Ghost.Registry\n"
        "example : check true {first with hash := 34} = true := by decide\n")
    bridge["must_reject"](bad, "Hash.lean", "a different transaction hash")
    print(f"Checked {len(seen)} public payment coverage results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
