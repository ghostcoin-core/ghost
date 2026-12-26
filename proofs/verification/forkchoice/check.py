"""Check work comparison, selection over a list and publication from stored totals."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require, run, lean = (bridge[key] for key in ("require", "run", "LEAN"))
MODULES = ("ChoiceSpec ChoiceLayout ChoiceRule ChoiceChain ChoiceStore ChoiceTrace "
           "ChoiceFixtures ChoiceRows ChoiceCases").split()
REQUIRED = {"Ghost.Choice." + name for name in (
    "missing winIff keepIff heavier lighter equalShorter equalTaller bothTie compareCalls "
    "sampledIff noLessWork selectedWork selectedHeight transitive both retained best sameScore "
    "writeIff readyIff resultIff writtenWork canonicalWork sideWork importHead importSide "
    "extendsHead lighterSide missingWork writeStops switchStops distinctCode compiledRows rowIff "
    "statusIff sameComparison advanceOne importedSelection importedBest noComparisons"
).split()}


def dependencies(work):
    # The importer has already checked and collected the objects of the
    # processor, validator, iterator and publication in this invocation.
    importer = runpy.run_path(str(HERE.parent / "importer/check.py"))
    for names in importer["DEPENDENCIES"].values():
        for name in names.split():
            obj = f"{name}.olean"
            shutil.copyfile(work.parent / "importer" / obj, work / obj)
    for directory, names in (
        ("importer", "ImportSpec ImportLayout ImportGate ImportPublish"),
        ("storage", "StorageTypes StorageLayout Batch Retention BlockStorage Readback"),
    ):
        built = work.parent / directory
        for name in names.split():
            src = f"{name}.lean"
            require((built / src).read_bytes() == (HERE.parent / directory / src).read_bytes(),
                    f"Review the imported {name} source")
            shutil.copyfile(built / f"{name}.olean", work / f"{name}.olean")


def controls(work):
    for tag, current, candidate, height, new, keep, draw, wrong in (
        ("Neither", "none", "none", 3, 3, "none", "true", "some true"),
        ("Current", "none", "some 1", 1, 2, "none", "true", "some true"),
        ("External", "some 0", "none", 1, 1, "none", "false", "some false"),
        ("Heavier", "some 1", "some 2", 4, 5, "some (true,false)", "false", "some false"),
        ("Lighter", "some 2", "some 1", 4, 3, "some (false,true)", "true", "some true"),
        ("Shorter", "some 7", "some 7", 2, 1, "some (true,true)", "false", "some false"),
        ("Taller", "some 7", "some 7", 0, 1, "some (false,true)", "true", "some true"),
        ("Both", "some 1", "some 1", 1, 1, "some (true,true)", "true", "some true"),
        ("Preferred", "some 0", "some 0", 2, 2, "some (false,true)", "false", "some false"),
        ("Draw", "some 4", "some 4", 7, 7, "none", "true", "some false"),
        ("Half", "some 4", "some 4", 7, 7, "none", "false", "some true"),
    ):
        test = f"Refuse{tag}.lean"
        args = f"⟨{current}, {candidate}, {height}, {new}, {keep}, {draw}⟩"
        (work / test).write_text(
            "import ChoiceCases\nopen Ghost.Choice\n"
            f"example : (nodeChoice {args}).pick = {wrong} := by decide\n")
        bridge["must_reject"](work, test, tag + " work decision")

    for tag, claim in (
        ("Unneeded", "(nodeChoice ⟨some 1,some 1,2,2,some (true,false),true⟩).sampled = true"),
        ("NoCallback", "(nodeChoice ⟨some 2,some 1,2,2,some (false,true),false⟩).checked = true"),
        ("Tie", "(nodeChoice ⟨some 2,some 2,0,0,none,false⟩).sampled = false"),
        ("Best", "(select ⟨1,1,0⟩ [⟨⟨2,2,1⟩,none,false⟩,⟨⟨1,0,2⟩,none,true⟩]).work = 1"),
        ("StableHash", "winner ⟨2,1,1⟩ ⟨⟨2,1,2⟩,none,true⟩ = ⟨2,1,1⟩"),
    ):
        test = f"Refuse{tag}.lean"
        (work / test).write_text(
            "import ChoiceChain\nopen Ghost.Choice\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](work, test, tag + " tie or sequence result")

    for tag, args in (
        ("Work", "some 1, some 2, 3, 4, none, false"),
        ("Short", "some 4, some 4, 5, 4, none, false"),
        ("Height", "some 4, some 4, 2, 2, none, true"),
    ):
        test = f"Observe{tag}.lean"
        changed = (work / f"Changed{tag}.lean").read_text()
        (work / test).write_text(changed + "\nopen Ghost.Choice\n"
                               f"example : (nodeChoice ⟨{args}⟩).pick = some true := by decide\n")
        bridge["must_reject"](work, test, f"changed {tag} projection")


def main(work):
    dependencies(work)
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Review fork choice modules")
    seen = set()
    for module in MODULES:
        path = work / f"{module}.lean"
        if module not in ("ChoiceLayout", "ChoiceRows"):
            shutil.copyfile(HERE / path.name, path)
        require(path.read_bytes() == (HERE / path.name).read_bytes(),
                f"Review the projected {module} module")
        out = run([*lean, "-o", f"{module}.olean", path.name], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](out, module))
    require(seen == REQUIRED, f"Changed fork choice results {sorted(seen ^ REQUIRED)}")
    controls(work)
    print(f"Checked {len(seen)} fork choice results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
