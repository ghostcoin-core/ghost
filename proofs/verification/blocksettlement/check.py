"""Check the ordinary transfer path and its observed canonical replacement."""

from pathlib import Path
import runpy
import shutil
import sys


HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = {
    "Settlement" + name for name in (
        "Rows Admission Receipts Store Path Supply Head Example Witness Events History Reopen Capacity"
    ).split()
}
REQUIRED = {"Ghost.BlockSettlement." + name for name in (
    "acceptedIff accountCost accountEquation acknowledged admitsHead admitted allReads "
    "appendEvent atIndex atLimit chargedGas chargedPlain checksWork commitments consumes "
    "continuePath countRecords counterZero direct emptyPool entryOrder equalHeight "
    "exactBalances exactRun expectedOutput extension feeProduct finalGas fits forkResult "
    "forwarded gasAppend gatesIff grows headerReads initialSegment itemCount lastReservation "
    "matchesPublication maxCount mismatch noPrivatePosting observes oneLoss plainIsSimple "
    "programTrace readAll readSupply receiptCharge recordAppend recordBound recordedFees "
    "replaced replacementSupply retainedBalances rowBlock sameCandidate selected "
    "selectedCharge selectedPath selectedSupply side sidePath single stateAppend storedFields "
    "supply totalCharge totalLoss unitCharge"
).split()} | {"Ghost.BlockSettlement.Sample." + name for name in (
    "chainIndexes distinct exactAmounts finalBalance finalMachine firstBalance keepsOld "
    "nextBalance observed1 observed2 observed3 observed4 observed5 observed6 observed7 "
    "observed8 parentReads path0 path1 path2 path3 path4 path5 path6 path7 path8 "
    "restoredIndex sameIssuance selectedHead"
).split()}

# Read only the transitive imports of this proof. Some unrelated suites
# also have modules named Observed or Examples. Never take the first hit.
PARENTS = (
    ". headpublication reorganization publication storage iteration txgate processor validation "
    "importer forkchoice rollback accountjournal gasfees policy emission chain totalwords "
    "valueflow intrinsic blocksettlement"
).split()


def closure():
    sources = {}
    for directory in PARENTS:
        for path in (HERE.parent / directory).glob("*.lean"):
            sources.setdefault(path.stem, []).append(path)
    ordered = {}
    visiting = set()

    def add(module):
        if module in ordered or module in {"Std", "Init", "Lean"}:
            return
        require(module not in visiting, f"Import cycle at {module}")
        visiting.add(module)
        paths = sources.get(module, [])
        require(len(paths) == 1, f"Review the source for imported module {module}")
        path = paths[0]
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                for dependency in line.split("--", 1)[0].split()[1:]:
                    add(dependency)
        ordered[module] = path
        visiting.remove(module)

    add("SettlementCapacity")
    require({p.stem for p in HERE.glob("*.lean")} == MODULES, "Review settlement modules")
    require({m for m, p in ordered.items() if p.parent == HERE} == MODULES,
            "A settlement module was not loaded")
    return ordered


FALSE = [
    ("Above", "359 * 83744 ≤ 30000000", "fitting 359 full charges in thirty million gas"),
    ("Tail", "GasFees.gate ⟨120000,1,0,1,0⟩ 120000 103392 = .ok",
     "using remaining gas to cover only the final charge"),
    ("Cost", "plainCost = some 21000", "skipping the account verification charge"),
    ("Missing", "advances {row2 with used := 83744} = true", "dropping the self transfer"),
    ("Order", "advances {row2 with cumulative := row2.cumulative.reverse} = true",
     "reversing the cumulative gas sequence"),
    ("Extra", "advances {row1 with cumulative := [0]} = true", "a receipt for an empty block"),
    ("Free", "cost (plain key0 key0 1 125000 2 5 100) = 0", "a free self transfer"),
    ("Unfunded", "gates keys key0 row2.base state0 row2.limit row2.transfers = true",
     "using unrewarded accounts"),
    ("Short", "gates keys key1 row2.base state1 167487 row2.transfers = true",
     "prepaying the second transaction from an exhausted pool"),
    ("WrongFee", "gates keys key1 (row2.base + 1) state1 row2.limit row2.transfers = true",
     "switching the base fee during execution"),
    ("Parent", "passes keys state1 1 0 row2.parentWork row2 = true", "wrong parent anchor"),
    ("Score", "compared {row5 with storedWork := row4.storedWork} = true",
     "borrowing total difficulty from the old head"),
    ("Switch", "compared {row7 with head := row7.label} = true",
     "making the lighter equal-height branch canonical"),
    ("Stale", "compared {row8 with head := row4.label} = true", "ignoring the winning fork"),
    ("Mix", "row5.selectedAccounts = row5.accounts", "reading side balances as canonical"),
    ("Double", "burned replacement = burned old + burned alternative + burn (frame row8)",
     "adding the old fork's retired fees"),
    ("Index", "heads.getLast? = some [8,4,3,2,1]", "retaining the old parent indexes"),
    ("Unknown", "Reorganization.walk former newer.tail = .ok expected",
     "omitting the replacement tip"),
    ("Orphan", "Reorganization.walk former [atBlock row8] = .ok expected",
     "publishing without the common ancestor"),
    ("Balance", "row8.selectedAccounts.sum = Emission.issued .fast 5",
     "ignoring the burned fees"),
]


def check(work):
    require(work != HERE and not list(work.glob("*.olean")), "Use a fresh settlement directory")
    seen = set()
    modules = closure()
    for module, source in modules.items():
        path = work / source.name
        if module == "SettlementEvents":
            require(path.read_bytes() == source.read_bytes(), "Review the native import trace")
        else:
            shutil.copyfile(source, path)
        out = bridge["run"]([*bridge["LEAN"], "-o", module + ".olean", path.name],
                            work, LEAN_PATH=str(work))
        names = bridge["check_axioms"](out, module)
        if module in MODULES:
            seen.update(names)
    require(seen == REQUIRED, f"Review settlement results {sorted(seen ^ REQUIRED)}")
    # A subsequent package can reuse these exact sources and objects.
    # Keep negative examples separate from modules such as Index and Order.
    cases = [("RejectSettlement" + name, claim, reason) for name, claim, reason in FALSE]
    require(not any((work / (name + ".lean")).exists() for name, _, _ in cases),
            "Negative control would overwrite a checked module")
    bridge["reject_examples"](work,
        "import SettlementCapacity\nopen Ghost Ghost.BlockSettlement Ghost.BlockSettlement.Sample\n",
        cases)
    print(f"Checked {len(seen)} settlement results across {len(modules)} modules and "
          f"rejected {len(FALSE)} false claims.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
