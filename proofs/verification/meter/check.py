"""Kernel checks for the frozen Guard gas budget."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "NativeCosts Resources Forward CostTrace ActualCalls MaxRate Reserve AccessRates Capacity Refunds Selection"
).split()
REQUIRED = {"Ghost.Meter." + name for name in (
    "exactCap exactCall ceiling maximum oneMore tight least monotone afterRefund noWrap retained "
    "lowerBound sufficient exactRun unique refund minimum joinExpense joinNeed actualCancel "
    "actualRelease splitCosts totals fitsClose unspent cancelRate payRate anyRecommit anyRelease "
    "actual startingGas components candidate lastRate priceRange returnBound trialTrace trialBudget blockBound debitWindow minimumDebit repeatedWrites originalAllowance "
    "debitBound storageComparison actionCapacity blockCapacity reserveAfterRefund reservedBlock signedRoom acceptedPrefix canRegroup uniformReservation"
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
    rows = work / "RefundRows.lean"
    guards = [line for line in rows.read_text().splitlines() if line.startswith("#guard reserved ")]
    require(len(guards) == len(set(guards)) == 64, "Missing or duplicate refund observations")
    run([*bridge["LEAN"], rows.name], work, LEAN_PATH=str(work))
    payments = work / "PaymentRows.lean"
    observed = payments.read_text().splitlines()
    require(sum(line.startswith("  ⟨") for line in observed) == 14 + 83,
            "Missing signed payment observations")
    for count, fit in ((14, 14), (83, 82)):
        require(f"#guard prefixCount blockLimit blockLimit payments{count} == {fit}" in observed,
                "Missing selection boundary")
    run([*bridge["LEAN"], payments.name], work, LEAN_PATH=str(work))
    batches = work / "BatchRows.lean"
    observed = batches.read_text().splitlines()
    require(sum(line.startswith("  ⟨") for line in observed) == 3 + 4 + 3,
            "Missing mixed payment observations")
    for name, index, cost, fits in (
        ("original", 1, 30_003_883, "false"),
        ("afterCleanup", 2, 29_999_403, "true"),
        ("fullBatch", 1, 30_137_629, "false"),
    ):
        require(f"#guard {name}[{index}].bill.weight == {cost}" in observed and
                f"#guard fitsIndividually blockLimit blockLimit {name} == {fits}" in observed,
                f"Changed indivisible payment boundary for {name}")
    require("#guard closingBill.maxUniform blockLimit == 258771" in observed,
            "Changed maximum uniform reservation")
    run([*bridge["LEAN"], "-o", "BatchRows.olean", batches.name], work, LEAN_PATH=str(work))
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    bridge["reject_examples"](bad, "import BatchRows\nopen Ghost.Meter\n", (
        ("Indivisible", "fitsIndividually blockLimit blockLimit original = true",
         "admitting the original batch by moving block boundaries"),
        ("TooMuch", "closingBill.reserveAt (closingBill.maxUniform blockLimit + 1) ≤ blockLimit",
         "adding one unit to every return at the measured maximum"),
    ))
    bridge["reject_examples"](bad, "import MaxRate\nopen Ghost.Meter\n", (
        ("Lost", "cap 64 = 64", "forwarding a whole sixty-fourth"),
        ("Round", "required 63 = 64", "rounding the last sub-64 amount upward"),
        ("Need", "need (priced release) = 75997", "using only net expense as the initial budget"),
        ("Late", "need (priced cancel) = 35153", "starting one gas below the cancellation requirement"),
        ("Wrong", "expense (close beforeCancel estimate) = 250000",
         "using all of the proposed action budget"),
        ("Last", "limit allowance (expense beforeCancel) = 242490",
         "forwarding one gas past the checked boundary"),
        ("Log", "estimate = recommit + appendCost", "omitting the closing logs"),
        ("Transfer", "limit allowance (expense beforePay) = 242489",
         "confusing the two successful paths"),
    ))
    bridge["reject_examples"](bad, "import Selection\nopen Ghost.Meter\n", (
        ("Upfront", "prefixCount 129000 blockLimit [⟨129744, ⟨125349, 0, 1⟩⟩] = 1",
         "accepting a receipt when the signed limit cannot fit"),
        ("StorageRefund", "prefixCount blockLimit 359556 [⟨282744, ⟨163195, 32639, 1⟩⟩] = 1",
         "crediting all storage refunds to the block allowance"),
        ("Reduced", "reserved 31000 6200 1 = 253800", "applying a refund to the full return budget"),
        ("Unrelated", "reserved 62000 6200 1 = 291000", "ignoring the refund on unrelated execution"),
        ("ActionRoom", "reserved (19 * recommit) 0 19 + actionReserve ≤ blockLimit",
         "reserving nineteen ordinary returns alongside an action"),
        ("AsWarm", "coldRepeat = warmRepeat", "assuming a native debit warms the access list"),
        ("Creation", "firstDebitWord = changeGas", "overlooking a first debit into an empty word"),
        ("MissingReserve", "actionReserve + 5000000 ≤ blockLimit",
         "fitting ordinary work into capacity set aside for an action"),
        ("NewWord", "wordWork 0 1 = changeGas", "treating a new storage word as populated"),
        ("MissingLog", "closingWork ≤ estimate", "covering a full return with the earlier estimate"),
        ("LowCall", "trialCharge ≤ limit allowance (expense beforeCancel)",
         "sending the trial price with the original allowance"),
        ("FurtherDrop", "nextBase 7 (15000000, 0) = 6", "assuming a fee decrease below seven"),
        ("Undercharge", "closingWork - 3 * changeGas + 3 * 1031 ≤ 240000",
         "exceeding the repeated write allowance by one per word"),
        ("OldDebit", "trialAction * 1 ≤ baseAction * 1", "charging a higher fee to an exact original debit"),
    ))
    print(f"Checked {len(seen)} Guard gas results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
