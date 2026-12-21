"""Kernel checks for the exact domain of ordinary amounts."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "ColumnCarry ByteCells MakeTrace SideConditions AllEquations ExactAmounts PaymentList "
    "DomainCases FixedAmounts ConstantColumns ActiveGates "
).split()
REQUIRED = {"Ghost.Amounts." + name for name in (
    "descend decompose smallLimb afterSix initial bounded limit onePlace firstFlag nextFlag separate "
    "together fieldBit byteBelow bitBelow reconstructByte zeros prefixValue exactWord limbExponent "
    "bytePair publicByte extractPay extractFee fieldSize steady bitPosition selectedRow selectedByte "
    "privateFields inputFields restFields flagCells flagPair noOverlap assemble asWired firstPlace "
    "lastPlace wires constructed readEquals reports exactRange uniqueInput exactRest uniqueRest "
    "increased noExtraLimb nonzero width erase build exactSchedule affordable uniqueEnding splitAt "
    "sameSum reorder exactExhaustion doubleCarry wide top tooMuch completeWithdrawal noThirdPayment "
    "feeOnlyCase constants otherRows size sameSelected sameUpper otherBits otherByte everyBit "
    "literals restrict flagAcross fillGates readFilled exactGates extend "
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
    (bad / "BinaryCarry.lean").write_text(
        "import ActiveGates\nopen Ghost.Amounts\n"
        "example : into triple 3 < 2 := by decide\n")
    bridge["must_reject"](bad, "BinaryCarry.lean", "a carry restricted to one")
    (bad / "Beyond.lean").write_text(
        "import ActiveGates\nopen Ghost.Amounts\n"
        "example : ({largest with fee := 2} : Parts).sum < 2^96 := by decide\n")
    bridge["must_reject"](bad, "Beyond.lean", "the first balance past the upper limit")
    (bad / "DropFee.lean").write_text(
        "import ActiveGates\nopen Ghost.Amounts\n"
        "example : largest.pay + largest.rest = 2^96-1 := by decide\n")
    bridge["must_reject"](bad, "DropFee.lean", "omitting the fee")
    (bad / "WrongWord.lean").write_text(
        "import ActiveGates\nopen Ghost.Amounts\n"
        "example : Ghost.amount (Ghost.hidden (grid triple) 120) = triple.rest := by decide\n")
    bridge["must_reject"](bad, "WrongWord.lean", "reading change as input")
    (bad / "WrongOrder.lean").write_text(
        "import ActiveGates\nopen Ghost.Amounts\n"
        "example : Ghost.amount (Ghost.published (pub largest) 195) = largest.pay := by decide\n")
    bridge["must_reject"](bad, "WrongOrder.lean", "swapping public words")
    (bad / "LostFlag.lean").write_text(
        "import ActiveGates\nopen Ghost.Amounts\n"
        "example : grid triple 0 3823 = 0 := by decide\n")
    bridge["must_reject"](bad, "LostFlag.lean", "suppressing the final internal carry bit")
    (bad / "Third.lean").write_text(
        "import ActiveGates\nopen Ghost.Amounts\n"
        "example : payouts [(100,5),(880,15),(1,0)] + charges [(100,5),(880,15),(1,0)] ≤ 1000 := by decide\n")
    bridge["must_reject"](bad, "Third.lean", "one more withdrawal than the budget allows")
    (bad / "MissingLiteral.lean").write_text(
        "import ActiveGates\nopen Ghost.Amounts\n"
        "example : fixed 96 9 = some 0 := by decide\n")
    bridge["must_reject"](bad, "MissingLiteral.lean", "erasing a fixed byte outside the amount rows")
    print(f"Checked {len(seen)} amount domain results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
