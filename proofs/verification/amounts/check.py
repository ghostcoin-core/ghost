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
    bridge["reject_examples"](bad, "import ActiveGates\nopen Ghost.Amounts\n", (
        ("BinaryCarry", "into triple 3 < 2", "a carry restricted to one"),
        ("Beyond", "({largest with fee := 2} : Parts).sum < 2^96",
         "the first balance past the upper limit"),
        ("DropFee", "largest.pay + largest.rest = 2^96-1", "omitting the fee"),
        ("WrongWord", "Ghost.amount (Ghost.hidden (grid triple) 120) = triple.rest",
         "reading change as input"),
        ("WrongOrder", "Ghost.amount (Ghost.published (pub largest) 195) = largest.pay",
         "swapping public words"),
        ("LostFlag", "grid triple 0 3823 = 0", "suppressing the final internal carry bit"),
        ("Third", "payouts [(100,5),(880,15),(1,0)] + charges [(100,5),(880,15),(1,0)] ≤ 1000",
         "one more withdrawal than the budget allows"),
        ("MissingLiteral", "fixed 96 9 = some 0", "erasing a fixed byte outside the amount rows"),
    ))
    print(f"Checked {len(seen)} amount domain results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
