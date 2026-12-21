"""Kernel checks for decimal and byte encodings of amounts."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "Radix Trim UnitsConfig Decimal PaymentWord UniqueBytes UnitRows UnitChecks "
).split()
REQUIRED = {"Ghost.Units." + name for name in (
    "encodedLength encodedDigits zeroDigits accumulate concatenate smallValue exactWidth "
    "injectiveWord extend leadingDecomposition recoverFraction leadingValue minimalValue "
    "preservesValid trailingValid trailingBound minimalValid nonempty noLeading canonicalWhole "
    "noTrailing paddedValue profile exactDecimal parseIff positiveOnly aboveRange tooManyPlaces "
    "formattedValid canonical formattedValue roundTrip displayFaithful typedAmount capacity "
    "bytesOfAmount sameBytes highHalfZero readsWide noChange identicalOnWire allConsumed "
    "noTruncation outsideWord cannotAlias positiveWord userToWire changedAmount splitLast "
    "reconstruct canonicalBytes exactReader encodedDisplay generated smallest zeroValue "
    "decimalPlaces normalized byteLimit oneMore "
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
    (bad / "LostWei.lean").write_text(
        "import UnitChecks\nopen Ghost.Units\n"
        "example : pay ⟨[1],List.replicate 17 0 ++ [1]⟩ = some scale := by decide\n")
    bridge["must_reject"](bad, "LostWei.lean", "dropping the last unit")
    (bad / "ExcessPrecision.lean").write_text(
        "import UnitChecks\nopen Ghost.Units\n"
        "example : parse ⟨[1],List.replicate 19 0⟩ = some scale := by decide\n")
    bridge["must_reject"](bad, "ExcessPrecision.lean", "accepting 19 decimals")
    (bad / "ZeroPayment.lean").write_text(
        "import UnitChecks\nopen Ghost.Units\n"
        "example : pay ⟨[0],[]⟩ = some 0 := by decide\n")
    bridge["must_reject"](bad, "ZeroPayment.lean", "a zero payment")
    (bad / "ExtraBit.lean").write_text(
        "import UnitChecks\nopen Ghost.Units\n"
        "example : readAmount (word (maximum+1)) = some 0 := by decide\n")
    bridge["must_reject"](bad, "ExtraBit.lean", "silently wrapping the highest amount")
    (bad / "Short.lean").write_text(
        "import UnitChecks\nopen Ghost.Units\n"
        "example : readAmount (List.replicate 31 0) = some 0 := by decide\n")
    bridge["must_reject"](bad, "Short.lean", "a short value field")
    (bad / "LittleEndian.lean").write_text(
        "import UnitChecks\nopen Ghost.Units\n"
        "example : readAmount (1 :: List.replicate 31 0) = some 1 := by decide\n")
    bridge["must_reject"](bad, "LittleEndian.lean", "reversing the byte order")
    print(f"Checked {len(seen)} amount and byte results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
