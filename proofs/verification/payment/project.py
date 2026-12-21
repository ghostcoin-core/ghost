"""Derive fixed-width payment and block examples from the shared Go frames."""

from pathlib import Path
from textwrap import wrap
import sys

HERE = Path(__file__).resolve().parent


def render():
    output = ["-- Generated from the node frames checked in the ledger suite.",
              "import PaymentExecution", "", "namespace Ghost.PaymentBridge", ""]
    count = 0
    for line in (HERE.parent / "rootwire/frames.txt").read_text().splitlines():
        path, chain, size, frame = line.split()
        if path != "2":
            continue
        count += 1
        raw = bytes.fromhex(frame)
        if int(size) != count or len(raw) != 11 + count * 84:
            raise SystemExit("Unexpected payment count")
        output.append(f"def bindings{count} : Rows := [")
        for i in range(11, len(raw), 84):
            a = int.from_bytes(raw[i:i + 20], "big")
            k = int.from_bytes(raw[i + 20:i + 52], "big")
            m = int.from_bytes(raw[i + 52:i + 84], "big")
            output.extend([f"  ⟨{a},", f"    {k},", f"    {m}⟩,"])
        output[-1] = output[-1][:-1] + "]"
        output.extend(["", f"def input{count} : List Nat := ["])
        output.extend("  " + line for line in wrap(", ".join(map(str, raw)), 92))
        output[-1] += "]"
        output.extend(["", f"def network{count} : Nat := {chain}", ""])
    if count != 4:
        raise SystemExit("Missing payment frames")
    output.append("end Ghost.PaymentBridge")
    return "\n".join(output) + "\n"


if __name__ == "__main__":
    path = Path(sys.argv[1]) / "PaymentSamples.lean"
    path.write_text(render())
    if path.read_bytes() != (HERE / path.name).read_bytes():
        raise SystemExit("The payment projection changed")
