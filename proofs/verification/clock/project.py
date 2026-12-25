"""Pin both implementations, compare their arithmetic, and emit the kernel inputs."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCES = {
    "consensus/ghostrules/difficulty.go": "3a0a97a10a8b4691f01b118e0ad389c8b9189faa0bf8780350dd077b63d7340c",
    "consensus/ghostrules/params.go": "022abcfb5c875896944d1fac40357c0716572de65a5ad108526211ad28f79945",
    "consensus/ghostrules/timestamp.go": "a249c033370b07e7eb301f8f5b7bd46b6b40b319746b5a5cb7f25d6aee421e69",
    "consensus/randomx/consensus.go": "0d05c15b9ed4ca6e15e95ef163830803c41e908c643a145b19417c5e3beaf045",
}
CLIENT = "7e7e4fcbc2642a1a8ac72bc000f53ab571f6e9d49910d38ecafcf591e460ffb4"


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path, version):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == version, f"Review arithmetic mapping in {path.name}")
    return raw.decode("utf-8")


def compare(work, raw):
    src = read(HERE.parents[2] / "client/src/header_chain.rs", CLIENT)
    # The arithmetic is self-contained. No hashing, headers or network activity.
    arithmetic = src[src.index("/// An unsigned 256-bit integer"):src.index("/// A pinned header")]
    limit = next(line for line in src.splitlines() if line.startswith("const TIMESTAMP_LIMIT:"))
    code = "use core::cmp::Ordering;\nuse core::fmt;\n" + arithmetic + limit + "\n"
    (work / "comparison.rs").write_text(code + (HERE / "client.rs").read_text())
    subprocess.run(["rustc", "--edition=2024", "-C", "overflow-checks=yes",
                    "comparison.rs", "-o", "comparison"], cwd=work, check=True)
    subprocess.run([work / "comparison"], input=raw, cwd=work, check=True)


def power(n):
    require(n > 0 and (n & (n - 1)) == 0, "Expected a power of two")
    return f"2^{n.bit_length() - 1}"


def params(work, records):
    coeff, = [r for r in records if r[0] == "coefficients"]
    bits, c1, c2, c3, rounding, radix, maxval, latest = map(int, coeff[1:])
    require(1 << bits == radix, "Invalid fixed-point scale")
    a, b = [list(map(int, r[1:])) for r in records if r[0] == "profile"]
    require(a[0] == 0 and b[0] == 1 and a[2] == b[2] and a[4:] == b[4:], "Check profiles")
    (work / "Schedule.lean").write_text(f"""import Std

-- Read from the pinned consensus rules with project.py.
namespace Ghost.Clock

inductive Profile where
  | fast
  | slow
  deriving DecidableEq

def interval : Profile → Nat
  | .fast => {a[1]}
  | .slow => {b[1]}

def start : Profile → Nat
  | .fast => {power(a[3])}
  | .slow => {power(b[3])}

def minimum : Nat := {power(a[4])}
def halfLife : Nat := {a[2]}
def drift : Nat := {a[5]}
def cutoff : Nat := {power(latest)}
def radix : Nat := {power(radix)}
def c1 : Nat := {c1}
def c2 : Nat := {c2}
def c3 : Nat := {c3}
def roundUp : Nat := {power(rounding)}
def maxValue : Nat := {power(maxval + 1)} - 1

end Ghost.Clock
""")


def rows(work, records):
    cases = []
    positive = [0, 0]
    times = [[], []]
    for r in records:
        if r[0] == "row":
            index = int(r[1])
            profile = (".fast", ".slow")[index]
            require(len(r) == 10, "Missing ASERT value")
            if int(r[3]) > 0:
                positive[index] += 1
            cases.append("⟨" + profile + ", " + ", ".join(map(str, map(int, r[2:]))) + "⟩")
        elif r[0] == "time":
            times[int(r[1])].append("⟨" + ", ".join(map(str, map(int, r[2:5]))) + ", ." + r[5] + "⟩")
    require(len(cases) == len(set(cases)) == 92 and positive == [44, 44],
            "Unexpected header case coverage")
    require(len(times[0]) == len(set(times[0])) == len(times[1]) == 14
            and set(times[0]) == set(times[1]), "Mismatched timestamp coverage")
    body = "import ClockCase\n\nnamespace Ghost.Clock\n\n"
    for name, ty, values in (("examples", "Case", cases), ("times", "TimeCase", times[0])):
        body += f"def {name} : List {ty} := [\n  " + ",\n  ".join(values) + "]\n\n"
    (work / "ClockRows.lean").write_text(body + "end Ghost.Clock\n")
    return sum(positive), sum(map(len, times))


def main(node, work):
    for name, version in SOURCES.items():
        read(node / name, version)
    raw = (work / "actual.txt").read_bytes()
    compare(work, raw)
    records = [line.split() for line in raw.decode("ascii").splitlines()]
    params(work, records)
    positive, timestamps = rows(work, records)
    print(f"Matched {positive} positive-height difficulty and {timestamps} timestamp comparisons in the two profiles.")


if __name__ == "__main__":
    main(*[Path(p).resolve() for p in sys.argv[1:]])
