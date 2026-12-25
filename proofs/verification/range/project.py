"""Read the public header range format without changing the client."""

from hashlib import sha256
from pathlib import Path
import re

CLIENT = Path(__file__).resolve().parents[3] / "client"
PINS = {
    "header_sample.rs": "646ccc33e37513b40b05e2221b9b611dac177e05aa8c1927edb7ebb1b3776850",
    "hash.rs": "045c90fe8ed1597777cd6ecbe12d2b926945d34659e14d871bd43a2ca34216ff",
}
for name, digest in PINS.items():
    if sha256((CLIENT / "src" / name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Check the range proof against {name}")
source = (CLIENT / "src/header_sample.rs").read_text()
print("namespace Ghost.Range\n")
for name in ("leaf", "node", "root"):
    tag, = re.findall(r'pub const TAG_HEADER_MMR_' + name.upper() + r': &str = "([^"]+)";', source)
    ascii_bytes = list(tag.encode("ascii"))
    if not 0 < len(ascii_bytes) < 256:
        raise SystemExit("Invalid tag")
    print(f"def {name}Tag : List Nat := {[len(ascii_bytes), *ascii_bytes]}")
width, = re.findall(r'pub const MMR_NODE_BYTES: usize = (\d+);', source)
print(f"def nodeWidth : Nat := {int(width)}")
rows = []
for line in Path(__file__).with_name("positions.txt").read_text().splitlines():
    raw, siblings, peaks = line.split(" | ")
    index, work, prior, total = map(int, raw.split())
    path = [] if siblings == "-" else list(map(int, siblings.split()))
    others = list(map(int, peaks.split()))
    if index != len(rows) or work != index + 1 or len(others) != 2:
        raise SystemExit("Range observation mismatch")
    rows.append(f"({index},{work},{prior},{total},{path},{others})")
if len(rows) != 13:
    raise SystemExit("Missing observations")
print("\ndef observations : List (Nat × Nat × Nat × Nat × List Nat × List Nat) :=")
print("  [" + ",\n   ".join(rows) + "]")
print("\nend Ghost.Range")
