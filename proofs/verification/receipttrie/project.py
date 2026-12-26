"""Compile the checked client slices and link the opening's RLP key layout."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src/receipts.rs"
PIN = "d832eda3bebe507fcfbf3998e09f65627d05083d54e2f4e7fde0a7485ae41a86"
DEFINITIONS = "9f43948c7ab41b0cecc6fd9f28928a13a7c5bd9a25226cda2ca7690a8074314f"
OBSERVED = "70dd6d3e00bb1ffa8b066cd2b43461d78c2248e8f6b4d86fba87cf8688ea0c05"


# Change only the extracted copy, after the source digest check. Each
# compiled variant must alter the trace and fail the kernel comparison.
CONTROLS = {
    "HighIndex": ("let be = index.to_be_bytes();", "let be = (index & (u64::MAX >> 8)).to_be_bytes();"),
    "BorrowTwice": ("if index == 0 { self.zero_value }", "if index == 0 { self.receipts[0].as_ref() }"),
    "InlineLimit": ("if len < 32 {", "if len <= 32 {"),
    "LeafFlag": ("if leaf { 0x20 }", "if leaf { 0x10 }"),
    "LongString": ("if len < 56 {", "if len < 55 {"),
    "LostTopic": ("spilled.extend_from_slice(&pair);", "spilled.extend_from_slice(&pair[1..]);"),
}


def section(src, start, end):
    a = src.index(start)
    return src[a:src.index(end, a)]


def opening():
    def read(name):
        return (HERE.parent / f"{name}.lean").read_text()

    parts = []
    for file, definition in [("Leaf", "digit"), ("Receipt", "fixed")]:
        parts.append(next(line for line in read(file).splitlines() if line.startswith(f"def {definition} ")))
    parts.append(section(read("PositionStep"), "def positionWidth ", "end Ghost.Opening").strip())
    defs = "\n\n".join(parts)
    if sha256(defs.encode()).hexdigest() != DEFINITIONS:
        raise SystemExit("Review the integer and path encoding in the opening proof")
    return f"namespace Ghost.ReceiptTrie\n\n{defs}\n\nend Ghost.ReceiptTrie\n"


def extract(src):
    fragments = {
        "CONSTANTS": section(src, "pub const EMPTY_ROOT:", "\n\n///"),
        "ENTRY": section(src, "pub fn receipts_root<", "\n/// Checks a block"),
        "CHECKED": section(src, "fn checked_bytes<", "\n/// Emit only"),
        "READ_LOGS": section(src, "pub(crate) fn read_receipt<", "\n/// Reads a commit"),
        "BUILDER": section(src, "fn nibbles(", "\n#[cfg(test)]\nmod trie_tests;"),
        "REFERENCE_RLP": src[src.index("// The general, materialized trie"):],
    }
    driver = (HERE / "driver.rs").read_text()
    for name, fragment in fragments.items():
        marker = f"// {name}\n"
        if driver.count(marker) != 1:
            raise SystemExit(f"Missing Rust insertion point for {name}")
        driver = driver.replace(marker, fragment + "\n")
    return driver


def run(work, driver, name, *flags):
    (work / f"{name}.rs").write_text(driver)
    subprocess.run(["rustc", "--edition=2024", "--cfg", "test", "-Dwarnings", f"{name}.rs", "-o", name],
                   cwd=work, check=True)
    return subprocess.run([work / name, *flags], cwd=work, check=True, stdout=subprocess.PIPE).stdout


def project(work):
    raw = CLIENT.read_bytes()
    if sha256(raw).hexdigest() != PIN:
        raise SystemExit("Review the Rust receipt trie and borrowed receipt mapping")
    work.mkdir()
    (work / "ReceiptSource.lean").write_text(opening())
    driver = extract(raw.decode())
    result = run(work, driver, "observe")
    if sha256(result).hexdigest() != OBSERVED:
        raise SystemExit("Review the compiled 64-bit receipt trie observations")
    (work / "ReceiptObserved.lean").write_bytes(result)
    for name, (old, new) in CONTROLS.items():
        if driver.count(old) != 1:
            raise SystemExit(f"Review source control {name}")
        changed = run(work, driver.replace(old, new), "variant", "--record")
        if changed == result:
            raise SystemExit(f"Unobserved source control {name}")
        (work / f"{name}.lean").write_bytes(changed)
    print("Compared compiled Rust trie encodings and produced six changed-source controls.")


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
