"""Stage the native header parser and run deterministic, offline correspondence checks."""

from hashlib import sha256
from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"
SOURCE = "c8a8ce383efe63dcab9c9d6636a65e4a3d27cb2b73dfa9ea628b0598ccf9b360"
TRANSLATION = "2998e3725dfce932a3416134530cb0b4ddbe2e424a27bd5ebbdc0ead6d05237c"
OBSERVED = "4ffc31ab70603f81d888c8043d53b55b76cee5003123903dd480692ac1bb7f21"


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def digest(text):
    return sha256(text.encode()).hexdigest()


def source():
    decoder = (CLIENT / "seal.rs").read_text()
    chain = (CLIENT / "header_chain.rs").read_text()

    def section(text, begin, end):
        require(text.count(begin) == text.count(end) == 1, f"Changed header section {begin}")
        return text[text.index(begin):text.index(end)]

    layout = section(decoder, "pub const HEADER_FIELDS:", "/// Why a seal is not valid.")
    layout = "".join(line for line in layout.splitlines(True)
                     if not line.startswith(("const MIX_DIGEST:", "const NONCE:")))
    return {"header.rs": layout
            + section(decoder, "struct Decoded {", "fn keccak256(")
            + section(decoder, "pub(crate) fn fee_fields(", "/// The header's seal hash:")
            + section(chain, "pub struct ParsedHeader<'a>", "/// A header chain checked from a trusted start")}


def source_digest(parts):
    return digest("".join(f"{name}\0{text}\0" for name, text in sorted(parts.items())))


def stage(work, parts):
    work.mkdir()
    for name, content in parts.items():
        (work / name).write_text(content)
    shutil.copyfile(HERE / "driver.rs", work / "main.rs")


def extractor(work):
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "header-parse"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "header-parse"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits", "visit-mut"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "1"}, check=True)
    return root / "target/debug/header-parse"


def run(work, *args):
    return subprocess.run(args, cwd=work, text=True, check=True, stdout=subprocess.PIPE).stdout


def observe(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    return run(work, work / "observe")


UNITS = ("ExtractedHeader",)
CHANGES = (
    ("Number", "NUMBER: usize = 8", "NUMBER: usize = 9",
     "numberSlot : Nat := 8", "numberSlot : Nat := 9"),
    ("Transactions", "field(4)?", "field(3)?", "txSlot : Nat := 4", "txSlot : Nat := 3"),
    ("Fee", "base = field(15)", "base = field(8)", "feeSlot : Nat := 15", "feeSlot : Nat := 8"),
    ("Extra", "Field::Bytes(32),", "Field::Bytes(31),", ".bytes 32", ".bytes 31"),
    ("Literal", "? < 0x80", "? < 0x7f", "first < 128", "first < 127"),
    ("Length", "if len < 56", "if len < 57", "len < 56", "len < 57"),
    ("End", "next <= end", "next < end", "next ≤ endPos", "next < endPos"),
    ("Width", "len > width", "len >= width", "v.length > width", "v.length ≥ width"),
)
REJECT = (
    ("Input", "Ok(Self { bytes,", "Ok(Self { bytes: &[],"),
    ("Digest", "hash: keccak256(header)", "hash: keccak256(&[])"),
    ("Start", "let mut at = header;", "let mut at = 0;"),
    ("Retain", "fields.get_mut(count)", "fields.get_mut(0)"),
    ("Advance", "at = next;", "at = end;"),
    ("Nested", "nested |= is_list", "nested = is_list"),
    ("Value", "&bytes[start..start + len]", "&bytes[..len]"),
    ("Receipt", "decoded.value(header, 5)", "decoded.value(header, 4)"),
    ("Fold", "(acc << 8) | u64::from(b)", "(acc << 7) | u64::from(b)"),
)


def alter(text, before, after):
    require(text.count(before) == 1, f"Expected a unique expression {before}")
    return text.replace(before, after)


def read_units(work):
    return {name: (work / f"{name}.lean").read_text() for name in UNITS}


def changed(units, before, after):
    name, = (key for key, text in units.items() if before in text)
    return {**units, name: alter(units[name], before, after)}


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review the changed header parser")
    stage(work, parts)
    translate = extractor(work)
    run(work, translate)
    units = read_units(work)
    require([digest(units[name]) for name in UNITS] == [TRANSLATION], "Review translated header rules")
    observed = observe(work)
    require(digest(observed) == OBSERVED, "Review changed header observations")
    (work / "ObservedHeader.lean").write_text(observed)
    print("Compared the production header parser and readers on synthetic inputs.", flush=True)

    def variant(label, original, replacement):
        sub = work / label
        name = "header.rs"
        stage(sub, {**parts, name: alter(parts[name], original, replacement)})
        return sub

    for label, original, replacement, before, after in CHANGES:
        sub = variant(label, original, replacement)
        run(sub, translate)
        require(read_units(sub) == changed(units, before, after), f"Unexpected {label} translation")
        other = observe(sub)
        require(other != observed, f"Compiled header parser missed {label}")
        (sub / "ObservedHeader.lean").write_text(other)
        print(f"Detected {label} through translation and execution.", flush=True)
    for label, original, replacement in REJECT:
        sub = variant(label, original, replacement)
        result = subprocess.run([translate], cwd=sub, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, check=False)
        require(result.returncode != 0 and "assertion" in result.stderr, f"Expected {label} rejection")
        print(f"Rejected changed {label} structure.", flush=True)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
