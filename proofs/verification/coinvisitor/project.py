"""Replay the native recovery path with consensus receipt bytes as input."""

from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RECOVERY = runpy.run_path(str(HERE.parent / "coinrecovery/project.py"))
READER = runpy.run_path(str(HERE.parent / "receiptread/project.py"))
digest, source_digest, require, section = (READER[k] for k in ("digest", "source_digest", "require", "section"))


def replace(text, old, new):
    require(text.count(old) == 1, f"Review recovery adapter for {old!r}")
    return text.replace(old, new)


def source():
    # Respect the validators for both parent projections. Replace only the
    # synthetic adapter in the recovery driver, never the scan routines.
    reader = READER["source"]()
    require(source_digest(reader) == READER["SOURCE"], "Review receipt reader")
    native = reader["native.rs"]
    types = RECOVERY["receipt_types"]()
    require(types in native, "Review receipt record definitions")
    driver = RECOVERY["extract"](RECOVERY["pinned"]())
    driver = driver[:driver.index("fn histories()")]
    for start, end in (
        ("    // A compressed frontier", "\n}\n\nuse paths::"),
        ("    pub(super) fn near_full() -> Sequence", "\n}\nuse history::"),
        ("const NOTE_BYTES:", "const TAG_COIN_MARKER_SET_NODE:"),
        ("#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub enum ReceiptError", "#[derive(Clone)]\npub struct ProvenChain"),
        ("fn record(code:", "type Block ="),
    ):
        driver = replace(driver, section(driver, start, end), "")
    for old, new in (
        (types, 'include!("native.rs");'),
        ("type Salt = u8;", "type HeaderError = ();"),
        ("    [i; 32]", "    label(i)"),
        ("        salt: 1,", "        salt: Salt(label(1)),"),
        ("coin.marker.as_bytes()[0]", "coin.marker.as_bytes()[31]"),
        ("let mut receipts = Vec::new();",
         "let receipts = frame(codes, leaves.len() as u8, h, if at == h { fault } else { 0 });"),
        ("            receipts.push(vec![c, p]);\n", ""),
        ("header.extend(receipt_token(&receipts));", "header.extend(receipts_root(&receipts));"),
        ("ReceiptError::RootMismatch => (3, height),",
         "ReceiptError::RootMismatch | ReceiptError::Receipt { .. } | ReceiptError::CoinLog { .. } => (3, height),"),
        ("ReceiptError::RecordSequence { .. } => (4, height),",
         'ReceiptError::RecordSequence { .. } => (4, height),\n            _ => unreachable!(),'),
    ):
        driver = replace(driver, old, new)
    require(driver.count("leaf.value[0]") == 2, "Review synthetic marker labels")
    driver = driver.replace("leaf.value[0]", "leaf.value[31]")
    # The fixture writer uses the ordinary list/uint test helpers. Keep
    # production parsing outside the test configuration.
    receipts = (READER["CLIENT"] / "receipts.rs").read_text()
    writer = section(receipts, "    // Write the header at the right edge", "    pub struct Reader<")
    require(writer.count("#[cfg(test)]") == 2, "Review local fixture framing")
    writer = "mod writer {\n" + writer.replace("    #[cfg(test)]\n", "") + "}\n"
    display = (HERE.parent / "receiptread/driver.rs").read_text()
    show = section(display, "fn bytes(mut xs:", "fn append(row:")
    return {"native.rs": native, "scan.rs": driver, "writer.rs": writer + show,
            "main.rs": (HERE / "driver.rs").read_text()}


def stage(work, parts):
    work.mkdir()
    for name, text in parts.items():
        (work / name).write_text(text)


def extractor(work):
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "coin-visitor"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "coin-visitor"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "2"}, check=True)
    return root / "target/debug/coin-visitor"


def run(work, *args):
    return subprocess.run(args, cwd=work, check=True, text=True, stdout=subprocess.PIPE).stdout


def observe(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    run(work, work / "observe")


CONTROLS = runpy.run_path(str(HERE / "controls.py"))
CHANGES, RESIDUAL = CONTROLS["CHANGES"], CONTROLS["RESIDUAL"]
SOURCE = "b5141ddb1ae46a8e4ef39ae2a97494f47a963217fcbe14af031a3c4b33e43e6a"
PINS = {
    "ExtractedWire.lean": "d67a36bd87e2ce0c594f15dc3a375d22e394ffd954418235e9d65235ce4d5fd1",
    "ObservedWire0.lean": "27080e6a2a87d4b797d279688e86906bf85d7d70e2b30797e0724f5212bed48f",
    "ObservedWire1.lean": "5e942ba1bed376c08977c12cb078aed24896e74d19831238027901f16f8abd30",
    "ObservedWire2.lean": "fd1255b9b4db9322d6382ea6c1dbce3f6a0188a7a7db72001a2984106da12572",
    "ObservedWire3.lean": "c02ea40b04320b3cd619802766bd5eacbfe9ab59eb15f0e18a009a0b2add5d88",
    "ObservedWire4.lean": "689a60afd0c7502c25df77510e1d94df65f12f5f165854e65b7cdd45e1685e27",
    "ObservedWire5.lean": "974a09a235b70cc7beec082c9abf0edb02b0c85ea9c570fc7add99402afd39b9",
    "ObservedWire6.lean": "87046172c841101d67bb1d1bedd349b95126452ad117ca0900954f41af0b10b6",
    "ObservedWire7.lean": "9232c98073eb9c391bc849d5ae2a6b2dba8c1a108f81433a24003e3411b4a374",
    "sample.txt": "0582341637c8a064d632b66da43669c0ebb1646965abf2364101eab47a9a633d",
}


def pinned(work, name):
    text = (work / name).read_text()
    require(digest(text) == PINS[name], f"Review changed {name}")
    return text


def sample(work):
    return run(work, work / "observe", "sample")


def changes(work, parts, tool=None):
    rules = pinned(work, "ExtractedWire.lean")
    expected = pinned(work, "sample.txt")
    for label, before, after, original, replacement, _ in CHANGES:
        sub = work / label
        changed = {**parts, "scan.rs": replace(parts["scan.rs"], before, after)}
        if tool:
            stage(sub, changed)
            (sub / "ExtractedWire.lean").write_text(run(sub, tool))
            run(sub, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
            (sub / "sample.txt").write_text(sample(sub))
        for name, text in changed.items():
            require((sub / name).read_text() == text, f"Changed {label} input {name}")
        require((sub / "ExtractedWire.lean").read_text() == replace(rules, original, replacement),
                f"Review translated {label} change")
        require((sub / "sample.txt").read_text() != expected, f"Missing compiled {label} change")
    for label, name, before, after in RESIDUAL:
        sub = work / label
        changed = {**parts, name: replace(parts[name], before, after)}
        if tool:
            stage(sub, changed)
            (sub / "ExtractedWire.lean").write_text(run(sub, tool))
        require((sub / name).read_text() == changed[name], f"Review residual {label} source")
        require((sub / "ExtractedWire.lean").read_text() == rules, f"Review residual {label} rule")
        require(source_digest(changed) != SOURCE, f"Uncaught residual {label} change")


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review native receipt transfer or fixture")
    stage(work, parts)
    tool = extractor(work)
    (work / "ExtractedWire.lean").write_text(run(work, tool))
    observe(work)
    (work / "sample.txt").write_text(sample(work))
    for name in PINS:
        pinned(work, name)
    print("Recorded 31 native comparisons of receipt histories, results and checkpoints.", flush=True)
    changes(work, parts, tool)
    print(f"Verified {len(CHANGES)} translated and compiled edits and {len(RESIDUAL)} residual changes.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: project.py WORK")
    project(Path(sys.argv[1]).resolve())
