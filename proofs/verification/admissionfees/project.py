"""Extract and compare the native header-to-fee path, entirely offline."""

from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
HEADER = runpy.run_path(str(HERE.parent / "headerparse/project.py"))
QUOTES = runpy.run_path(str(HERE.parent / "quotes/project.py"))
digest, source_digest, require = (HEADER[k] for k in ("digest", "source_digest", "require"))
CLIENT = HEADER["CLIENT"]
between = QUOTES["between"]


def replace(text, before, after):
    require(text.count(before) == 1, f"Review fee projection for {before!r}")
    return text.replace(before, after)


def source():
    headers = HEADER["source"]()
    require(source_digest(headers) == HEADER["SOURCE"], "Review header readers")
    native = {name: QUOTES["read"](QUOTES["ROOT"] / name, pin)
              for name, pin in QUOTES["PINS"].items() if name.endswith(".rs")}
    spend, data, commit, fees = [native[f"client/src/{name}.rs"] for name in (
        "spend", "data/wire", "commit", "fees")]
    samples = (CLIENT / "header_sample.rs").read_text()
    lookup = samples[samples.index("    pub(crate) fn checked_tip("):]

    def constant(text, name):
        return between(text, "pub const " + name + ":", ";") + ";"

    parts = [
        "use core::fmt;",
        between(commit, "pub const V_MAX:", "/// The optional rule of a commitment"),
        constant(native["proofs/src/stark.rs"], "PROOF_FIELD_BYTES"),
        between((CLIENT / "note.rs").read_text(), "pub const NOTE_V2_PLAINTEXT_BYTES:",
                "pub const NOTE_BYTES:").rstrip(),
        constant((CLIENT / "note.rs").read_text(), "NOTE_BYTES"),
        constant((CLIENT / "lookup.rs").read_text(), "LOOKUP_TAG_BYTES"),
        between(spend, "const PROOF_START:", "/// The intended public payment"),
        "mod data {\nuse super::PROOF_FIELD_BYTES;",
        between(data, "const PROOF_START:", "impl From<FeeError>"),
        "}\nuse data::DATA_REVEAL_GAS;\nimpl ProvenChain {",
        between(lookup, "    pub fn tip_height(", "    /// The lowest height"),
        between(lookup, "    pub fn header_at(", "    /// Build the verifier's data holding context"),
        "}",
        between(fees, "#[derive(Debug", "#[cfg(test)]"),
        between(spend, "impl From<FeeError>", "/// An ordinary proof"),
        between(data, "impl From<FeeError>", "impl BuiltDataReveal"),
    ]
    fixtures = (HERE.parent / "headerparse/driver.rs").read_text()
    display = (HERE.parent / "receiptread/driver.rs").read_text()
    return {**headers, "native.rs": "\n".join(parts),
            "fixture.rs": between(fixtures, "fn encode(", "fn sample_headers(")
            + between(display, "fn bytes(mut xs:", "fn append(row:"),
            "main.rs": (HERE / "driver.rs").read_text()}


def linked_source(parts):
    """Connect each checked public fixture to the fee methods in native.rs."""
    invoke = '''    let mode = std::env::args().nth(1).unwrap();
    if mode == "coin" || mode == "data" {
        linked(&cases, &mode);
        return;
    }
'''
    marker = '    println!("import FeeCases'
    driver = replace(parts["main.rs"], marker, invoke + marker)
    linked = {**parts, "main.rs": driver + "\n" + (HERE / "linked.rs").read_text()}
    for side, package in (("coin", "coinadmission"), ("release", "dataadmission")):
        parent = runpy.run_path(str(HERE.parent / package / "project.py"))
        sources = parent["source"]()
        require(parent["source_digest"](sources) == parent["SOURCE"], f"Review {package}")
        source = sources.pop("main.rs")
        source = source[:source.index("fn sample(")]
        adapter = between(source, "impl FeeClass {", "fn keccak256(")
        source = replace(source, adapter, (HERE / "adapter.rs").read_text())
        source = replace(source, "quote: Result<Amount, FeeError>,", "prices: super::ProvenChain,")
        for name, text in sources.items():
            source = replace(source, f'include!("{name}")', f'include!("{side}_{name}")')
            linked[f"{side}_{name}"] = text
        linked[f"{side}.rs"] = source + "\n" + (HERE / f"{side}.rs").read_text()
    return linked


def stage(work, parts):
    work.mkdir()
    for name, text in parts.items():
        (work / name).write_text(text)


def extractor(work):
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "admission-fees"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "admission-fees"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "2"}, check=True)
    return root / "target/debug/admission-fees"


def run(work, *args):
    return subprocess.run(args, cwd=work, check=True, text=True, stdout=subprocess.PIPE).stdout


def build(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "-C", "overflow-checks=yes", "main.rs", "-o", "observe")


def observe(work, sample=False):
    build(work)
    return run(work, work / "observe", "sample" if sample else "full")


CONTROLS = runpy.run_path(str(HERE / "controls.py"))
CHANGES, RESIDUAL = CONTROLS["CHANGES"], CONTROLS["RESIDUAL"]
SOURCE = "5c3a5858524724998cf62c8fa2ae4ff74686ee07f3dd5b7c2ab18d33789f2cf4"
LINKED = "3728c8dc6d2d1aae58940974ca075760b941d2bf66608d7367e6bbb83e771464"
PINS = {
    "ExtractedFees.lean": "4e3fbb2585ef8438df145d1ba00320de6e85b953449a7d41f9ed8e60e62cd908",
    "ObservedFees.lean": "3938964179e2e1da2fbd7d9efd96f0d9182a71459e7c9d1bb733203e6ab95136",
    "ObservedCoinFees.lean": "cb0d6ea034aea2cd79f3b37a8a03f2847f6acaae8241804fc3ec4250e9a73d84",
    "ObservedDataFees.lean": "26e6af7508a09d0263e814a8418cb9953784f23156e6e1c58ca75a2e6c9ec354",
    "sample.txt": "bda1055340e192e389344531193c3b8f5b0a63c13f301db6d99a3a4fafb21250",
}


def pinned(work, name):
    text = (work / name).read_text()
    require(digest(text) == PINS[name], f"Review changed {name}")
    return text


def row(text, index):
    prefix = str(index) + " "
    results = [line for line in text.splitlines() if line.startswith(prefix)]
    require(len(results) == 1, f"Expected one native row {index}")
    return results[0]


def changes(work, parts, tool=None):
    rules = pinned(work, "ExtractedFees.lean")
    expected = pinned(work, "sample.txt")
    for label, before, after, original, replacement, index, _ in CHANGES:
        sub = work / label
        changed = {**parts, "native.rs": replace(parts["native.rs"], before, after)}
        if tool:
            stage(sub, changed)
            (sub / "ExtractedFees.lean").write_text(run(sub, tool))
            (sub / "sample.txt").write_text(observe(sub, True))
        for name, text in changed.items():
            require((sub / name).read_text() == text, f"Review {label} input {name}")
        require((sub / "ExtractedFees.lean").read_text() == replace(rules, original, replacement),
                f"Review translated {label} change")
        require(row((sub / "sample.txt").read_text(), index) != row(expected, index),
                f"Missing compiled {label} change on row {index}")
    for label, name, before, after in RESIDUAL:
        sub = work / label
        changed = {**parts, name: replace(parts[name], before, after)}
        if tool:
            stage(sub, changed)
            (sub / "ExtractedFees.lean").write_text(run(sub, tool))
        require((sub / name).read_text() == changed[name], f"Review residual {label} source")
        require((sub / "ExtractedFees.lean").read_text() == rules, f"Review residual {label} rule")
        require(source_digest(changed) != SOURCE, f"Uncaught residual {label} change")


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review fee sources or synthetic fixtures")
    stage(work, parts)
    tool = extractor(work)
    (work / "ExtractedFees.lean").write_text(run(work, tool))
    (work / "ObservedFees.lean").write_text(observe(work))
    (work / "sample.txt").write_text(run(work, work / "observe", "sample"))
    linked = linked_source(parts)
    require(source_digest(linked) == LINKED, "Review linked admission sources")
    sub = work / "linked"
    stage(sub, linked)
    build(sub)
    for kind in ("Coin", "Data"):
        (work / f"Observed{kind}Fees.lean").write_text(run(sub, sub / "observe", kind.lower()))
    for name in PINS:
        pinned(work, name)
    print("Recorded 41 fee histories and 54 native payment, reveal and revocation attempts.", flush=True)
    changes(work, parts, tool)
    print(f"Verified {len(CHANGES)} translated and compiled changes and {len(RESIDUAL)} residual changes.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: project.py WORK")
    project(Path(sys.argv[1]).resolve())
