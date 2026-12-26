"""Compile only public admission code. Ownership and primitive results are inputs."""

from hashlib import sha256
from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"
PROOFS = HERE.parents[1] / "src"
ENCODING = runpy.run_path(str(HERE.parent / "revealencoding/project.py"))
BRIDGE = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = BRIDGE["require"]


CONTROLS = runpy.run_path(str(HERE / "controls.py"))
CHANGES, RESIDUAL = CONTROLS["CHANGES"], CONTROLS["RESIDUAL"]
SOURCE = "053e193cf529cef5dcf892c64d128d55d2ebb1cd8e0aa8eb107b75c19c9eb2c2"
PINS = {
    "ExtractedAdmission.lean": "0964ed59195a77bd79ef89f0b2a26449af6fc91913f6e2780f79998120c15010",
    "ObservedAdmission.lean": "998b5cbe4ea4092b4c41ee14e41b0b76982b413326c4ea1bf3e5a12030972123",
}


def digest(text):
    return sha256(text.encode()).hexdigest()


def source_digest(parts):
    return digest("".join(f"{name}\0{text}\0" for name, text in sorted(parts.items())))


def replace(text, old, new):
    require(text.count(old) == 1, f"Review occurrence of {old}")
    return text.replace(old, new)


def cut(text, start, stop):
    i = text.index(start)
    return text[i:text.index(stop, i)]


def item(text, start):
    end = "\n" + start[:len(start)-len(start.lstrip())] + "}"
    return cut(text, start, end) + end


def line(text, key):
    return cut(text, "pub const " + key + ":", "\n")


def source():
    client = (CLIENT / "data.rs").read_text()
    hold = (CLIENT / "data/hold.rs").read_text()
    wire = (CLIENT / "data/wire.rs").read_text()
    binding = (PROOFS / "binding.rs").read_text()
    production = ENCODING["production"]()
    require(digest(production) == ENCODING["PIN"], "Review the shared pre-submission methods")
    # Include the native equality derive for the holding parameter check.
    original = item(binding, "pub struct ChainParams {")
    derived = item(binding, "#[derive(Clone, Debug, PartialEq, Eq)]\npub struct ChainParams {")
    production = replace(production, original, derived)

    # The surrounding functions have new signatures so the last public
    # operands can be returned for comparison. All earlier statements
    # are unchanged. Do not stage any private proof inputs.
    def gates(text, name):
        part = cut(text, "    pub fn " + name + "<", "        let bytes = key.key_bytes();")
        return part.split(" {\n", 1)[1]

    admission = "\n".join((
        line((CLIENT / "commit.rs").read_text(), "DATA_RESERVE_WEI"),
        line(binding, "PROTOCOL_VERSION_1"),
        line((PROOFS / "hash.rs").read_text(), "EMPTY_RULE"),
        item((PROOFS / "data.rs").read_text(), "pub struct DataRevealRequest {"),
        item((PROOFS / "hold.rs").read_text(), "pub struct HoldContext {"),
        item(client, "pub struct DataRevealTerms {"),
        "impl ProvenChain {",
        item(client, "    fn data_params("),
        item(wire, "    pub fn check_data_reveal_fee("),
        "}",
        "impl FoundData {",
        "    fn public_release(&self, current: &ProvenChain, key: &Ownership, terms: DataRevealTerms)",
        "        -> Result<(ChainParams, DataRevealRequest), DataError> {",
        gates(client, "prove_data_reveal") + "        let _ = commit;\n        Ok((params, request))\n    }",
        "    fn public_hold(&self, current: &ProvenChain, key: &Ownership, params: &ChainParams,",
        "        context: &HoldContext) -> Result<(), DataError> {",
        gates(hold, "prove_data_hold") + "        Ok(())\n    }",
        "}", "",
    ))
    require("key.key_bytes" not in admission and "randomness" not in admission, "Nonpublic fixture input")
    # Retain the original encoder fixture's public objects, price adapter
    # and recording digest. Add just the two new error variants.
    support = (HERE.parent / "revealencoding/driver.rs").read_text().split("// Construct a second frame", 1)[0]
    support = replace(support, "pub enum DataError {", "pub enum DataError {\n    WrongKey,\n    Proof(()),")
    return {"production.rs": production, "admission.rs": admission,
            "main.rs": support + (HERE / "driver.rs").read_text()}


def stage(work, parts):
    work.mkdir()
    for name, text in parts.items():
        (work / name).write_text(text)


def extractor(work):
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "data-admission"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "data-admission"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "2"}, check=True)
    return root / "target/debug/data-admission"


def run(work, *args):
    return subprocess.run(args, cwd=work, check=True, text=True, stdout=subprocess.PIPE).stdout


def observe(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    return run(work, work / "observe")


def compare(work, tool):
    (work / "ExtractedAdmission.lean").write_text(run(work, tool))
    (work / "ObservedAdmission.lean").write_text(observe(work))


def pinned(work, name):
    text = (work / name).read_text()
    require(digest(text) == PINS[name], f"Review changed {name}")
    return text


def changes(work, parts, tool=None):
    result = pinned(work, "ExtractedAdmission.lean")
    observed = pinned(work, "ObservedAdmission.lean")
    for label, before, after, original, replacement, _ in CHANGES:
        sub = work / label
        point = replace(parts["admission.rs"], before, after)
        sample = {**parts, "admission.rs": point}
        if tool:
            stage(sub, sample)
            compare(sub, tool)
        for name, text in sample.items():
            require((sub / name).read_text() == text, f"Changed {label} input {name}")
        require((sub / "ExtractedAdmission.lean").read_text() == replace(result, original, replacement),
                f"Review translated {label} change")
        require((sub / "ObservedAdmission.lean").read_text() != observed, f"Missing compiled {label} change")
    for label, before, after in RESIDUAL:
        sub = work / label
        sample = {**parts, "production.rs": replace(parts["production.rs"], before, after)}
        if tool:
            stage(sub, sample)
            (sub / "ExtractedAdmission.lean").write_text(run(sub, tool))
        require((sub / "production.rs").read_text() == sample["production.rs"], f"Review residual {label} source")
        require((sub / "ExtractedAdmission.lean").read_text() == result, f"Review residual {label} rule")
        require(source_digest(sample) != SOURCE, f"Uncaught residual {label} change")


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review admission guards, parameters or native fixtures")
    stage(work, parts)
    tool = extractor(work)
    compare(work, tool)
    for name in PINS:
        pinned(work, name)
    print("Recorded 25 reveals, 25 revocations and 20 holding requests.", flush=True)
    changes(work, parts, tool)
    print(f"Verified {len(CHANGES)} translated and compiled admission edits and {len(RESIDUAL)} residual changes.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: project.py WORK")
    project(Path(sys.argv[1]).resolve())
