"""Stage the native header transition and compare serial and grouped client behavior."""

from hashlib import sha256
from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client"
PARSER = runpy.run_path(str(HERE.parent / "headerparse/project.py"))
require = PARSER["require"]
digest = PARSER["digest"]
source_digest = PARSER["source_digest"]
run = PARSER["run"]
alter = PARSER["alter"]
SOURCE = "ef9964db55baa1f2f8114abe73e857152dd58109b0fad0e45fe0ce9bed55cd0f"
TRANSLATION = "307522dd466a7381337e21608c562311db1a4ffa85861c62bb7995b92bd1761d"
OBSERVED = "08626a74dcd29f57d6a11fb304329b291c00e47e2701df9b470f2f2f4ac1989e"


def stage(work, parts):
    work.mkdir()
    for name, content in parts.items():
        (work / name).write_text(content)
    shutil.copyfile(HERE / "driver.rs", work / "main.rs")


def addition():
    path = HERE.parent / "clock"
    schedule = (path / "Schedule.lean").read_text()
    header = (path / "HeaderWork.lean").read_text()
    addition = (path / "WorkAddition.lean").read_text()
    limit, = (line for line in schedule.splitlines(True) if line.startswith("def maxValue "))
    return ("import Std\n\nnamespace Ghost.Clock\n\n" + limit
            + header[header.index("def checkedSum "):header.index("inductive Tracked")]
            + addition[addition.index("def limb"):]
            + "#print axioms Ghost.Clock.sumExact\n#print axioms Ghost.Clock.rejectOverflow\n")


def source():
    raw = (CLIENT / "src/header_chain.rs").read_text()

    def section(start, stop):
        require(raw.count(start) == raw.count(stop) == 1, f"Review changed header section {start}")
        return raw[raw.index(start):raw.index(stop)]

    # Use the original structs and methods. Required values, key observations
    # and seal results are supplied by the synthetic driver.
    chain = (
        section("#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]", "    fn wrapping_sub(")
        + "}\n"
        + section("impl From<u64> for U256", "impl fmt::Display for U256")
        + section("/// The chain constants of spec 06,", "impl ChainParams")
        + section("/// Why a header is refused.", "impl fmt::Display for ChainError")
        + section("/// What adding a header did.", "/// A decoded header bound to the bytes")
        + section("pub struct HeaderChain {", "impl HeaderChain {")
        + "impl HeaderChain {\n"
        + section("    pub fn add_header(", "    /// The hash of the key block for a header")
        + section("    pub fn best_hash(", "    /// How many RandomX caches are held now")
        + "}\n"
    )
    parser = PARSER["source"]()
    require(source_digest(parser) == PARSER["SOURCE"], "Review changed header decoder")
    return {**parser, "chain.rs": chain, "StepAddition.lean": addition()}


def extractor(work):
    # Reuse the exact parent projection with its pinned parser dependency.
    # The fixture also uses the client's locked Rayon version.
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    lock = lock.replace("codeproofs-extract-rust", "header-step").replace(' "syn",', ' "rayon",\n "syn",')
    rayon = {"rayon", "rayon-core", "either", "crossbeam-deque", "crossbeam-epoch", "crossbeam-utils"}
    for part in (CLIENT / "Cargo.lock").read_text().split("\n[[package]]\n")[1:]:
        name = part.splitlines()[0].split('"')[1]
        if name in rayon:
            lock += "\n[[package]]\n" + part.strip() + "\n"
            rayon.remove(name)
    require(not rayon, "Review locked Rayon dependencies")
    root = work / "parser"
    (root / "src/bin").mkdir(parents=True)
    (root / "Cargo.lock").write_text(lock)
    (root / "Cargo.toml").write_text(
        '[package]\nname = "header-step"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nrayon = "=1.12.0"\n'
        'syn = { version = "=2.0.119", features = ["full", "extra-traits", "visit-mut"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    shutil.copyfile(HERE.parent / "headerparse/extract.rs", root / "src/bin/parent.rs")
    subprocess.run(["cargo", "build", "--locked", "--offline", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "1"}, check=True)
    run(work, root / "target/debug/parent")
    require(digest((work / "ExtractedHeader.lean").read_text()) == PARSER["TRANSLATION"],
            "Review changed header translation")
    return root / "target/debug/header-step"


def observe(work, root, parallel, workers=2):
    binary = work / ("grouped" if parallel else "serial")
    args = []
    if parallel:
        deps = root / "parser/target/debug/deps"
        lib, = deps.glob("librayon-*.rlib")
        args = ["--cfg", 'feature="parallel-headers"', "-L", f"dependency={deps}", "--extern", f"rayon={lib}"]
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", *args, "-o", str(binary))
    return subprocess.run([binary], cwd=work, text=True, check=True, stdout=subprocess.PIPE,
                          env={**os.environ, "RAYON_NUM_THREADS": str(workers)}).stdout


CHANGES = (
    ("Time", "fields.timestamp <= parent_time", "fields.timestamp < parent_time",
     "time ≤ prev", "time < prev"),
    ("Limit", "fields.timestamp >= TIMESTAMP_LIMIT", "fields.timestamp > TIMESTAMP_LIMIT",
     "time ≥ timeLimit", "time > timeLimit"),
    ("Value", "!= Some(required)", "== Some(required)", "value ≠ required", "value = required"),
    ("Tie", "total_work <= best_work", "total_work < best_work", "total ≤ best", "total < best"),
    ("Saved", "self.add(header, now, false)", "self.add(header, now, true)",
     "saved : Bool := false", "saved : Bool := true"),
    ("Window", "headers.iter().take(8)", "headers.iter().take(4)",
     "batchLimit : Nat := 8", "batchLimit : Nat := 4"),
    ("Workers", "current_num_threads() < 2", "current_num_threads() < 3", "workers < 2", "workers < 3"),
    ("Run", "run.len() < 2", "run.len() < 3",
     "shortRun (count : Nat) := count < 2", "shortRun (count : Nat) := count < 3"),
)
REJECT = (
    ("Number", "parent_number.checked_add(1)", "parent_number.checked_add(2)"),
    ("Parent", "self.headers.get(&fields.parent_hash)", "self.headers.get(&fields.hash)"),
    ("Bytes", "rlp: header.to_vec()", "rlp: Vec::new()"),
    ("Clock", "if time > now.saturating_add", "if time >= now.saturating_add"),
    ("Carry", "carry = c1 || c2", "carry = c1 && c2"),
    ("Amount", "work.checked_add(required)", "work.checked_add(work)"),
    ("Result", "self.admit(header, total, now)?", "self.admit(header, total, 0)?"),
    ("Repeat", "headers[..run.len()]", "headers[..0]"),
    ("Loop", "while added.len() < headers.len()", "while added.len() + 1 < headers.len()"),
    ("Pair", "run.into_iter().zip(checked)", "run.into_iter().rev().zip(checked)"),
    ("Ordered", "suffix.into_iter().rev()", "suffix.into_iter()"),
)


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review the changed header transition")
    stage(work, parts)
    translate = extractor(work)
    run(work, translate)
    lean = (work / "ExtractedStep.lean").read_text()
    require(digest(lean) == TRANSLATION, "Review translated decisions")
    observed = observe(work, work, True)
    require(digest(observed) == OBSERVED, "Review changed execution results")
    (work / "ObservedStep.lean").write_text(observed)
    single = subprocess.run([work / "grouped"], cwd=work, text=True, check=True, stdout=subprocess.PIPE,
                            env={**os.environ, "RAYON_NUM_THREADS": "1"}).stdout
    serial = observe(work, work, False)
    require(single == serial, "One-worker fallback differs from serial")
    require(serial.partition("def calls")[0] == observed.partition("def calls")[0] and serial != observed,
            "Review serial/grouped execution results or missing grouped calls")
    print("Matched 50 sequences and 12 raw cases with serial, one- and two-worker clients.", flush=True)

    def variant(label, original, replacement):
        sub = work / label
        stage(sub, {**parts, "chain.rs": alter(parts["chain.rs"], original, replacement)})
        return sub

    for label, original, replacement, before, after in CHANGES:
        sub = variant(label, original, replacement)
        run(sub, translate)
        require((sub / "ExtractedStep.lean").read_text() == alter(lean, before, after),
                f"Unexpected {label} translation")
        other = observe(sub, work, True)
        require(other != observed, f"Compiled header transition missed {label}")
        (sub / "ObservedStep.lean").write_text(other)
        print(f"Detected {label} through translation and execution.", flush=True)
    for label, original, replacement in REJECT:
        sub = variant(label, original, replacement)
        result = subprocess.run([translate], cwd=sub, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, check=False)
        require(result.returncode != 0 and "assertion" in result.stderr, f"Expected {label} rejection")
        print(f"Rejected changed {label} structure.", flush=True)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
