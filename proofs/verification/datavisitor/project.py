"""Stage the data callback and compile the same sections used by recovery."""

from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RECOVERY = runpy.run_path(str(HERE.parent / "datarecovery/project.py"))
READER = runpy.run_path(str(HERE.parent / "receiptread/project.py"))
CONTROLS = runpy.run_path(str(HERE / "controls.py"))
CHANGES = CONTROLS["CHANGES"]
RESIDUAL = CONTROLS["RESIDUAL"]
digest, source_digest, require, alter = (RECOVERY[key] for key in ("digest", "source_digest", "require", "alter"))
PINS = {
    "ExtractedVisitor.lean": "7272a3a8e9e222c18d4aa54128af74ee2105da7fb10e81e8d2726d8ef6c8665d",
    "ObservedCall.lean": "9f03363e4978f155f138e9863e9a3c99aaf2b4c18a7a19121b5f1f72274db7bc",
    "ObservedHistory.lean": "2ece54125e622ee1165588197882d9c006a85a77296fd4db1789fdbe6d8c6126",
}
SOURCE = "36e1b5d7892614796bd457185b1dfdba255b6733fd551d0df2e9a59bdc2866cd"


def source():
    native = RECOVERY["source"]()
    reader = READER["source"]()
    require(source_digest(native) == RECOVERY["SOURCE"], "Review recovery projection")
    require(source_digest(reader) == READER["SOURCE"], "Review receipt projection")
    # Both parent checks must compile identical implementations of the
    # shared readers and field accessors.
    shared = native["logs.rs"]
    for start, stop in (
        ("fn checked_bytes", "/// Emit only"),
        ("pub(crate) fn read_receipt", "/// Fixed-size fields"),
        ("struct Fields<", "pub(crate) mod rlp {"),
        ("    pub struct Reader<", None),
    ):
        a = shared.index(start)
        b = shared.index(stop, a) if stop else len(shared)
        require(shared[a:b].strip() in reader["native.rs"], f"Parent mismatch at {start}")

    # Reuse the synthetic interned root labels, checked history builder
    # and exact output formatting from the two parent harnesses.
    support = (HERE.parent / "datarecovery/driver.rs").read_text()
    support = alter(support, "fn main() {", "#[allow(dead_code)]\nfn prior_cases() {")
    formatting = (HERE.parent / "receiptread/driver.rs").read_text()
    main = support + "\n" + formatting[formatting.index("fn bytes("):formatting.index("fn record(")]
    return {**native, "main.rs": main + (HERE / "driver.rs").read_text()}


def stage(work, parts):
    work.mkdir()
    for name, text in parts.items():
        (work / name).write_text(text)


def extractor(work):
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "data-visit"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "data-visit"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "2"}, check=True)
    return root / "target/debug/data-visit"


def run(work, *args):
    return subprocess.run(args, cwd=work, check=True, text=True, stdout=subprocess.PIPE).stdout


def compare(work, tool, *args):
    (work / "ExtractedVisitor.lean").write_text(run(work, tool))
    run(work, "rustc", "--edition=2024", "--cfg", "test", "-Dwarnings", "main.rs", "-o", "observe")
    run(work, work / "observe", *args)


def pinned(work, name):
    text = (work / name).read_text()
    require(digest(text) == PINS[name], f"Review changed {name}")
    return text


def changes(work, parts, tool=None):
    result = pinned(work, "ExtractedVisitor.lean")
    observed = pinned(work, "ObservedCall.lean")
    for label, before, after, original, replacement, _ in CHANGES:
        sub = work / label
        point = alter(parts["logs.rs"], before, after)
        sample = {**parts, "logs.rs": point}
        if tool:
            stage(sub, sample)
            compare(sub, tool, "calls")
        for name, text in sample.items():
            require((sub / name).read_text() == text, f"Changed {label} input {name}")
        require((sub / "ExtractedVisitor.lean").read_text() == alter(result, original, replacement),
                f"Review translated {label} change")
        require((sub / "ObservedCall.lean").read_text() != observed, f"Missing compiled {label} change")
    for label, file, before, after in RESIDUAL:
        sub = work / label
        sample = {**parts, file: alter(parts[file], before, after)}
        if tool:
            stage(sub, sample)
            (sub / "ExtractedVisitor.lean").write_text(run(sub, tool))
        require((sub / file).read_text() == sample[file], f"Review residual {label} source")
        require((sub / "ExtractedVisitor.lean").read_text() == result, f"Review residual {label} rule")
        require(source_digest(sample) != SOURCE, f"Uncaught residual {label} change")


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review receipt visitor or native fixtures")
    require({key: text.count("cfg(test") for key, text in parts.items() if "cfg(test" in text}
            == {"logs.rs": 2}, "Review test-only receipt helpers")
    stage(work, parts)
    tool = extractor(work)
    compare(work, tool)
    for name in PINS:
        pinned(work, name)
    print("Checked 17 native callback traces and 13 histories from the same receipt bytes.", flush=True)
    changes(work, parts, tool)
    print(f"Verified {len(CHANGES)} translated and compiled visitor edits and {len(RESIDUAL)} residual changes.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: project.py WORK")
    project(Path(sys.argv[1]).resolve())
