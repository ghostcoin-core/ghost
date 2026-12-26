"""Project the native frontier, opening slices and saved-path resume decisions."""

from hashlib import sha256
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def digest(text):
    return sha256(text.encode()).hexdigest()


def section(src, start, end):
    a = src.index(start)
    return src[a:src.index(end, a)]


def line(src, start):
    return section(src, start, "\n")


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def shared():
    def lean(name):
        return (HERE.parent / f"{name}.lean").read_text()

    # Use the same arbitrary digest and existing mathematical layers as
    # CanonicalTrees. No storage, address or binding premises are needed.
    front = "Ghost.Opening.Frontier"
    parts = [
        "namespace Ghost.Opening",
        line(lean("Conservation"), "abbrev Word :="),
        section(lean("Opening"), "abbrev Digest", "def word ("),
        section(lean("Leaf"), "def vector", "def digit "),
        line(lean("NodeWire"), "def nodeEmpty :"),
        section(lean("FrontStep"), "namespace Frontier", "structure Tree"),
        line(lean("FrontPath"), "def adjacent ("),
        "end Frontier\nend Ghost.Opening",
        lean("FrontInvariant").split("\n", 1)[1],
        lean("FrontRoot").split("\n", 1)[1],
        f"namespace {front}",
        section(lean("FrontMachine"), "def pushLoop", "-- Two loads"),
        f"end {front}",
    ]
    for name in ("pushLoopMatches", "rootLoopMatches", "atMostDepth", "exitsFull"):
        parts.append(f"#print axioms {front}.{name}")
    return "\n\n".join(parts) + "\n"


def source():
    client, proofs = ROOT / "client/src", ROOT / "proofs/src"
    require("TREE_DEPTH," in section((proofs / "lib.rs").read_text(), "pub use hash::{", "};")
            and "TREE_DEPTH," in section((client / "reveal.rs").read_text(), "pub use ghost_proofs::{", "};"),
            "Review TREE_DEPTH re-exports")
    restore = (client / "restore.rs").read_text()
    require("use crate::reveal::{OwnedCoin, TREE_DEPTH};" in restore, "Review restore depth")
    constants = [line((proofs / "hash.rs").read_text(), "pub const TREE_DEPTH:"),
                 line(restore, "pub const MAX_TREE_LEAVES:")]
    native = section((client / "restore/paths.rs").read_text(), "use ghost_proofs::", "#[cfg(test)]")
    return {"limits.rs": "\n".join(constants) + "\n", "native.rs": native, "EdgeShared.lean": shared()}


def source_digest(parts):
    return digest("".join(f"{name}\0{text}\0" for name, text in sorted(parts.items())))


def run(work, *args):
    return subprocess.run(args, cwd=work, text=True, check=True, stdout=subprocess.PIPE).stdout


def extractor(work):
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "stream-paths"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "stream-paths"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "2"}, check=True)
    return root / "target/debug/stream-paths"


controls = runpy.run_path(str(HERE / "controls.py"))
CHANGES = controls["CHANGES"]
SOURCE = "bbfd8c0e38ff6d02edc63c0e994d4e6d3872114ca94b927225a233f66acfa1ba"
PINS = {
    "ExtractedStream.lean": "19e4c5db1f0d0ac3d3091d6ee1a2615504d09b52ab3dae17302eac6160cd3af9",
    "ObservedStream.lean": "ca76527044313b60bb9752c3d31607759d85ad781e0e47bdf6b6978c8048e133",
}


def pinned(work, name):
    text = (work / name).read_text()
    require(digest(text) == PINS[name], f"Review changed stream output {name}")
    return text


def checked_source():
    parts = source()
    require(source_digest(parts) == SOURCE, "Review changed stream implementation, limits or shared results")
    return parts


def stage(work, parts):
    work.mkdir()
    for name, text in parts.items():
        (work / name).write_text(text)
    shutil.copyfile(HERE / "driver.rs", work / "main.rs")


def compile_driver(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "-C", "opt-level=1", "main.rs", "-o", "observe")


def changed(text, old, new, count=1):
    require(text.count(old) == count, f"Review occurrence of {old!r}")
    return text.replace(old, new)


def variants(work, parts, tool=None):
    baseline = pinned(work, "ExtractedStream.lean")
    observed = pinned(work, "ObservedStream.lean")
    native = parts["native.rs"]
    for label, before, after, *rules in (*CHANGES, *controls["RESIDUAL"]):
        sub = work / label
        altered = changed(native, before, after, 2 if label in ("HighSlot", "Reset") else 1)
        sources = {"limits.rs": parts["limits.rs"], "native.rs": altered}
        if tool:
            stage(sub, sources)
            run(sub, tool)
        for name, text in sources.items():
            require((sub / name).read_text() == text, f"Changed {label} source in {name}")
        require(source_digest({**parts, **sources}) != SOURCE, f"Missed {label} source change")
        expected = changed(baseline, rules[0], rules[1]) if rules else baseline
        require((sub / "ExtractedStream.lean").read_text() == expected, f"Review {label} projection")
        if label in controls["COMPILED"]:
            if tool:
                compile_driver(sub)
                (sub / "join.txt").write_text(run(sub, sub / "observe", "join"))
            require((sub / "main.rs").read_bytes() == (HERE / "driver.rs").read_bytes(), "Changed driver")
            sample = (sub / "join.txt").read_text()
            require(sample.startswith("theorem nativeJoin ") and sample not in observed,
                    f"Missed compiled {label} change")


def project(work):
    parts = checked_source()
    stage(work, parts)
    tool = extractor(work)
    run(work, tool)
    compile_driver(work)
    (work / "ObservedStream.lean").write_text(run(work, work / "observe"))
    variants(work, parts, tool)
    print("Projected native joins, stream operations and resume decisions. "
          "Checked 390 batches and 517 resumed suffixes against explicit tree layers, "
          "plus refusals, cache hits and the compressed last frontier.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: project.py WORK")
    project(Path(sys.argv[1]).resolve())
