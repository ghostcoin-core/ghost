"""Read and instrument the client lookup cache in an isolated work directory."""

from hashlib import sha256
from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"
LOOKUP = "d0453fa2a9f775840b677320c331a2ab21ef2fdbada28b38e183753c14f80cdf"
MARKERS = "6edc16fb185cdc3c101d9cfe1254874a1256333f03896908d02550b6fbb4a51f"
PROGRAM = "c7c33a434ffbba85e859ad300ba8bf8f0012bc4401adf770f480735d0c5d8eb8"
CASES = "1cd718695393341a4b3b6b9e85f7884ee33647822714dab145fa94628f05ffe3"


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def digest(text):
    return sha256(text.encode()).hexdigest()


def source():
    lookup = (CLIENT / "lookup.rs").read_text()
    markers = (CLIENT / "lookup/data_markers.rs").read_text()
    require(digest(lookup) == LOOKUP and digest(markers) == MARKERS,
            "Review cache access, lookup and marker update paths")
    start = lookup.index("#[derive(Debug)]\nstruct MerkleCache {")
    end = lookup.index("\n#[cfg(test)]", start)
    depth, = (line for line in lookup.splitlines() if line.startswith("pub const TREE_DEPTH:"))
    return depth + "\n" + lookup[start:end]


def extractor(work):
    base = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))
    lock = base["build_extractor_lockfile"]().replace("codeproofs-extract-rust", "cache-cut")
    stage = work / "parser"
    (stage / "src").mkdir(parents=True)
    (stage / "Cargo.lock").write_text(lock)
    (stage / "Cargo.toml").write_text(
        '[package]\nname = "cache-cut"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", stage / "src/main.rs")
    subprocess.run(["cargo", "build", "--locked", "--quiet", "--target-dir", str(stage / "target")],
                   cwd=stage, env={**os.environ, "CARGO_BUILD_JOBS": "1"}, check=True)
    return stage / "target/debug/cache-cut"


def run(work, *args):
    return subprocess.run(args, cwd=work, text=True, check=True, stdout=subprocess.PIPE).stdout

def instrument(source):
    loop = "for row in &mut self.levels {"
    require(source.count(loop) == 1, "Expected one cache update loop")
    return source.replace(loop, loop + "\n            VISITS.set(VISITS.get() + 1);")


def observe(work, src):
    (work / "instrumented.rs").write_text(instrument(src))
    shutil.copyfile(HERE / "driver.rs", work / "main.rs")
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    return run(work, work / "observe")


def project(work):
    src = source()
    work.mkdir()
    (work / "cache.rs").write_text(src)
    translate = extractor(work)
    program = run(work, translate, "cache.rs")
    require(digest(program) == PROGRAM, "Review changed cache translation")
    (work / "ExtractedCache.lean").write_text(program)
    probes = observe(work, src)
    require(digest(probes) == CASES, "Review changed cache observations")
    (work / "ObservedCache.lean").write_text(probes)
    print("Checked the production loop and 14 compiled occupancy traces.")

    # These variants must still compile and run. Each changes the translated
    # decision and observed row visits. The kernel checks the variants separately.
    for label, old, new in (
        ("Width", "if same_width", "if !same_width"),
        ("Low", "previous.is_none()", "previous.is_some()"),
        ("Edge", "edge.is_none()", "edge.is_some()"),
    ):
        require(src.count(old) == 1, f"Missing {label} control")
        altered = src.replace(old, new)
        subdir = work / label
        subdir.mkdir()
        (subdir / "cache.rs").write_text(altered)
        variant = run(subdir, translate, "cache.rs")
        require(variant != program, f"AST missed {label} control")
        require(observe(subdir, altered) != probes, f"Compiled run missed {label} control")
        (work / f"Bad{label}.lean").write_text(variant)
        print(f"Detected altered {label} decision through both paths.")

    # Copying rows in the other order looks identical without concurrent
    # readers. Require a source rejection and use the interleaving in CacheReplay.
    clone = src.replace("self.levels.iter().rev()", "self.levels.iter()").replace("levels.reverse();", "")
    (work / "BottomUp.rs").write_text(clone)
    result = subprocess.run([translate, "BottomUp.rs"], cwd=work, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    require(result.returncode != 0 and "assertion" in result.stderr and "levels" in result.stderr,
            "Expected clone order rejection")
    print("Rejected bottom-up copying.")


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
