"""Stage the native restore planner and run deterministic, offline correspondence checks."""

from hashlib import sha256
from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"
SOURCE = "bb2c95ce7e7d4d5e6141455e78b89df16f86dd982abc08ede1aea0d13aeaf2a6"
PLAN = "7b13b1dd244bd436b7b6eea22ed2bef172d69efeab1e4990726a044b5f1c0269"
FOLLOW = "7251ea107ae78c18b7deb8b2c4264d52d4fc8be782ec21967e394304da85bbc6"
OBSERVED = "9357bd084bbb40eff532914f7113688583aea1c6795cac9abf4595d19491ad71"


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def digest(text):
    return sha256(text.encode()).hexdigest()


def source():
    def read(name):
        return (CLIENT / f"{name}.rs").read_text()

    note, lookup, commit = map(read, ("note", "lookup", "commit"))
    widths = note[note.index("pub const NOTE_V2_PLAINTEXT_BYTES:"):note.index("/// Length of the associated data:")]
    widths += "".join(line for text, starts in (
        (lookup, ("pub const LOOKUP_TAG_BYTES:", "pub type LookupTag =")),
        (commit, ("pub type TypeTag =", "pub const COIN_V2:")),
    ) for line in text.splitlines(True) if line.startswith(starts))
    return {"restore_requests.rs": read("restore_requests"), "widths.rs": widths}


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
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "restore-plan"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "restore-plan"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits", "visit-mut"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "1"}, check=True)
    return root / "target/debug/restore-plan"


def run(work, *args):
    return subprocess.run(args, cwd=work, text=True, check=True, stdout=subprocess.PIPE).stdout


def observe(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    return run(work, work / "observe")


UNITS = ("ExtractedPlan", "ExtractedFollow")
CHANGES = (
    ("Last", "next <= LAST_DOUBLING", "next < LAST_DOUBLING",
     "next ≤ lastDouble", "next < lastDouble"),
    ("Half", "while high - low > 1", "while high - low > 2",
     "hi - lo > 1", "hi - lo > 2"),
    ("Skip", "!excluded.contains", "excluded.contains",
     "(tag,h.position) ∉ xs", "(tag,h.position) ∈ xs"),
    ("Note", "contents.type_tag == COIN_V2 && contents.number == number",
     "contents.type_tag == COIN_V2 || contents.number == number",
     "c.coin = true ∧ c.number = n", "c.coin = true ∨ c.number = n"),
    ("Count", "max_sessions.max(1)", "max_sessions.max(2)", "max n 1", "max n 2"),
    ("Route", "Self::Overflow => Database::HintOverflow", "Self::Overflow => Database::LookupHints",
     ".overflow => .hintOverflow", ".overflow => .lookupHints"),
    ("Page", "CoinPage, position.map(|p| p / PAGE_LEAVES)", "CoinPage, position.map(|p| p / MINIPAGE_LEAVES)",
     ".coinPage ((position o).map (· / page))", ".coinPage ((position o).map (· / mini))"),
    ("Index", "LookupPage, index_position.map(|p| p / PAGE_LEAVES)",
     "LookupPage, index_position.map(|p| p / MINIPAGE_LEAVES)",
     ".lookupPage ((absentLow w o).map (· / page))", ".lookupPage ((absentLow w o).map (· / mini))"),
)
REJECT = (
    ("Reply", "&self.exchanges[slot].answer", "&self.exchanges[0].answer"),
    ("Fetch", "fetch(&Request { query, record })", "fetch(&Request { query, record: 0 })"),
    ("Position", "skipped.push((tag, position))", "skipped.push((tag, number))"),
    ("Rebuilt", "(expected.commitment == leaf)", "(expected.commitment != leaf)"),
    ("Lowest", ".min_by_key(|hint| hint.position)", ".max_by_key(|hint| hint.position)"),
    ("Absent", "matches!(probed, Probed::Nothing)", "matches!(probed, Probed::BeyondLimit)"),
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
    require(source_digest(parts) == SOURCE, "Review the changed restore planner")
    stage(work, parts)
    translate = extractor(work)
    run(work, translate)
    units = read_units(work)
    require([digest(units[name]) for name in UNITS] == [PLAN, FOLLOW], "Review translated restore plan")
    observed = observe(work)
    require(digest(observed) == OBSERVED, "Review changed restore observations")
    (work / "ObservedPlan.lean").write_text(observed)
    print("Checked 1026 contiguous histories, 32 session traces and 12 walks.", flush=True)

    def variant(label, original, replacement):
        sub = work / label
        name = "restore_requests.rs"
        stage(sub, {**parts, name: alter(parts[name], original, replacement)})
        return sub

    for label, original, replacement, before, after in CHANGES:
        sub = variant(label, original, replacement)
        run(sub, translate)
        require(read_units(sub) == changed(units, before, after), f"Unexpected {label} translation")
        other = observe(sub)
        require(other != observed, f"Compiled planner missed {label}")
        (sub / "ObservedPlan.lean").write_text(other)
        print(f"Detected {label} through translation and execution.", flush=True)
    for label, original, replacement in REJECT:
        sub = variant(label, original, replacement)
        result = subprocess.run([translate], cwd=sub, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, check=False)
        require(result.returncode != 0 and "assertion" in result.stderr, f"Expected {label} rejection")
        print(f"Rejected changed {label} structure.", flush=True)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
