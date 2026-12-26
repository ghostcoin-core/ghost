"""Stage CanonicalTrees, its native helpers and the shared frontier lemmas."""

from hashlib import sha256
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"
SOURCE = "346a3aecc406c98504716bec4314f32e9a3cc608763d89b6dd8415039357245d"
RESIDUAL = "2c17b07a6040598e69bacbecc59cfb38bb4d1172ca090776baf1846ac6a12e5f"
TRANSLATION = "79870f18a06d21b7f7187a70cea0989d8f0533b06163c63168319f3ac3d0813f"
OBSERVED = "3c790bf0760859dce250460e68296170e3754d9b018c8a3fd0d8e87c79d2afe3"
DECISIONS = "e8d72b90d830642d46e1566601b0371069c7adb65c5a20c8e864e81b17c931d8"


def section(src, start, end):
    a = src.index(start)
    return src[a:src.index(end, a)]


def line(src, start):
    return section(src, start, "\n") + "\n"


def shared():
    def lean(file):
        return (HERE.parent / (file + ".lean")).read_text()

    # The generic loop proofs use only the digest type, byte view, empty
    # label and tree depth. All digest values remain parameters.
    front = "Ghost.Opening.Frontier"
    loop = section(lean("FrontMachine"), "def pushLoop", "-- Two loads")
    cost = section(lean("FrontWork"), "def potential", "theorem releaseWork")
    marker = lean("coinrecovery/CoinMarkers")
    parts = [
        "namespace Ghost.Opening",
        line(lean("Conservation"), "abbrev Word :="),
        section(lean("Opening"), "abbrev Digest", "def word ("),
        section(lean("Leaf"), "def vector", "def digit "),
        line(lean("NodeWire"), "def nodeEmpty :"),
        line(lean("NodeWire"), "def nodeDepth :"),
        section(lean("FrontStep"), "namespace Frontier", "structure Tree"),
        "end Frontier\nend Ghost.Opening",
        lean("FrontInvariant").split("\n", 1)[1],
        lean("FrontRoot").split("\n", 1)[1],
        f"namespace {front}", loop, cost, f"end {front}",
        "namespace Ghost.CoinRecovery",
        line(marker, "abbrev Ledger :="),
        marker[marker.index("structure MarkerLeaf"):].replace(
            "#print axioms Ghost.CoinRecovery.spendIff\n#print axioms Ghost.CoinRecovery.spendThroughTip\n", ""),
    ]
    for key in ("pushLoopMatches", "rootLoopMatches", "atMostDepth", "exitsFull", "potentialBound",
                "paidCarry", "exactWork", "boundedWork"):
        parts.append(f"#print axioms {front}.{key}")
    return "\n\n".join(parts) + "\n"


def source():
    restore = (CLIENT / "restore.rs").read_text()
    lookup = (CLIENT / "lookup.rs").read_text()
    sample = (CLIENT / "header_sample.rs").read_text()
    constants = (CLIENT.parents[1] / "proofs/src/hash.rs").read_text()
    return {
        "TreeShared.lean": shared(),
        "canonical.rs": line(constants, "pub const TREE_DEPTH:") + line(sample, "pub const TAIL_HEADERS:")
        + section(restore, "/// The roots of one header that a keep-up", "#[cfg(test)]"),
        "index.rs": section(lookup, "/// Length of a lookup tag.", "/// `lookupTag_i`:")
        + section(lookup, "/// A position or [`NO_POSITION`]", "#[cfg(test)]")
        + section(lookup, "/// Why a witness is rejected.", "#[cfg(test)]"),
        "headers.rs": section(sample, "/// The network the caller selected", "/// Identifies a checked tip")
        + "impl ProvenChain {\n"
        + section(sample, "    pub fn expected_genesis_hash(", "    pub(crate) fn checked_tip(")
        + section(sample[sample.index("    pub(crate) fn checked_tip("):], "    pub fn tip_hash(",
                  "    /// Build the verifier's data holding context")
        + section(sample, "    /// The hash the proof links at", "    /// The height of `hash` among")
        + "}\n",
    }


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def digest(text):
    return sha256(text.encode()).hexdigest()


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
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "canonical-trees"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "canonical-trees"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits", "visit-mut"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "1"}, check=True)
    return root / "target/debug/canonical-trees"


def run(work, *args):
    return subprocess.run(args, cwd=work, text=True, check=True, stdout=subprocess.PIPE).stdout


def compile_driver(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    output = run(work, work / "observe", "decisions")
    (work / "decisions.txt").write_text(output)
    return output


# Each operator or literal is extracted from the altered syntax and the
# altered routine is compiled and observed separately on ordinary inputs.
CHANGES = (
    ("Depth", "canonical", "TREE_DEPTH: usize = 32", "TREE_DEPTH: usize = 31",
     "depth : Nat := 32", "depth : Nat := 31"),
    ("Capacity", "index", "TREE_POSITIONS: u64 = 1 << 32", "TREE_POSITIONS: u64 = 1 << 31",
     "2^32", "2^31"),
    ("Sentinel", "index", "(1 << 40) - 1", "(1 << 39) - 1", "2^40 - 1", "2^39 - 1"),
    ("Window", "canonical", "TAIL_HEADERS: u64 = 64", "TAIL_HEADERS: u64 = 65",
     "defaultWindow : Nat := 64", "defaultWindow : Nat := 65"),
    ("Rollover", "canonical", "self.count == TREE_POSITIONS", "self.count != TREE_POSITIONS",
     "n = capacity", "n ≠ capacity"),
    ("Tie", "canonical", "theirs <= ours", "theirs < ours", "other ≤ ours", "other < ours"),
    ("Checkpoint", "canonical", "self.checkpoint_height.max(to.", "self.checkpoint_height.min(to.",
     "max base (tip - size)", "min base (tip - size)"),
    ("Retained", "canonical", "height > checkpoint", "height >= checkpoint", "h > floor", "h ≥ floor"),
    ("Journal", "canonical", "!block.coin_leaves.is_empty() ||", "!block.coin_leaves.is_empty() &&",
     ") || decide", ") && decide"),
    ("Count", "canonical", "blocks.len() as u64 == to - ancestor", "blocks.len() as u64 != to - ancestor",
     "actual = expected", "actual ≠ expected"),
    ("Start", "canonical", "snapshot + 1..", "snapshot + 0..", "snapshot + 1", "snapshot + 0"),
    ("Later", "canonical", "answer.later_blocks.len() as u64 != expected",
     "answer.later_blocks.len() as u64 == expected", "got ≠ want", "got = want"),
    ("Reuse", "canonical", ".filter(|_| block.coin_leaves.is_empty())",
     ".filter(|_| !block.coin_leaves.is_empty())", "leaves = 0", "leaves ≠ 0"),
    ("Coin", "canonical", "!= roots.coin_tree_root", "== roots.coin_tree_root", "coin ≠ header", "coin = header"),
    ("Index", "canonical", "!= roots.coin_lookup_root", "== roots.coin_lookup_root", "index ≠ header", "index = header"),
    ("Marker", "canonical", "!= roots.coin_marker_root", "== roots.coin_marker_root",
     "marker ≠ header", "marker = header"),
)

# Untranslated syntax is checked separately, even after a source repin.
REJECT = (
    ("Tip", "canonical", "later.tip_hash() == checked.tip_hash", "later.tip_hash() != checked.tip_hash"),
    ("MarkerKey", "canonical", "self.marker == *marker", "self.marker != *marker"),
    ("LaterList", "canonical", "list.coin_markers.contains(bytes)", "list.data_markers.contains(bytes)"),
    ("EarlierRoot", "canonical", "found[i].or(matches[i])", "matches[i].or(found[i])"),
    ("Recent", "canonical", "saturating_sub(1024)", "saturating_sub(1023)"),
    ("Crossover", "canonical", "self.tree_index + 1", "self.tree_index + 2"),
    ("BothCounts", "canonical", "|| list.coin_markers.len()", "&& list.coin_markers.len()"),
    ("Offset", "canonical", "list.coin_start != self.coins.next_position()",
     "list.coin_start == self.coins.next_position()"),
    ("Save", "canonical", "index_len: self.index.len()", "index_len: self.markers.len()"),
    ("Undo", "canonical", "self.index.rewind(before.index_len)", "self.index.rewind(before.marker_len)"),
    ("FirstChange", "canonical", "disconnected.clone().find_map", "disconnected.clone().rev().find_map"),
    ("Reconnect", "canonical", "for old in self.disconnected.by_ref()", "for old in self.disconnected.by_ref().rev()"),
    ("Work", "canonical", "sum.checked_add(connected.work)", "sum.checked_add(1)"),
    ("Digest", "canonical", "!crate::lookup::check_lookup_digest(&block.list",
     "crate::lookup::check_lookup_digest(&block.list"),
    ("FirstRoot", "canonical", "let mut previous_coin_root = None", "let mut previous_coin_root = Some([0; 32])"),
    ("Advance", "canonical", "previous_coin_root = Some(roots.coin_tree_root)",
     "previous_coin_root = Some(roots.coin_lookup_root)"),
    ("Commit", "canonical", "extension.commit()", "drop(extension)"),
    ("Gone", "canonical", "self.blocks.drain(kept..)", "self.blocks.drain(..kept)"),
    ("Network", "canonical", "self.network = Some(proof.network())", "self.network = None"),
    ("Unlink", "index", "self.positions.remove(&leaf.value)", "self.positions.get(&leaf.value)"),
    ("Position", "index", "self.positions.insert(key, last)", "self.positions.insert(key, low)"),
    ("Predecessor", "headers", "height + 1 == first", "height == first"),
    ("Skip", "headers", "self.tail.works.iter().skip(skip)", "self.tail.works.iter().skip(0)"),
)


def alter(text, original, replacement):
    occurrences = 2 if original in ("height > checkpoint", "snapshot + 1..") else 1
    require(text.count(original) == occurrences, f"Review occurrence of {original}")
    return text.replace(original, replacement)


def load(work, file):
    return (work / file).read_text()


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review changed canonical tree code or shared results")
    stage(work, parts)
    translate = extractor(work)
    run(work, translate)
    translated = load(work, "ExtractedTree.lean")
    require(digest(translated) == TRANSLATION, "Review changed tree rules")
    require(digest(load(work, "Residual.txt")) == RESIDUAL, "Review residual tree syntax")
    baseline = compile_driver(work)
    require(digest(baseline) == DECISIONS, "Review compiled tree decisions")
    observed = run(work, work / "observe")
    require(digest(observed) == OBSERVED, "Review changed tree observations")
    (work / "ObservedTree.lean").write_text(observed)
    print("Replayed 42 follow and 22 keep-up cases, prefix checks and a rollover.", flush=True)

    def variant(label, unit, original, replacement):
        name = unit + ".rs"
        sub = work / label
        stage(sub, {**parts, name: alter(parts[name], original, replacement)})
        run(sub, translate)
        return sub

    for label, unit, original, replacement, before, after in CHANGES:
        sub = variant(label, unit, original, replacement)
        require(load(sub, "ExtractedTree.lean") == alter(translated, before, after),
                f"Unexpected {label} translation")
        require(digest(load(sub, "Residual.txt")) == RESIDUAL, f"Unexpected residual drift for {label}")
        require(compile_driver(sub) != baseline, f"Missing compiled {label} change")
        print(f"Detected altered {label} rule in Rust and Lean projection.", flush=True)
    for label, unit, original, replacement in REJECT:
        sub = variant(label, unit, original, replacement)
        require(load(sub, "ExtractedTree.lean") == translated, f"Unexpected {label} rule change")
        require(digest(load(sub, "Residual.txt")) != RESIDUAL, f"Unnoticed {label} structure")
        print(f"Detected changed {label} syntax.", flush=True)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
