"""Stage the native receipt recovery path and run deterministic, offline correspondence checks."""

from hashlib import sha256
from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"
SOURCE = "5e26e39816f76f69adf3e35abf4cc11d62ea3da9e3618bbcfa73f09c87f9caef"
TRANSLATION = "521995c9ab99b96065b9fa985774be87f3664057a9ae1ca0e5a9970f174a7214"
OBSERVED = "0ca7a45a423519c092067ac24ff5dfec55ce46b50c8be3abc2d3ff7c24e3a37d"
RESIDUAL = "feffbf94aff2f6f2ed50c9c82a05893ca90b8b24138d51a85b50076e69be23f5"
DECISIONS = "2de49092738a8afcebd8edf8c598f8f5aaa7d044ba1679c6f0f0305b8a3336da"


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def digest(text):
    return sha256(text.encode()).hexdigest()


def shared():
    # Compile the complete note, report and range definitions and proofs.
    # Their imports for unrelated file encodings can be omitted.
    parts = []
    for name in ("RecoveredNote", "RecoveredStatus", "RefreshRange", "RefreshHistory", "CheckedRange"):
        text = (HERE.parent / "datareturn" / f"{name}.lean").read_text()
        head, body = text.split("\n", 1)
        require(head.startswith("import "), f"Review {name} parent")
        parts.append(body)
    return "".join(parts)


def source():
    def text(name):
        return (CLIENT / (name + ".rs")).read_text()

    def section(s, start, stop):
        a = s.index(start)
        return s[a:s.index(stop, a)]

    def const(s, key):
        return section(s, f"pub const {key}:", "\n") + "\n"

    receipts = text("receipts")
    lookup = text("lookup")
    restore = text("restore")
    note = text("note")
    chain = text("header_sample")
    commit = text("commit")
    return {
        "RecoveryLinks.lean": shared(),
        "api.rs": const((CLIENT.parents[1] / "proofs/src/hash.rs").read_text(), "TREE_DEPTH")
        + const(restore, "MAX_TREE_LEAVES") + const(commit, "DATA_V2") + const(commit, "SALT_BYTES")
        + "".join(const(note, c) for c in ("NOTE_V2_PLAINTEXT_BYTES", "CAPSULE_BYTES", "NOTE_PLAINTEXT_BYTES",
                                           "NOTE_NONCE_BYTES", "NOTE_TAG_BYTES", "NOTE_BYTES"))
        + section(restore, "/// One filled position", "/// Why a note that decrypted")
        + section(chain, "/// The network the caller selected", "/// A tail checked")
        + "impl ProvenChain {\n" + section(chain, "    pub(crate) fn checked_tip(", "    pub fn tip_hash(") + "}\n",
        "marker_api.rs": const(lookup, "TREE_DEPTH") + const(lookup, "NO_POSITION")
        + const(lookup, "POSITION_BYTES") + section(lookup, "fn be5(", "fn take<const")
        + section(lookup, "/// Why an insert", "impl std::error::Error for InsertError"),
        "markers.rs": section(text("lookup/data_markers"), "/// Why the client", "#[cfg(test)]"),
        "paths.rs": section(text("restore/paths"), "type Hash =", "/// A coin tree frontier"),
        "links.rs": section(text("restore/history"), "// Positions start", "#[cfg(test)]"),
        "data.rs": text("restore/data")[text("restore/data").index("/// Why the data tree"):],
        "once.rs": text("restore/data/history")[text("restore/data/history").index("/// Why the receipt history"):],
        "refresh.rs": text("restore/data/refresh")[text("restore/data/refresh").index("impl ProvenChain"):],
        "logs.rs": section(receipts, "/// The data tree account,", "/// Tag of the first topic of a commit")
        + section(receipts, "const BLOOM_BYTES:", "/// One coin tree record")
        + section(receipts, "/// Why receipts, leaves", "/// The receipts root of a block")
        + section(receipts, "fn checked_bytes", "/// [`check_block_receipts`] against")
        + section(receipts, "/// Decodes one receipt", "/// Reads a commit or reveal log")
        + section(receipts, "/// Fixed-size fields", "pub(crate) mod state;")
        + receipts[receipts.index("pub(crate) mod rlp {"):],
    }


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
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "data-recovery"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "data-recovery"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits", "visit-mut"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "1"}, check=True)
    return root / "target/debug/data-recovery"


def run(work, *args):
    return subprocess.run(args, cwd=work, text=True, check=True, stdout=subprocess.PIPE).stdout


def compile_driver(work):
    # Only the two RLP fixture writers require the test configuration.
    run(work, "rustc", "--edition=2024", "--cfg", "test", "-Dwarnings", "main.rs", "-o", "observe")
    output = run(work, work / "observe", "decisions")
    (work / "decisions.txt").write_text(output)
    return output


# Each expression change must alter just the corresponding Lean rule. The
# same mutation must produce an observable result in a compiled Rust run.
CHANGES = (
    ("Capacity", "marker_api", "(1 << 40) - 1", "(1 << 2) - 1", "2^40 - 1", "2^2 - 1"),
    ("Full", "markers", "last as u64 > NO_POSITION", "last as u64 != NO_POSITION",
     "last > capacity", "last ≠ capacity"),
    ("Pop", "markers", "self.markers.len() > keep", "self.markers.len() < keep", "size > keep", "size < keep"),
    ("Slot", "data", "*position as usize - 1", "*position as usize - 0", "p - 1", "p - 0"),
    ("Through", "refresh", "height <= tree_height", "height < tree_height", "height ≤ target", "height < target"),
    ("Selection", "refresh", "height == tree_height", "height < tree_height", "height = target", "height < target"),
    ("Restart", "refresh", "record.tree_index != 0", "record.tree_index == 0", "tree ≠ 0", "tree = 0"),
    ("Boundary", "refresh", "tree_height < self.from.height", "tree_height <= self.from.height",
     "height < base", "height ≤ base"),
    ("Reveal", "logs", "1 => DataPurpose::Reveal", "3 => DataPurpose::Reveal", "revealCode : Nat := 1",
     "revealCode : Nat := 3"),
    ("Revoke", "logs", "2 => DataPurpose::Revoke", "3 => DataPurpose::Revoke", "revokeCode : Nat := 2",
     "revokeCode : Nat := 3"),
    ("Spend", "logs", "bytes.len() == 1 + 20", "bytes.len() == 1 + 19", "1 + 20", "1 + 19"),
    ("Commit", "logs", "4 + 4 + 32 + NOTE_BYTES", "4 + 5 + 32 + NOTE_BYTES", "4 + 4 + 32", "4 + 5 + 32"),
)

# The rest of the Rust control flow remains fixed even when regenerating
# the source digest. Exercise the AST check independently of that digest.
REJECT = (
    ("WaitForRoot", "logs", "if &receipts_root(&bytes) != expected", "if &receipts_root(&bytes) == expected"),
    ("Failure", "logs", "if !succeeded", "if succeeded"),
    ("Record", "data", "position: item.position,", "position: 0,"),
    ("Tip", "data", "current.checked_tip() != self.tip", "current.checked_tip() == self.tip"),
    ("Conflict", "data", "if prior != record", "if prior == record"),
    ("Link", "links", "link.parent_hash != parent", "link.hash != parent"),
    ("Position", "markers", "self.positions.insert(marker, last)", "self.positions.insert(marker, low)"),
    ("Next", "markers", "self.next[low] = last", "self.next[low] = 0"),
    ("Erase", "markers", "self.positions.remove(&marker)", "self.positions.get(&marker)"),
    ("Purposes", "markers", "self.purposes.pop()", "self.purposes.last()"),
    ("Drop", "refresh", "self.spends.rewind(self.keep)", "self.spends.rewind(0)"),
    ("Keep", "refresh", "trial.keep = count", "trial.keep = 0"),
    ("Freeze", "refresh", "frozen = Some(scan.paths.take_paths())", "frozen = None"),
    ("Note", "refresh", "if through_selection && note_error.is_none()", "if note_error.is_none()"),
    ("MarkerRoot", "refresh", "trial.spends.root() != spent", "trial.spends.root() != expected"),
    ("CheckedTree", "refresh", "computed != root", "computed == root"),
)


def alter(text, original, replacement):
    require(text.count(original) == 1, f"Review occurrence of {original}")
    return text.replace(original, replacement)


def load(work, file):
    return (work / file).read_text()


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review changed native recovery or imported proofs")
    require({name: text.count("cfg(test") for name, text in parts.items() if "cfg(test" in text}
            == {"logs.rs": 2}, "Review conditional receipt fixtures")
    stage(work, parts)
    translate = extractor(work)
    run(work, translate)
    translated = load(work, "ExtractedData.lean")
    require(digest(translated) == TRANSLATION, "Review changed data rules")
    require(digest(load(work, "Residual.txt")) == RESIDUAL, "Review residual data syntax")
    baseline = compile_driver(work)
    require(digest(baseline) == DECISIONS, "Review compiled recovery decisions")
    observed = run(work, work / "observe")
    require(digest(observed) == OBSERVED, "Review changed recovery observations")
    (work / "ObservedData.lean").write_text(observed)
    print("Replayed native recovery with 54 receipt histories and six rollover cases.", flush=True)

    def variant(label, unit, original, replacement):
        name = unit + ".rs"
        sub = work / label
        stage(sub, {**parts, name: alter(parts[name], original, replacement)})
        run(sub, translate)
        return sub

    for label, unit, original, replacement, before, after in CHANGES:
        sub = variant(label, unit, original, replacement)
        require(load(sub, "ExtractedData.lean") == alter(translated, before, after),
                f"Unexpected {label} translation")
        require(digest(load(sub, "Residual.txt")) == RESIDUAL, f"Unexpected residual drift for {label}")
        require(compile_driver(sub) != baseline, f"Missing compiled {label} change")
        print(f"Detected altered {label} rule in Rust and Lean projection.", flush=True)
    for label, unit, original, replacement in REJECT:
        sub = variant(label, unit, original, replacement)
        require(load(sub, "ExtractedData.lean") == translated, f"Unexpected {label} rule change")
        require(digest(load(sub, "Residual.txt")) != RESIDUAL, f"Unnoticed {label} structure")
        print(f"Detected changed {label} syntax.", flush=True)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
