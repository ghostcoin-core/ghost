"""Compile the selected Rust coin-recovery routines and record their decisions."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "client/src/restore/coins.rs": "997fea45ab9bb7fb868ce3bf8a732960f78f129efef5625a00f9a123d86f84b2",
    "client/src/restore/history.rs": "ffb192de9a6061d5a219315f13a44066cce3d96a34c18617905609056ca67eb5",
    "client/src/restore/paths.rs": "0b4d56df8bae64a6101a985ca6c87d16cda2b9a79be4aaab362dcd926175cb62",
    "client/src/restore.rs": "e6665b97c3d48606b905a1b91a6632b1da6f4139c1c5ce54711b65b803c72a7f",
    "client/src/tree_state.rs": "328c54b0af7c455cbca3fa31725dd6859894affaaeeb7784b7ed0fae98eebb1a",
    "client/src/lookup.rs": "d0453fa2a9f775840b677320c331a2ab21ef2fdbada28b38e183753c14f80cdf",
    "client/src/header_sample.rs": "b2d0dd0bf94d5d18b45aa3d0582bf623727d79e20b1aaae306a7b244d75c3ced",
    "client/src/commit.rs": "c991cec46833ec008739aa9ff03dc1fed3eb96e994723f87ea95a7e12447bb6b",
    "client/src/note.rs": "e5be4dc7e84399933acaaa6e5a5306f3491e41c03d1a4aec3e9e6605ff24a98f",
    "proofs/src/hash.rs": "54f60c45a3afb8b2ff672b5933c4225afebcf75eccd33aaac06f14f45c61975a",
}
TYPES = "f55dd42893f323aa24e4d9a5d9f99155554d587a4da37253befd69d6fa185ece"
RANGE = "8dc46cc3661032dfbf3e72ab3366cd5a83a2c24bb89ab3b6754c605270ec4c3d"
OBSERVATIONS = "28b1421896dc4820b0961fc401edaf7eefce8ab2f2e85a9701b543d8c4c2d959"


def section(src, start, end):
    a = src.index(start)
    return src[a:src.index(end, a)]


def shared():
    # Reuse the actual data recovery range proofs. Only the alias for
    # the log entries is needed from the data-specific status module.
    def source(name):
        return (HERE.parent / "datareturn" / (name + ".lean")).read_text()

    alias = section(source("RecoveredStatus"), "abbrev Spends ", "\n")
    parts = ["namespace Ghost.Recovery\n" + alias + "\nend Ghost.Recovery"]
    for file in ("RefreshRange", "RefreshHistory", "CheckedRange"):
        parts.append(section(source(file), "namespace Ghost.Recovery", "\n#print axioms").strip())
    return "\n\n".join(parts) + "\n"


def receipt_types():
    return section((ROOT / "client/src/receipts.rs").read_text(),
                   "/// A leaf appended to the coin tree", "/// Why receipts, leaves or markers")


def pinned():
    files = {}
    for file, expected in PINS.items():
        data = (ROOT / file).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise SystemExit(f"Review coin recovery mapping for {file}")
        files[file] = data.decode()
    if sha256(receipt_types().encode()).hexdigest() != TYPES or sha256(shared().encode()).hexdigest() != RANGE:
        raise SystemExit("Review the receipt types or the shared checked-range proof")
    return files


def extract(files):
    def rust(file):
        return files["client/src/" + file + ".rs"]

    def constant(src, key):
        return section(src, f"pub const {key}:", "\n")

    history = rust("restore/history")
    scan = rust("restore/coins")
    restore = rust("restore")
    state = rust("tree_state")
    chain = rust("header_sample")
    note = rust("note")
    lookup = rust("lookup")
    sections = {
        "DEPTH": constant(files["proofs/src/hash.rs"], "TREE_DEPTH"),
        "CAPACITY": constant(restore, "MAX_TREE_LEAVES"),
        "TAG": constant(rust("commit"), "COIN_V2"),
        "NO_POSITION": constant(lookup, "NO_POSITION"),
        "TREE_POSITIONS": constant(lookup, "TREE_POSITIONS"),
        "NETWORK": section(chain, "/// The network the caller selected", "\n/// A tail checked"),
        "TIP": section(chain, "    pub(crate) fn checked_tip(", "    pub fn tip_hash("),
        "ROOT_CHOICE": state[state.index("pub const SETTLE_DEPTH:"):],
        "GLOBAL": section(lookup, "pub fn global_position(", "\n/// A position or"),
        "INSERT_ERROR": section(lookup, "/// Why an insert", "\nimpl fmt::Display for InsertError"),
        "MARKER_LEAF": section(lookup, "/// One used position of the coin marker-set",
                               "    /// The 74 bytes") + "}",
        "MARKERS": section(lookup, "/// The coin spent-marker set tree rebuilt",
                           "    /// The root of the set.") + "}",
        "PATHS": section(rust("restore/paths"), "type Hash =", "\n/// A coin tree frontier"),
        "HISTORY": section(history, "// Positions start", "\n#[cfg(test)]"),
        "LEAF_TYPES": section(restore, "/// One filled position", "\n/// The key's current coin."),
        "ROOT_KIND": section(restore, "/// Which root of a header", "\n/// Why the canonical trees"),
        "OPEN": section(restore, "fn open_coin_note(", "\n// ------"),
        "UNPAD": note[note.index("pub fn unpad_reveal_note("):].split("\n}", 1)[0] + "\n}",
        "RECORDS": receipt_types(),
        "ERROR": section(scan, "/// Why the supplied history", "\nimpl fmt::Display for CoinHistoryError"),
        "SCAN": scan[scan.index("/// State of an authenticated coin"):],
    }
    driver = (HERE / "driver.rs").read_text()
    for label, body in sections.items():
        token = f"// {label}\n"
        if driver.count(token) != 1:
            raise SystemExit(f"Missing insertion point for {label}")
        driver = driver.replace(token, body + "\n")
    return driver


def observe(work, name, source):
    (work / f"{name}.rs").write_text(source)
    subprocess.run(["rustc", "--edition=2024", "-Dwarnings", f"{name}.rs", "-o", name],
                   cwd=work, check=True)
    return subprocess.run([work / name], cwd=work, check=True, stdout=subprocess.PIPE).stdout


def project(work):
    source = extract(pinned())
    work.mkdir()
    (work / "CoinLinks.lean").write_text(shared())
    output = observe(work, "observe", source)
    if sha256(output).hexdigest() != OBSERVATIONS:
        raise SystemExit("Review the projected history, refresh, rollover or root choices")
    (work / "CoinObserved.lean").write_bytes(output)

    # Change only the extracted copy. Every variant must still compile
    # and complete the harness, but produce a different decision trace.
    changes = (
        ("commit_value", "if *v != coin.amount.to_bytes()", "if false && *v != coin.amount.to_bytes()"),
        ("duplicates", "self.conflict |= coins[index]", "self.conflict |= false && coins[index]"),
        ("parent_link", "|| link.parent_hash != parent", "|| false && link.parent_hash != parent"),
        ("public_root", "if self.paths.root() != block.root", "if false && self.paths.root() != block.root"),
        ("root_age", "header.height >= leaf_block.height", "header.height > leaf_block.height"),
    )
    for name, before, after in changes:
        if source.count(before) != 1:
            raise SystemExit(f"Review the {name} control")
        if observe(work, name, source.replace(before, after)) == output:
            raise SystemExit(f"Missed the {name} control")
        print(f"Detected the {name} change in the compiled projection.")


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
