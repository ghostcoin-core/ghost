"""Extract the Rust confirmation gates and run their offline cases."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CLIENT = ROOT / "client/src"
BEST = "8494187281584038eaf379b362885e08aa76086b7d12566819223f9d2ce7d0b6"
COMMON = "6a8881869c8d750f56ad500350bffcd1afa834991fd0da80346832d52d63262c"
DECODER = "17b2c354ddc87d2d9d57d0d12ae3c30c502b4b8d6de368bfff5d5b23297b6e14"
OBSERVED = "188ee49169ff7333c936b78afcd3a2c13486d00aca4873db99cbdf12064482ac"


def section(source, start, end):
    first = source.index(start)
    return source[first:source.index(end, first)]


def item(source, start):
    end = "\n" + start[:len(start)-len(start.lstrip())] + "}"
    return section(source, start, end) + end


def digest(source):
    return sha256(source.encode()).hexdigest()


def shared():
    parts = ["import Std"]
    for name in ("ActivePath", "BranchWalk", "CommonBranch", "Selection", "WorkChoice",
                 "ConfirmationCount", "ReceiptDepth"):
        s = (HERE.parent / "best" / (name + ".lean")).read_text()
        parts.append(section(s, "namespace Ghost.Best", "end Ghost.Best") + "end Ghost.Best")
    return "\n\n".join(parts) + "\n"


def client(name):
    return (CLIENT / (name + ".rs")).read_text()


def inputs():
    def constant(source, name):
        return section(source, "pub const " + name + ":", ";") + ";"

    def address(source, name):
        return section(source, "pub const " + name + ":", "\n];") + "\n];"

    sample = client("header_sample")
    proven = sample[sample.index("impl ProvenChain {"):]
    held = client("header_chain")
    seal = client("seal")
    commit = client("commit")
    account = client("account")
    note = client("note")
    funds = client("funding")
    binding = (ROOT / "proofs/src/binding.rs").read_text()
    return {
        "confirmation.rs": client("confirmation"),
        "confirmation/reveal.rs": client("confirmation/reveal"),
        "LIMITS": section(client("confirmation"), "const MAX_ITEMS:", "fn borrow_list"),
        "OFFSETS": section(client("confirmation/reveal"), "const MARKER:", "impl Pair<'_>"),
        "PROTOCOL": "\n".join(section(binding, "pub const PROTOCOL_VERSION_" + version + ":", "\n")
                              for version in ("1", "2")),
        "SETTLE": constant(client("tree_state"), "SETTLE_DEPTH"),
        "PROOF": constant((ROOT / "proofs/src/stark.rs").read_text(), "PROOF_FIELD_BYTES"),
        "TAG_WIDTH": constant(client("lookup"), "LOOKUP_TAG_BYTES"),
        "NOTES": section(note, "pub const NOTE_V2_PLAINTEXT_BYTES:", "/// Length of the associated data")
                 + "\n" + item(note, "pub fn pad_reveal_note("),
        "SPEND": section(client("spend"), "const PROOF_START:", "/// Gas charged for"),
        "WIRE": section(client("data/wire"), "pub const DATA_REVEAL_TX_TYPE:", "/// Gas charged for"),
        "REVEAL_TYPE": constant(client("reveal"), "REVEAL_TX_TYPE"),
        "REVEAL_VERSION": section(client("reveal"), "pub const REVEAL_VERSION:", "\n"),
        "SIGNATURE_LIMITS": section(account, "const _: () = assert!(RESCUE_PUBLIC_KEY_BYTES", "\n"),
        "ACCOUNT_TYPE": constant(account, "ACCOUNT_TX_TYPE"),
        "ACCOUNT": section(account, "/// The fields of an account transaction", "\nimpl AccountTx {"),
        "MAXIMUM": section(commit, "pub const V_MAX:", "\n/// The optional rule"),
        "COIN_ENTRY": address(client("coin"), "COIN_COMMIT_ENTRY"),
        "DATA_ENTRY": address(client("data/funding"), "DATA_COMMIT_ENTRY"),
        "SALT": constant(commit, "SALT_BYTES"),
        "PAYLOAD": section(commit, "pub const SALTED_COMMIT_FORMAT_VERSION:", "/// The data of a salted commit"),
        "FUNDING": section(funds, "const MAX_ENVELOPE:", "\nimpl CommitFunding {"),
        "VERIFY": section(funds, "    /// The exact unsigned fields", "\n}"),
        "NETWORK": section(sample, "/// The network the caller selected", "/// Identifies a checked tip"),
        "SAMPLED": section(proven, "    pub fn expected_genesis_hash(", "    pub(crate) fn checked_tip(")
                   + section(proven, "    pub fn tip_height(", "    /// Build the verifier's data holding")
                   + item(proven, "    pub fn hash_at("),
        "HELD": item(held, "    pub fn header(&self, hash:") + "\n" + item(held, "    pub fn best_hash_at("),
        "HEADER": constant(seal, "HEADER_FIELDS") + "\n"
                  + section(seal, "/// The size rule of each field", "/// Why a seal is not valid.")
                  + section(seal, "/// Where each field's value sits", "fn keccak256(")
                  + item(seal, "pub(crate) fn execution_roots("),
    }


def decoder(source):
    return "\n".join((
        section(source, "/// The coin tree account, the address", "/// The root of an empty trie"),
        section(source, "const BLOOM_BYTES:", "impl CoinRecord {"),
        section(source, "pub(crate) fn read_receipt", "pub(crate) mod state;"),
        "pub(crate) mod rlp {",
        source[source.index("    pub struct Reader<'a>"):],
    ))


def common_digest(parts):
    return digest("\n".join(f"{tag}\n{text}" for tag, text in parts.items()))


def stage(parts, reader):
    template = (HERE / "driver.rs").read_text()
    for tag, text in {**parts, "RECEIPT": reader}.items():
        if tag.endswith(".rs"):
            continue
        marker = f"// {tag}\n"
        if template.count(marker) != 1:
            raise SystemExit(f"Review extraction of {tag}")
        template = template.replace(marker, text + "\n")
    return template


def pinned():
    parts = inputs()
    reader = decoder(client("receipts"))
    if common_digest(parts) != COMMON:
        raise SystemExit("Review the pinned confirmation modules and their selected Rust dependencies")
    if digest(reader) != DECODER:
        raise SystemExit("Review the selected receipt reader and log decoder")
    if digest(shared()) != BEST:
        raise SystemExit("Review the best-branch proof used by the confirmation bridge")
    return {name: source for name, source in parts.items() if name.endswith(".rs")} | {
        "main.rs": stage(parts, reader)
    }


def observe(work, files):
    work.mkdir()
    (work / "confirmation").mkdir()
    for name, source in files.items():
        (work / name).write_text(source)
    subprocess.run(["rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe"],
                   cwd=work, check=True)
    return subprocess.run([work / "observe"], cwd=work, check=True, stdout=subprocess.PIPE).stdout


def project(work):
    source = pinned()
    output = observe(work, source)
    if sha256(output).hexdigest() != OBSERVED:
        raise SystemExit("Review the compiled confirmation cases")
    (work / "ObservedConfirmation.lean").write_bytes(output)
    (work / "BranchLink.lean").write_text(shared())

    # Change only compiled copies, after checking all source digests.
    # A compiler error or a crash cannot qualify as a detected change.
    primary = "confirmation.rs"
    reveal = "confirmation/reveal.rs"
    changes = (
        ("position", primary, "receipt: outcomes[index]", "receipt: outcomes[(index + 1) % outcomes.len()]"),
        ("unique", primary, "if matches.next().is_some()", "if false && matches.next().is_some()"),
        ("log_count", primary, "count == 1", "count >= 1"),
        ("active", primary, "|| current.best_hash_at(height)", "|| false && current.best_hash_at(height)"),
        ("settle", primary, ">= SETTLE_DEPTH", "> SETTLE_DEPTH"),
        ("recipient", reveal, "|| recipient != bytes", "|| false && recipient != bytes"),
        ("coin_log", "main.rs", "Self::Reveal(bytes, marker) => (bytes, marker, true)",
         "Self::Reveal(bytes, marker) => (bytes, marker, false)"),
        ("purpose", reveal, "ADDRESS - 1], 1 | 2)", "ADDRESS - 1], 1 | 2 | 3)"),
    )
    for name, file, before, after in changes:
        if source[file].count(before) != 1:
            raise SystemExit(f"Review the {name} control")
        modified = source | {file: source[file].replace(before, after)}
        if observe(work / name, modified) == output:
            raise SystemExit(f"Missed the {name} change")
        print(f"Detected the {name} change in the compiled projection.")


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
