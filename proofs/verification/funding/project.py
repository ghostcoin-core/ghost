"""Stage the client payment paths, translate the selected Rust, and run offline observations."""

from hashlib import sha256
from pathlib import Path
import os
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"
SOURCE = "f2d9224bd48689d79a0a6a5d6bd1ce129872d79f1683c1b26071f2c28dd1b1b6"
PROGRAM = "9ebd91145744bdc88f1776cf41033103e73327966d7c5313a61be6005921d67c"
CASES = "8096a4c58b00ba03290cba2aa7b505ebc16204d25be77e8201a908ec65de6134"


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def digest(text):
    return sha256(text.encode()).hexdigest()


def section(source, start, stop):
    lo = source.index(start)
    return source[lo:source.index(stop, lo)]


def const(src, *names):
    return "".join(next(line for line in src.splitlines(True) if f"const {name}:" in line)
                   for name in names)


def source():
    def read(name):
        return (CLIENT / (name + ".rs")).read_text()

    account, coin, data, backup = map(read, ("account", "coin", "data", "data/backup"))
    commit, note = read("commit"), read("note")
    # Only the two public wire widths are needed from the external scheme.
    widths = re.search(r"assert!\(RESCUE_PUBLIC_KEY_BYTES == (\d+) && SLH_DSA_SIGNATURE_BYTES == (\d+)\);",
                       account)
    ml_width = int(re.search(r"const PUBLIC_KEY_BYTES: usize = (\d+);", account)[1])
    sizes = (
        f"pub const PUBLIC_KEY_BYTES: usize = {int(widths[1]) - ml_width};\n"
        f"pub const SIGNATURE_BYTES: usize = {widths[2]};\n"
    )
    return {
        "funding.rs": read("funding"),
        "data_funding.rs": read("data/funding"),
        "data.rs": section(data, "pub struct PreparedDataCommit {", "/// Prepare one commitment"),
        "data_error.rs": section(backup, "/// A failed local backup", "impl fmt::Display"),
        "open.rs": section(backup, "impl PreparedDataCommit {", "    /// Check the saved key") + "}\n",
        "data_backup.rs": "impl PreparedDataCommit {\n"
                          + section(backup, "    pub fn checked_funding_from_reader(", "\n}\n\n#[cfg(test)]") + "\n}\n",
        "coin.rs": section(coin, "pub const COIN_COMMIT_ENTRY:", "/// Why a new coin")
                   + section(coin, "pub struct PreparedCoinCommit {", "/// Make a new bearer")
                   + section(coin, "impl PreparedCoinCommit {", "#[cfg(test)]"),
        "draft.rs": section(coin, "pub fn prepare_coin_commit", "impl PreparedCoinCommit {"),
        "amount.rs": const(commit, "SALT_BYTES", "V_MAX", "DATA_RESERVE_WEI", "SALTED_COMMIT_FORMAT_VERSION")
                     + const(read("lookup"), "LOOKUP_TAG_BYTES")
                     + section(note, "pub const NOTE_V2_PLAINTEXT_BYTES:", "/// Length of the note slot")
                     + section(commit, "pub const SALTED_COMMIT_DATA_BYTES:", "// Read only the encrypted note")
                     + section(commit, "/// Why a commit cannot be built.", "impl fmt::Display")
                     + section(commit, "/// An amount in wei", "    /// The amount as 32") + "}\n",
        "sizes.rs": sizes,
        "account.rs": section(account, "pub const ACCOUNT_TX_TYPE", "/// Bytes of the SHAKE256")
                      + section(account, "const _: () = assert!(RESCUE_PUBLIC", "/// The ML-DSA context")
                      + section(account, "pub const SIG_BYTE_GAS", "/// The scheme ID an address")
                      + section(account, "/// One entry of an EIP-2930", "/// A signed account transaction.")
                      + section(account, "/// Why an envelope was refused", "/// ML-DSA-44 verification of")
                      + section(account, "mod rlp {", "\n#[cfg(test)]"),
    }


def source_digest(parts):
    return digest("".join(f"{name}\0{value}\0" for name, value in sorted(parts.items())))


def stage(work, parts):
    work.mkdir()
    for name, text in parts.items():
        (work / name).write_text(text)
    shutil.copyfile(HERE / "driver.rs", work / "main.rs")


def extractor(work):
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "funding-projection"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "funding-projection"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "1"}, check=True)
    return root / "target/debug/funding-projection"


def run(work, *args):
    return subprocess.run(args, cwd=work, text=True, check=True, stdout=subprocess.PIPE).stdout


def observe(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    return run(work, work / "observe")


# Each modified branch must compile, produce different observations and
# change exactly the indicated fragment of the generated Lean definition.
CHANGES = (
    ("Byte", "funding", "if b == 0 { 4 }", "if b == 0 { 5 }", "then 4 else 16", "then 5 else 16"),
    ("Fee", "funding", "terms.max_priority_fee_per_gas > terms.max_fee_per_gas",
     "terms.max_priority_fee_per_gas >= terms.max_fee_per_gas", "t.tip > t.fee", "t.tip ≥ t.fee"),
    ("Limit", "funding", "debit <= terms.debit_limit", "debit < terms.debit_limit",
     "debit ≤ t.limit", "debit < t.limit"),
    ("Envelope", "funding", "envelope.len() > MAX_ENVELOPE", "envelope.len() >= MAX_ENVELOPE",
     "size > maxEnvelope", "size ≥ maxEnvelope"),
    ("Fields", "funding", "|| signed.tx != self.tx", "&& signed.tx != self.tx",
     "((s.sender ≠ r.terms.sender) ∨ (s.scheme ≠ r.terms.scheme)) ∨ (s.tx ≠ r.tx)",
     "(s.sender ≠ r.terms.sender) ∨ ((s.scheme ≠ r.terms.scheme) ∧ (s.tx ≠ r.tx))"),
    ("Rescue", "funding", "VERIFY_GAS_SLH_DSA: u64 = 12_000", "VERIFY_GAS_SLH_DSA: u64 = 12_001",
     "some 159232", "some 159233"),
    ("Content", "data_backup", "note.content_fingerprint != content.fingerprint()",
     "note.content_fingerprint == content.fingerprint()", "expected ≠ actual", "expected = actual"),
)


def alter(text, old, new):
    require(text.count(old) == 1, f"Missing unique source pattern {old}")
    return text.replace(old, new)


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review changed account funding source")
    stage(work, parts)
    translate = extractor(work)
    program = run(work, translate)
    require(digest(program) == PROGRAM, "Review changed translation")
    (work / "ExtractedFunding.lean").write_text(program)
    probes = observe(work)
    require(digest(probes) == CASES, "Review changed payment observations")
    (work / "ObservedFunding.lean").write_text(probes)
    print("Checked native account payments and 116 compiled observations.", flush=True)

    for label, name, old, new, before, after in CHANGES:
        changed = name + ".rs"
        sub = work / label
        stage(sub, {**parts, changed: alter(parts[changed], old, new)})
        variant = run(sub, translate)
        require(variant == alter(program, before, after), f"Unexpected {label} translation")
        observed = observe(sub)
        require(observed != probes, f"Compilation missed {label}")
        (sub / "ObservedFunding.lean").write_text(observed)
        (sub / "ExtractedFunding.lean").write_text(variant)
        print(f"Detected {label} in both paths.", flush=True)

    for label, name, old, new in (
        ("Arithmetic", "funding", "value.checked_add(cost)", "value.checked_sub(cost)"),
        ("Domain", "funding", "self.tx.chain_id, self.genesis_hash()", "0, self.genesis_hash()"),
        ("Recipient", "data_funding", "            DATA_COMMIT_ENTRY,", "            [0; 20],"),
        ("Copy", "data_backup", "file.as_bytes() == content.as_bytes()", "true"),
    ):
        changed = name + ".rs"
        sub = work / label
        stage(sub, {**parts, changed: alter(parts[changed], old, new)})
        result = subprocess.run([translate], cwd=sub, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, check=False)
        require(result.returncode != 0 and "assertion" in result.stderr, f"Expected {label} rejection")
        print(f"Rejected changed {label} structure.", flush=True)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
