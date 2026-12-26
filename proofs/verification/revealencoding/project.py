"""Project the client's two pre-submission paths and replay them offline."""

from hashlib import sha256
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PIN = "d6f9d84d27426d05c6da4c9cf2d86fd4fc4b29bef86083365789cfe2e768a39f"
LOWERED = "a0c59add9dba3c73f4c430dce8bf258a1bbd9e1d1472756d84313bef6ebbbfcd"
OBSERVED = "bbe0f17b9b774adb4c3044cbd165a5ff74090f9304f09d4fe9f34d5d4116db73"


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def digest(source):
    return sha256(source.encode()).hexdigest()


def production():
    """Copy the selected items verbatim, sharing the identical wire constants."""
    client, proofs = ROOT / "client/src", ROOT / "proofs/src"
    coin = (client / "spend.rs").read_text()
    data = (client / "data/wire.rs").read_text()
    tracking = (client / "confirmation/reveal.rs").read_text()
    recovery = (client / "restore/coins.rs").read_text()
    found = (client / "restore/data.rs").read_text()
    release = (client / "data.rs").read_text()
    amount = (client / "commit.rs").read_text()
    binding = (proofs / "binding.rs").read_text()
    statement = (proofs / "reveal_v2.rs").read_text()
    header = (client / "header_sample.rs").read_text()
    fees = (client / "fees.rs").read_text()
    parts = []

    def constant(source, name):
        return next(line for line in source.splitlines() if f"const {name}:" in line)

    def item(source, start):
        end = "\n" + start[:len(start)-len(start.lstrip())] + "}"
        pos = source.index(start)
        return source[pos:source.index(end, pos)] + end

    def methods(owner, *groups):
        parts.append("impl " + owner + " {")
        for source, names in groups:
            for name in names.split():
                line = next(s for s in source.splitlines() if s.startswith("    ") and f" fn {name}(" in s)
                parts.append(item(source, line))
        parts.append("}")

    for src, names in (
        ((proofs / "stark.rs").read_text(), "PROOF_FIELD_BYTES"),
        ((client / "tree_state.rs").read_text(), "SETTLE_DEPTH"),
        ((client / "reveal.rs").read_text(), "REVEAL_TX_TYPE"),
        ((client / "lookup.rs").read_text(), "LOOKUP_TAG_BYTES"),
        ((client / "note.rs").read_text(), "NOTE_V2_PLAINTEXT_BYTES CAPSULE_BYTES NOTE_PLAINTEXT_BYTES "
                                         "NOTE_NONCE_BYTES NOTE_TAG_BYTES NOTE_BYTES"),
        (statement, "NOTE_V3_BYTES"), (binding, "REMAINDER_TAG_BYTES"),
        (coin, "PROOF_START NOTE_START COIN_REVEAL_BYTES"),
        (data, "DATA_REVEAL_TX_TYPE DATA_REVEAL_BYTES"),
    ):
        parts.extend(constant(src, name) for name in names.split())
    for name in ("PROOF_START", "NOTE_START"):
        require(constant(coin, name).removeprefix("pub(crate) ") == constant(data, name),
                f"Different coin and data {name}")
    for src, name in ((binding, "ChainParams"), (statement, "CoinRevealV2"),
                      ((proofs / "data.rs").read_text(), "DataReveal"),
                      (coin, "BuiltCoinReveal"), (release, "BuiltDataReveal"),
                      (tracking, "PendingReveal")):
        parts.append(item(src, f"pub struct {name} {{"))
    for src, decl in (
        (header, "pub(crate) struct CheckedTip {"),
        ((client / "tree_state.rs").read_text(), "pub struct HeaderRoot {"),
        (recovery, "pub enum CoinStatus {"),
        ((proofs / "data.rs").read_text(), "pub enum DataPurpose {"),
        (fees, "pub(crate) enum FeeError {"), (fees, "pub(crate) enum FeeClass {"),
    ):
        pos = src.index(decl)
        derive = src[:pos].splitlines()[-1]
        require(derive.startswith("#[derive("), f"Review {decl} traits")
        parts.append(item(src, derive + "\n" + decl))
    parts.append(item((client / "tree_state.rs").read_text(), "impl fmt::Debug for HeaderRoot {"))
    parts.append(item((client / "lookup/data_markers.rs").read_text(), "pub enum DataMarkerStatus {"))
    pos = amount.index("pub struct Amount(u128);")
    parts.append(amount[amount.rindex("#[derive(", 0, pos):amount.index("\n", pos)])
    header = header.split("impl ProvenChain {", 1)[1]
    parts.extend((item(coin, "impl From<FeeError> for CoinSpendError {"),
                  item(data, "impl From<FeeError> for DataError {")))
    methods("Amount", (amount, "wei to_bytes"))
    methods("ProvenChain", (header, "network checked_tip tip_hash tip_height"),
            (coin, "check_coin_reveal_fee"), (data, "data_fee"))
    methods("RecoveredCoin", (recovery, "coin status_at"), (coin, "settled"))
    methods("FoundData", (found, "commit chain_id root status_at"), (release, "require_unspent absence_at"))
    methods("BuiltCoinReveal", (coin, "statement proof encode_for"), (tracking, "encode_tracked"))
    methods("BuiltDataReveal", (data, "encode_for"),
            (tracking[tracking.index("impl BuiltDataReveal {"):], "encode_tracked"))
    methods("PendingReveal", (tracking, "track"))
    return "\n".join(parts) + "\n"


def run(work, *args):
    result = subprocess.run(args, cwd=work, check=True, text=True, stdout=subprocess.PIPE)
    return result.stdout


def extractor(work):
    # Reuse the project's four locked parser dependencies, without resolving new versions.
    base = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))
    lock = base["build_extractor_lockfile"]().replace("codeproofs-extract-rust", "reveal-encoding")
    target = work / "parser"
    (target / "src").mkdir(parents=True)
    (target / "Cargo.lock").write_text(lock)
    (target / "Cargo.toml").write_text(
        '[package]\nname = "reveal-encoding"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", target / "src/main.rs")
    subprocess.run(["cargo", "build", "--locked", "--quiet", "--target-dir", str(target / "target")],
                   cwd=target, env={**os.environ, "CARGO_BUILD_JOBS": "2"}, check=True)
    return target / "target/debug/reveal-encoding"


def observe(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    return run(work, work / "observe")


def project(work):
    source = production()
    require(digest(source) == PIN, "Review changes to the pre-submission methods and their dependencies")
    work.mkdir()
    (work / "production.rs").write_text(source)
    shutil.copyfile(HERE / "driver.rs", work / "main.rs")
    translate = extractor(work)
    emitted = run(work, translate, "production.rs")
    require(digest(emitted) == LOWERED, "Review the extracted checks and writes")
    (work / "ExtractedEncoding.lean").write_text(emitted)
    rows = observe(work)
    require(digest(rows) == OBSERVED, "Review the compiled Rust observations")
    (work / "ObservedEncoding.lean").write_text(rows)
    print("Projected both reveal encoders and checked 90 compiled traces.")

    # Change only isolated copies after checking the real inputs. All variants
    # must compile and run, and must change an observation. For supported ASTs,
    # also require that the translated program changes. The final three predicates
    # are outside the supported fragment and must be explicitly rejected.
    network = ("if self.network != current.network() {\n"
               "            return Err(DataError::WrongTip);\n        }")
    unspent = "record.require_unspent(current)?;"
    controls = (
        ("reason", "return Err(CoinSpendError::RecordMismatch)", "return Err(CoinSpendError::WrongContext)", True),
        ("order", unspent + "\n        " + network, network + "\n        " + unspent, True),
        ("root", "out.extend_from_slice(&tx.root);", "out.extend_from_slice(&tx.marker);", True),
        ("padding", "out.resize(NOTE_START, 0);", "out.resize(NOTE_START, 1);", True),
        ("purpose", "DataPurpose::Revoke => 2", "DataPurpose::Revoke => 3", True),
        ("position", "self.position != coin.position", "self.position < coin.position", False),
        ("fee", "current.data_fee(Some(amount))?.to_bytes() != tx.fee",
         "current.data_fee(Some(amount))?.to_bytes()[16..] != tx.fee[16..]", False),
        ("capacity", "proof.len() > PROOF_FIELD_BYTES", "proof.len() >= PROOF_FIELD_BYTES", False),
    )
    for name, before, after, supported in controls:
        altered = work / name
        altered.mkdir()
        require(before in source, f"Missing source for control {name}")
        (altered / "production.rs").write_text(source.replace(before, after, 1))
        shutil.copyfile(HERE / "driver.rs", altered / "main.rs")
        if supported:
            candidate = run(altered, translate, "production.rs")
            require(candidate != emitted, f"AST missed change to {name}")
            if name == "purpose":
                (work / "BadPurpose.lean").write_text(candidate)
        else:
            result = subprocess.run([translate, "production.rs"], cwd=altered, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
            require(result.returncode != 0 and "unrecognized predicate" in result.stderr,
                    f"Expected an explicit syntax rejection for {name}")
        require(observe(altered) != rows, f"Compiled trace missed change to {name}")
        print(f"Detected changed {name} in the source translation and compiled run.")


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
