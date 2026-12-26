"""Pin client cryptographic sources, extract constants into Lean, and run live Rust checks."""

from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

PINS = {
    "client/src/hash.rs": "045c90fe8ed1597777cd6ecbe12d2b926945d34659e14d871bd43a2ca34216ff",
    "client/src/derive.rs": "7d8e5bdf68fa3c017918daf9d5f8d88c19cfbff7bf9e2218c26fe32873dba670",
    "client/src/key.rs": "15f71beb0a4c0e6cba17fba7307409f313ae725fc5613a2ff54caf02894cc605",
    "client/src/key_words.rs": "a20791bab725a38f2aaabf41d11b8f3a307157ff52c2bb523afb52319bb6dc2f",
    "client/src/wordlist.rs": "cb7ba59dfd7ecdf8425278bfff166d7c78290d10b72de3a49bd6ce9dbbe0452f",
    "client/src/wordlist/english.txt": "2f5eed53a4727b4bf8880d8f3f199efc90e58503646d9ff8eff3a2ed3b24dbda",
    "client/src/note.rs": "e5be4dc7e84399933acaaa6e5a5306f3491e41c03d1a4aec3e9e6605ff24a98f",
    "client/src/note_tag.rs": "575299f0fc4129aa093985c265c24ffaba09bfb73a8d33cfffacc75d16cde658",
    "client/src/lookup.rs": "d0453fa2a9f775840b677320c331a2ab21ef2fdbada28b38e183753c14f80cdf",
    "client/src/guard.rs": "94ce299d0d548a68c0dc9c030c370b14ce1ae78326ab196537652b361f2e0b1a",
    "client/src/account.rs": "1a293d78457206a2977cfd20b558971b174dc5fa6c506765fe20adb87b151227",
    "client/src/commit.rs": "c991cec46833ec008739aa9ff03dc1fed3eb96e994723f87ea95a7e12447bb6b",
    "client/src/reveal.rs": "d0a575148e414d17bb7938e463deff884a9e2dfef5c22df9515eaa0f471a00bb",
    "client/src/header_sample.rs": "b2d0dd0bf94d5d18b45aa3d0582bf623727d79e20b1aaae306a7b244d75c3ced",
    "client/src/receipts.rs": "d832eda3bebe507fcfbf3998e09f65627d05083d54e2f4e7fde0a7485ae41a86",
    "client/src/data/copy.rs": "66f305710a91e6a15dfde5603c3ee701570c00b2cdd9eb982f5b7a0c5e01f4c0",
    "proofs/src/hash.rs": "54f60c45a3afb8b2ff672b5933c4225afebcf75eccd33aaac06f14f45c61975a",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def parse_const_str(source, name):
    m = re.search(rf'(?:pub(?:\([^)]*\))?\s+)?const\s+{name}\s*:\s*&str\s*=\s*"([^"]+)"\s*;', source)
    require(m is not None, f"Missing string constant {name}")
    return m.group(1)


def parse_const_bytes(source, name):
    m = re.search(rf'(?:pub(?:\([^)]*\))?\s+)?const\s+{name}\s*:\s*&\[u8\]\s*=\s*b"([^"]+)"\s*;', source)
    require(m is not None, f"Missing byte-string constant {name}")
    return m.group(1)


def parse_const_int(source, name):
    m = re.search(
        rf'(?:pub(?:\([^)]*\))?\s+)?const\s+{name}\s*:\s*(?:u8|u16|u32|u64|u128|usize)\s*=\s*(0x[0-9a-fA-F_]+|[0-9_]+)\s*;',
        source,
    )
    require(m is not None, f"Missing integer constant {name}")
    return int(m.group(1).replace("_", ""), 0)


def parse_const_byte_pair(source, name):
    m = re.search(
        rf'(?:pub(?:\([^)]*\))?\s+)?const\s+{name}\s*:\s*(?:TypeTag|\[u8;\s*2\])\s*=\s*\[\s*(0x[0-9a-fA-F]+|[0-9]+)\s*,\s*(0x[0-9a-fA-F]+|[0-9]+)\s*\]\s*;',
        source,
    )
    require(m is not None, f"Missing 2-byte constant {name}")
    return [int(m.group(1), 0), int(m.group(2), 0)]


def parse_inline_tag(source, call_pattern, label):
    m = re.search(call_pattern, source, re.DOTALL)
    require(m is not None, f"Missing inline domain tag for {label}")
    return m.group(1)


def scan_client_domain_tags():
    """Verify no non-test ghost/* domain tag in client/src/ was missed."""
    # Match whole literals and comments so their delimiters don't end a test item.
    tokens = re.compile(
        r"""//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|"""
        r"#\[cfg\(test\)\]|[{}()\[\];]", re.DOTALL)
    found = set()
    for path in sorted((ROOT / "client/src").rglob("*.rs")):
        skipping = False
        depth = 0
        for match in tokens.finditer(path.read_text()):
            token = match[0]
            if skipping:
                if token in "{([":
                    depth += 1
                elif token in "})]":
                    depth -= 1
                if depth == 0 and token in ("}", ";"):
                    skipping = False
            elif token == "#[cfg(test)]":
                skipping = True
            elif token.startswith('"ghost/') and len(token) > len('"ghost/"'):
                found.add(token[1:-1])
        require(not skipping, f"Unfinished test item in {path.name}")
    return found


def check_wordlist(text):
    lines = text.splitlines()
    require(text.endswith("\n"), "wordlist/english.txt must end with newline")
    require(len(lines) == 2048, f"Expected 2048 words, found {len(lines)}")
    require(lines == sorted(lines), "wordlist/english.txt must be sorted")
    require(len(set(lines)) == 2048, "wordlist/english.txt must have distinct words")
    for w in lines:
        require(1 <= len(w) <= 8 and w.isascii() and w.islower() and w.isalpha(),
                f"Invalid wordlist entry: {w!r}")


def format_bytes(text):
    raw = text.encode("ascii")
    return "[" + ", ".join(str(b) for b in raw) + "]"


def build_layout(files):
    h = files["client/src/hash.rs"]
    d = files["client/src/derive.rs"]
    k = files["client/src/key.rs"]
    kw = files["client/src/key_words.rs"]
    wl = files["client/src/wordlist.rs"]
    n = files["client/src/note.rs"]
    nt = files["client/src/note_tag.rs"]
    lk = files["client/src/lookup.rs"]
    g = files["client/src/guard.rs"]
    a = files["client/src/account.rs"]
    c = files["client/src/commit.rs"]
    rv = files["client/src/reveal.rs"]
    hs = files["client/src/header_sample.rs"]
    rc = files["client/src/receipts.rs"]
    dc = files["client/src/data/copy.rs"]
    ph = files["proofs/src/hash.rs"]

    check_wordlist(files["client/src/wordlist/english.txt"])

    # Extract every domain separation tag from client/src/ and the three Guard/Policy
    # tags in proofs/src/hash.rs called by note.rs and guard.rs.
    client_tags = [
        # SHA3-256 (S) tags
        ("tagKeyCheck", parse_const_str(h, "TAG_KEY_CHECK")),
        ("tagSecret", parse_const_str(h, "TAG_SECRET")),
        ("tagRevealSecret", parse_const_str(h, "TAG_REVEAL_SECRET")),
        ("tagBlinding", parse_const_str(h, "TAG_BLINDING")),
        ("tagNoteKey", parse_const_str(h, "TAG_NOTE_KEY")),
        ("tagDataKey", parse_const_str(h, "TAG_DATA_KEY")),
        ("tagNoteTag", parse_const_str(h, "TAG_NOTE_TAG")),
        ("tagNoteLookup", parse_const_str(h, "TAG_NOTE_LOOKUP")),
        # SHAKE256 (X) tags
        ("tagWalletAccount", parse_const_str(a, "TAG_WALLET_ACCOUNT")),
        ("tagWalletSeedResample", parse_inline_tag(
            a, r'hash::x::<SEED_BYTES>\(\s*"(ghost/[^"]+)"', "wallet-seed-resample")),
        ("tagGuardSecret", parse_const_str(g, "TAG_GUARD_SECRET")),
        # Keccak-256 (K) tags defined in client/src/
        ("tagCoinCommitment", parse_const_str(h, "TAG_COIN_COMMITMENT")),
        ("tagDataCommitment", parse_const_str(h, "TAG_DATA_COMMITMENT")),
        ("tagContentFingerprint", parse_const_str(h, "TAG_CONTENT_FINGERPRINT")),
        ("tagCoinFingerprintV2", parse_const_str(h, "TAG_COIN_FINGERPRINT_V2")),
        ("tagDataFingerprintV2", parse_const_str(h, "TAG_DATA_FINGERPRINT_V2")),
        ("tagCoinMarkerV2", parse_const_str(h, "TAG_COIN_MARKER_V2")),
        ("tagDataMarkerV2", parse_const_str(h, "TAG_DATA_MARKER_V2")),
        ("tagEmptyLeaf", parse_const_str(h, "TAG_EMPTY_LEAF")),
        ("tagCoinLookupLeaf", parse_const_str(h, "TAG_COIN_LOOKUP_LEAF")),
        ("tagCoinLookupNode", parse_const_str(h, "TAG_COIN_LOOKUP_NODE")),
        ("tagDataLookupLeaf", parse_const_str(h, "TAG_DATA_LOOKUP_LEAF")),
        ("tagDataLookupNode", parse_const_str(h, "TAG_DATA_LOOKUP_NODE")),
        ("tagCoinMarkerSetLeaf", parse_const_str(h, "TAG_COIN_MARKER_SET_LEAF")),
        ("tagCoinMarkerSetNode", parse_const_str(h, "TAG_COIN_MARKER_SET_NODE")),
        ("tagDataMarkerSetNode", parse_const_str(h, "TAG_DATA_MARKER_SET_NODE")),
        ("tagBlockLookupDigest", parse_const_str(h, "TAG_BLOCK_LOOKUP_DIGEST")),
        ("tagPolicyParams", parse_const_str(n, "TAG_POLICY_PARAMS")),
        ("tagPolicyRegistry", parse_inline_tag(
            g, r'hash::k\("(ghost/[^"]+)",\s*&\[recipient,\s*&\[0\]\]\)', "policy-registry")),
        ("tagAccountAddress", parse_const_str(a, "TAG_ACCOUNT_ADDRESS")),
        ("tagAccountTx", parse_const_str(a, "TAG_ACCOUNT_TX")),
        ("tagHeaderMmrLeaf", parse_const_str(hs, "TAG_HEADER_MMR_LEAF")),
        ("tagHeaderMmrNode", parse_const_str(hs, "TAG_HEADER_MMR_NODE")),
        ("tagHeaderMmrRoot", parse_const_str(hs, "TAG_HEADER_MMR_ROOT")),
        ("tagDataCommitReceipt", parse_const_str(rc, "TAG_DATA_COMMIT_RECEIPT")),
        ("tagDataRevealReceipt", parse_const_str(rc, "TAG_DATA_REVEAL_RECEIPT")),
        ("tagCommitReceipt", parse_const_str(rc, "TAG_COMMIT_RECEIPT")),
        ("tagRevealReceipt", parse_const_str(rc, "TAG_REVEAL_RECEIPT")),
        ("tagPolicyRevealReceipt", parse_const_str(rc, "TAG_POLICY_REVEAL_RECEIPT")),
        # Signature context and off-chain copy AEAD associated-data label
        ("txContext", parse_const_bytes(a, "TX_CONTEXT")),
        ("dataCopyDomain", parse_const_bytes(dc, "DOMAIN")),
    ]

    scanned = scan_client_domain_tags()
    extracted_client_set = {val for _, val in client_tags}
    require(
        scanned == extracted_client_set,
        f"Unmatched client/src domain tags: extra={sorted(scanned - extracted_client_set)} "
        f"missing={sorted(extracted_client_set - scanned)}",
    )

    proof_policy_tags = [
        ("tagRevealPolicyV2", parse_const_str(ph, "TAG_REVEAL_POLICY_V2")),
        ("tagPolicyOverrideV1", parse_const_str(ph, "TAG_POLICY_OVERRIDE_V1")),
        ("tagPolicyActionV1", parse_const_str(ph, "TAG_POLICY_ACTION_V1")),
    ]
    all_tags = client_tags + proof_policy_tags

    key_bytes_len = parse_const_int(d, "KEY_BYTES")
    key_format_code = parse_const_int(kw, "CODE")
    word_count = parse_const_int(kw, "WORDS")
    secret_bytes = parse_const_int(kw, "SECRET_BYTES")
    secret_digits = parse_const_int(kw, "SECRET_DIGITS")
    word_bits = parse_const_int(kw, "WORD_BITS")
    longest_word = parse_const_int(kw, "LONGEST_WORD")
    wordlist_len = parse_const_int(wl, "WORD_COUNT")
    digit_group_size = parse_const_int(k, "GROUP")
    require("const DIGITS: usize = SECRET_DIGITS + GROUP;" in k, "DIGITS expression changed in key.rs")
    total_digits = secret_digits + digit_group_size
    digit_groups = total_digits // digit_group_size
    require(total_digits == digit_groups * digit_group_size, "DIGITS not a multiple of GROUP")
    require("hash::s(TAG_KEY_CHECK, &[&[CODE], &[0x01], secret])" in kw, "word check input changed")
    require("hash::s(TAG_KEY_CHECK, &[&[format.code()], &[0x01], digits])" in k, "digit check input changed")
    require("% 10_000;" in k, "digit check modulus changed")
    key_check_version = 1
    digit_check_modulus = 10000

    coin_v2 = parse_const_byte_pair(c, "COIN_V2")
    data_v2 = parse_const_byte_pair(c, "DATA_V2")
    salt_bytes = parse_const_int(c, "SALT_BYTES")
    require("pub const V_MAX: u128 = (1 << 96) - 1;" in c, "V_MAX expression changed")
    v_max = (1 << 96) - 1
    data_reserve_wei = parse_const_int(c, "DATA_RESERVE_WEI")
    salted_commit_ver = parse_const_byte_pair(c, "SALTED_COMMIT_FORMAT_VERSION")
    require("assert!(SALTED_COMMIT_DATA_BYTES == 446);" in c, "SALTED_COMMIT_DATA_BYTES changed")
    salted_commit_data_bytes = 446

    note_v2_pt = parse_const_int(n, "NOTE_V2_PLAINTEXT_BYTES")
    capsule_bytes = parse_const_int(n, "CAPSULE_BYTES")
    require("pub const NOTE_PLAINTEXT_BYTES: usize = NOTE_V2_PLAINTEXT_BYTES + CAPSULE_BYTES;" in n,
            "NOTE_PLAINTEXT_BYTES expression changed")
    note_pt = note_v2_pt + capsule_bytes
    note_nonce_bytes = parse_const_int(n, "NOTE_NONCE_BYTES")
    note_tag_bytes = parse_const_int(n, "NOTE_TAG_BYTES")
    require("pub const NOTE_BYTES: usize = NOTE_NONCE_BYTES + NOTE_PLAINTEXT_BYTES + NOTE_TAG_BYTES;" in n,
            "NOTE_BYTES expression changed")
    note_bytes = note_nonce_bytes + note_pt + note_tag_bytes
    require("assert!(NOTE_BYTES == 380 && NOTE_BYTES == ghost_proofs::NOTE_V3_BYTES);" in n,
            "NOTE_BYTES assertion changed")
    require("pub const REVEAL_NOTE_BYTES: usize = NOTE_NONCE_BYTES + NOTE_V2_PLAINTEXT_BYTES + NOTE_TAG_BYTES;" in n,
            "REVEAL_NOTE_BYTES expression changed")
    reveal_note_bytes = note_nonce_bytes + note_v2_pt + note_tag_bytes
    require("assert!(REVEAL_NOTE_BYTES == 156 && REVEAL_NOTE_BYTES == ghost_proofs::NOTE_BYTES);" in n,
            "REVEAL_NOTE_BYTES assertion changed")
    require("pub const NOTE_ASSOCIATED_DATA_BYTES: usize = 8 + 32;" in n,
            "NOTE_ASSOCIATED_DATA_BYTES changed")
    note_ad_bytes = 40
    note_ver_2 = parse_const_int(n, "NOTE_VERSION_2")
    note_ver_3 = parse_const_int(n, "NOTE_VERSION_3")
    scheme_id = parse_const_int(n, "SCHEME_ID")
    cap_ver_empty = parse_const_int(n, "CAPSULE_VERSION_EMPTY")
    cap_ver_1 = parse_const_int(n, "CAPSULE_VERSION_1")
    cap_params_bytes = parse_const_int(n, "CAPSULE_PARAMS_BYTES")
    policy_addr_bytes = parse_const_int(n, "POLICY_ADDRESS_BYTES")
    at_type = parse_const_int(n, "AT_TYPE")
    at_number = parse_const_int(n, "AT_NUMBER")
    at_amount = parse_const_int(n, "AT_AMOUNT")
    at_cf = parse_const_int(n, "AT_CONTENT_FINGERPRINT")
    at_clen = parse_const_int(n, "AT_CONTENT_LENGTH")
    at_rule = parse_const_int(n, "AT_RULE")
    at_salt = parse_const_int(n, "AT_SALT")
    at_padding = parse_const_int(n, "AT_PADDING")
    require("assert!(CAP_PAD + 10 == CAPSULE_BYTES);" in n, "capsule tail pad assertion changed")
    capsule_tail_pad = 10

    nonce_prefix_bytes = parse_const_int(nt, "LOOKUP_TAG_BYTES")
    nonce_random_bytes = note_nonce_bytes - nonce_prefix_bytes
    tag_batch = parse_const_int(nt, "TAG_BATCH")
    min_bucket_notes = parse_const_int(nt, "MIN_BUCKET_NOTES")
    max_bucket_bits = parse_const_int(nt, "MAX_BUCKET_BITS")

    index_lookup_tag_bytes = parse_const_int(lk, "LOOKUP_TAG_BYTES")
    account_tx_type = parse_const_int(a, "ACCOUNT_TX_TYPE")
    scheme_ml_dsa_44 = parse_const_int(a, "SCHEME_ML_DSA_44")
    scheme_rescue_key = parse_const_int(a, "SCHEME_RESCUE_KEY")
    scheme_rescue = parse_const_int(a, "SCHEME_RESCUE")
    pub_key_bytes = parse_const_int(a, "PUBLIC_KEY_BYTES")
    rescue_seed_bytes = parse_const_int(a, "RESCUE_KEY_SEED_BYTES")
    seed_bytes = parse_const_int(a, "SEED_BYTES")
    seed_words = parse_const_int(a, "SEED_WORDS")
    action_salt_bytes = parse_const_int(g, "ACTION_SALT_BYTES")
    reveal_tx_type = parse_const_int(rv, "REVEAL_TX_TYPE")

    lines = [
        "-- Projected from pinned client/src/*.rs and proofs/src/hash.rs sources.",
        "namespace Ghost.ClientCrypto",
        "",
        "-- Domain separation tag ASCII byte lists (41 in client/src + 3 Guard/Policy tags in proofs/src/hash.rs).",
    ]
    for lean_name, value in all_tags:
        lines.append(f'def {lean_name} : List Nat := {format_bytes(value)} -- "{value}"')

    lines += [
        "",
        "-- Phantom Key, digit view, derivation, and account constants.",
        f"def keyFormatCode : Nat := {key_format_code}",
        f"def keyCheckVersion : Nat := {key_check_version}",
        f"def keyBytesLen : Nat := {key_bytes_len}",
        f"def secretBytes : Nat := {secret_bytes}",
        f"def wordCount : Nat := {word_count}",
        f"def wordBits : Nat := {word_bits}",
        f"def wordlistLen : Nat := {wordlist_len}",
        f"def longestWord : Nat := {longest_word}",
        f"def secretDigits : Nat := {secret_digits}",
        f"def digitGroupSize : Nat := {digit_group_size}",
        f"def digitGroups : Nat := {digit_groups}",
        f"def totalDigits : Nat := {total_digits}",
        f"def digitCheckModulus : Nat := {digit_check_modulus}",
        "def legacyStandardDigits : Nat := 48",
        "def legacyStandardSecretDigits : Nat := 44",
        "def legacyLongDigits : Nat := 96",
        "def legacyLongSecretDigits : Nat := 88",
        f"def coinV2Bytes : List Nat := {coin_v2}",
        f"def dataV2Bytes : List Nat := {data_v2}",
        f"def saltBytes : Nat := {salt_bytes}",
        f"def vMax : Nat := {v_max}",
        f"def dataReserveWei : Nat := {data_reserve_wei}",
        f"def saltedCommitVersion : List Nat := {salted_commit_ver}",
        f"def saltedCommitDataBytes : Nat := {salted_commit_data_bytes}",
        f"def accountTxType : Nat := {account_tx_type}",
        f"def schemeMlDsa44 : Nat := {scheme_ml_dsa_44}",
        f"def schemeRescueKey : Nat := {scheme_rescue_key}",
        f"def schemeRescue : Nat := {scheme_rescue}",
        f"def publicKeyBytes : Nat := {pub_key_bytes}",
        f"def rescueKeySeedBytes : Nat := {rescue_seed_bytes}",
        f"def seedBytes : Nat := {seed_bytes}",
        f"def seedWords : Nat := {seed_words}",
        f"def actionSaltBytes : Nat := {action_salt_bytes}",
        f"def revealTxType : Nat := {reveal_tx_type}",
        "",
        "-- Note framing, capsule, nonce, and lookup bucket constants.",
        f"def noteV2PlaintextBytes : Nat := {note_v2_pt}",
        f"def capsuleBytes : Nat := {capsule_bytes}",
        f"def notePlaintextBytes : Nat := {note_pt}",
        f"def noteNonceBytes : Nat := {note_nonce_bytes}",
        f"def noteTagBytes : Nat := {note_tag_bytes}",
        f"def noteBytes : Nat := {note_bytes}",
        f"def revealNoteBytes : Nat := {reveal_note_bytes}",
        f"def noteAssociatedDataBytes : Nat := {note_ad_bytes}",
        f"def noteVersion2 : Nat := {note_ver_2}",
        f"def noteVersion3 : Nat := {note_ver_3}",
        f"def schemeId : Nat := {scheme_id}",
        f"def capsuleVersionEmpty : Nat := {cap_ver_empty}",
        f"def capsuleVersion1 : Nat := {cap_ver_1}",
        f"def capsuleParamsBytes : Nat := {cap_params_bytes}",
        f"def policyAddressBytes : Nat := {policy_addr_bytes}",
        f"def atType : Nat := {at_type}",
        f"def atNumber : Nat := {at_number}",
        f"def atAmount : Nat := {at_amount}",
        f"def atContentFingerprint : Nat := {at_cf}",
        f"def atContentLength : Nat := {at_clen}",
        f"def atRule : Nat := {at_rule}",
        f"def atSalt : Nat := {at_salt}",
        f"def atPadding : Nat := {at_padding}",
        f"def capsuleTailPad : Nat := {capsule_tail_pad}",
        f"def noncePrefixBytes : Nat := {nonce_prefix_bytes}",
        f"def nonceRandomBytes : Nat := {nonce_random_bytes}",
        f"def tagBatch : Nat := {tag_batch}",
        f"def minBucketNotes : Nat := {min_bucket_notes}",
        f"def maxBucketBits : Nat := {max_bucket_bits}",
        f"def indexLookupTagBytes : Nat := {index_lookup_tag_bytes}",
        "",
        "end Ghost.ClientCrypto",
        "",
    ]
    return "\n".join(lines)


def run_rust_driver(work):
    stage = work / "stage"
    if stage.exists():
        shutil.rmtree(stage)
    client_dst = stage / "client"
    client_dst.mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(ROOT / "client" / name, client_dst / name)
    shutil.copytree(ROOT / "client/src", client_dst / "src")
    (client_dst / "tests").mkdir()
    shutil.copyfile(HERE / "driver.rs", client_dst / "tests/clientcrypto_driver.rs")
    # Resolve `ghost-proofs = { path = "../proofs" }` without modifying Cargo.toml/Cargo.lock.
    (stage / "proofs").symlink_to(ROOT / "proofs")

    rows_path = work / "ClientCryptoRows.lean"
    env = {
        **os.environ,
        "CARGO_TARGET_DIR": str(work / "cargo"),
        "CARGO_PROFILE_TEST_OPT_LEVEL": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "CARGO_PROFILE_TEST_INCREMENTAL": "false",
        "CLIENTCRYPTO_ROWS": str(rows_path),
    }
    result = subprocess.run(
        ["cargo", "test", "--locked", "--test", "clientcrypto_driver", "--", "--nocapture"],
        cwd=client_dst,
        env=env,
        stdout=subprocess.PIPE,
        text=True,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test_name in (
        "domain_tags_and_derivations_match_client",
        "key_encoding_round_trip_and_rejections",
        "note_framing_padding_and_nonce_checks",
        "export_verified_rows",
    ):
        require(
            result.stdout.splitlines().count(f"test {test_name} ... ok") == 1,
            f"Rust driver did not pass {test_name}",
        )
    require(rows_path.is_file(), "Rust driver did not emit ClientCryptoRows.lean")


def project(work):
    files = {}
    for name, digest in PINS.items():
        data = (ROOT / name).read_bytes()
        actual = sha256(data).hexdigest()
        require(actual == digest, f"Review clientcrypto mapping for {name}: expected {digest}, got {actual}")
        files[name] = data.decode("utf-8")

    layout_path = work / "ClientCryptoLayout.lean"
    outputs = (layout_path, work / "ClientCryptoRows.lean")
    for output in outputs:
        reference = HERE / output.name
        require(reference.is_file(), f"Missing checked-in {reference.name}")
        require(not any(path.exists() and path.samefile(reference) for path in outputs),
                f"Would overwrite {reference.name}")
    work.mkdir(parents=True, exist_ok=True)
    layout_path.write_text(build_layout(files))
    run_rust_driver(work)

    for output in outputs:
        require(
            output.read_bytes() == (HERE / output.name).read_bytes(),
            f"Projected {output.name} differs from checked-in copy",
        )
    print("Verified pinned client sources, extracted layout, and live Rust observations.")


if __name__ == "__main__":
    require(len(sys.argv) == 2, "usage: project.py <work-dir>")
    project(Path(sys.argv[1]).resolve())
