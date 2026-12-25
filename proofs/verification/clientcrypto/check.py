"""Kernel checks for client domain separation, key encoding, and note framing."""

from pathlib import Path
import re
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]

MODULES = (
    "ClientCryptoLayout DomainSeparation KeyEncoding NoteFraming ClientCryptoRows ClientCryptoCases"
).split()

REQUIRED = {"Ghost.ClientCrypto." + name for name in (
    # DomainSeparation
    "encodeRadix_length encodeRadix_valid decodeRadix_append decodeRadix_lt "
    "decodeRadix_encodeRadix encodeRadix_decodeRadix encodeRadix_injective "
    "encodeBE_length encodeBE_valid encodeBE_injective isPrefixBool_iff "
    "allRoles_complete tagBytes_valid tagBytes_injective tagBytes_prefix_free "
    "taggedInput_injective distinct_roles_disjoint_preimage keyDerive_injective "
    "blinding_distinct_indices keyCheck_words_disjoint_digits "
    "noteTag_disjoint_noteLookup noteTag_injective noteLookup_injective "
    "coinFingerprint_disjoint_dataFingerprint coinCommitment_disjoint_dataCommitment "
    "coinMarker_disjoint_dataMarker coinFingerprint_injective dataFingerprint_injective "
    "coinMarker_injective dataMarker_injective guardSecret_injective "
    "walletAccount_injective walletSeed_roles_disjoint plain_vs_rescue_account_seed_disjoint "
    "policyOverride_injective policyOverride_disjoint_policyAction policyAction_injective "
    "accountAddress_rescue_unified accountAddress_injective accountAddress_plain_disjoint_rescue "
    # KeyEncoding
    "word_bit_width word_radix_capacity digit_capacity_minimal "
    "encodeWords_length encodeWords_valid decodeWords_encodeWords encodeWords_injective "
    "decodeWords_iff word_checksum_unique corrupted_word_checksum_rejected "
    "flipBit_ne flipBit_lt flipBit_checksum_byte single_bit_checksum_flip_rejected "
    "flipBit_payload_bit single_bit_payload_flip_rejected_of_check_ne "
    "single_bit_any_flip_never_recovers_original "
    "encodeDigits_length encodeDigits_valid decodeDigits_encodeDigits decodeDigits_iff "
    "digits_out_of_range_rejected corrupted_digit_checksum_rejected "
    "words_digits_same_secret legacy_digit_counts_rejected entropy_width_comparison "
    "walletSeed_disjoint_phantomKey "
    # NoteFraming
    "note_size_equations writeV2Fields_length readV2Fields_writeV2Fields "
    "writeCapsule_length readCapsule_writeCapsule writeV3Plaintext_length "
    "sealedV3Note_length sealedV2RevealNote_length paddedRevealNote_length "
    "unpadRevealNote_padRevealNote unpadRevealNote_rejects_nonzero_pad "
    "treeNote_fixed_length zero_length_side_channel saltedCommitPayload_length "
    "noteAssociatedData_length noteAssociatedData_injective "
    "makeNonce_length_and_split makeNonce_injective noncePrefix_preserved "
    "noncePrefix_label_disjoint_lookup_label bucketBits_le_max bucketBits_zero_below_8192 "
    "nonceSuffixSpace_eq allTuples_length allTuples_nodup_count fallingFact_le_pow "
    "pairCount_double birthday_collision_bound nonce_birthday_bound "
    "nonce_birthday_concrete_thresholds "
    # ClientCryptoCases
    "observedKeys_verified observedNotes_verified observedBucketBits_verified "
    "observedAccountSchemes_verified observedRoleCount"
).split()}

FORBIDDEN_TOKENS = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")


def check_clean_source(path, name):
    # Strip single-line comments (`-- ...`) before scanning for forbidden proof bypasses.
    for lineno, line in enumerate(path.read_text().splitlines(), 1):
        code = line.split("--", 1)[0]
        m = FORBIDDEN_TOKENS.search(code)
        if m is not None:
            raise SystemExit(f"Forbidden token {m.group(1)!r} in {name}.lean:{lineno}")


def main(work):
    for generated in ("ClientCryptoLayout.lean", "ClientCryptoRows.lean"):
        require((work / generated).is_file(), f"Missing projected {generated}; run project.py first")

    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from checked-in source")
        check_clean_source(path, name)
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))

    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")

    bad = work / "negative"
    if bad.exists():
        shutil.rmtree(bad)
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)

    negatives = [
        (
            "CollidingDomainTags.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : tagBytes .secret = tagBytes .revealSecret := by decide\n",
            "colliding domain separation tags for s and r",
        ),
        (
            "SameBlindingIndex.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : keyDerivePreimage (List.replicate 33 0) (.blinding 0) = "
            "keyDerivePreimage (List.replicate 33 0) (.blinding 1) := by decide\n",
            "identical blinding preimage for index 0 and index 1",
        ),
        (
            "LookupReusesNonceTag.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : noteTagPreimage (List.replicate 32 7) 0 = "
            "noteLookupPreimage (List.replicate 32 7) 0 := by decide\n",
            "lookup tag reusing the nonce-prefix tag",
        ),
        (
            "GuardReusesAccountTag.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : guardSecretPreimage (List.replicate 32 1) 0 = "
            "walletAccountPreimage (List.replicate 32 1) 1 0 := by decide\n",
            "Guard secret reusing the wallet account derivation tag",
        ),
        (
            "CorruptedWordChecksum.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : decodeWords (fun _ => 0) (encodeRadix wordlistLen wordCount 1) = some 0 := by decide\n",
            "accepting a corrupted 24-word checksum byte",
        ),
        (
            "CorruptedDigitChecksum.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : decodeDigits (fun _ => 0) "
            "(encodeRadix 10 secretDigits 0 ++ encodeRadix 10 digitGroupSize 1) = some 0 := by decide\n",
            "accepting a corrupted 21st digit checksum group",
        ),
        (
            "OutOfRangeDigits.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : decodeDigits (fun _ => 0) "
            "(encodeRadix 10 secretDigits secretSpace ++ encodeRadix 10 digitGroupSize 0) = "
            "some secretSpace := by decide\n",
            "accepting a 2^256 out-of-range digit secret",
        ),
        (
            "LegacyDigitFormat.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : fromDigitCount legacyStandardDigits = some () := by decide\n",
            "accepting the retired 12-group (48-digit) legacy key format",
        ),
        (
            "ShortNoteLength.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : noteBytes = 379 := by decide\n",
            "a 379-byte note wire length",
        ),
        (
            "LongNoteLength.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : noteBytes = 381 := by decide\n",
            "a 381-byte note wire length",
        ),
        (
            "BadNonceLength.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : (makeNonce [1, 2, 3] (List.replicate 8 0)).length = noteNonceBytes := by decide\n",
            "an 11-byte truncated ChaCha20-Poly1305 nonce",
        ),
        (
            "TightBirthdayViolation.lean",
            "import ClientCryptoCases\nopen Ghost.ClientCrypto\n"
            "example : 2 * 4 * (4 ^ 2 - fallingFact 4 2) ≤ 1 * 4 ^ 2 := by decide\n",
            "a birthday collision numerator tighter than q * (q - 1)",
        ),
    ]

    for filename, content, reason in negatives:
        (bad / filename).write_text(content)
        bridge["must_reject"](bad, filename, reason)

    print(f"Checked {len(seen)} client cryptography results and {len(negatives)} negative controls.")


if __name__ == "__main__":
    require(len(sys.argv) == 2, "usage: check.py <work-dir>")
    main(Path(sys.argv[1]).resolve())
