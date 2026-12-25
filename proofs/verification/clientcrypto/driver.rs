//! Live Rust verification driver against `ghost_client`.
//!
//! Exercises key round-trips, checksum and legacy-format rejections, domain
//! separation across derivation roles, fixed 380-byte note framing, nonce
//! construction, and exports deterministic test observations into
//! `ClientCryptoRows.lean`.

use std::collections::BTreeSet;
use std::env;
use std::fmt::Write as _;
use std::fs;

use ghost_client::account::{
    account_address, account_key_seed, account_scheme, rescue_account_key_seed, SeedError,
    WalletSeed, SCHEME_ML_DSA_44, SCHEME_RESCUE, SCHEME_RESCUE_KEY, TAG_ACCOUNT_ADDRESS,
    TAG_ACCOUNT_TX, TAG_WALLET_ACCOUNT, TX_CONTEXT,
};
use ghost_client::commit::{
    salted_coin_commitment, salted_coin_fingerprint, salted_coin_marker, salted_commit_data,
    salted_data_commitment, salted_data_fingerprint, salted_data_marker, Amount, Commitment,
    Content, ContentFingerprint, Rule, Salt, COIN_V2, DATA_V2, SALTED_COMMIT_DATA_BYTES, V_MAX,
};
use ghost_client::guard::{GuardPolicy, GuardRule, GuardSecret, StopRoot, TAG_GUARD_SECRET};
use ghost_client::hash::{
    self, TAG_BLINDING, TAG_BLOCK_LOOKUP_DIGEST, TAG_COIN_COMMITMENT, TAG_COIN_FINGERPRINT_V2,
    TAG_COIN_LOOKUP_LEAF, TAG_COIN_LOOKUP_NODE, TAG_COIN_MARKER_SET_LEAF,
    TAG_COIN_MARKER_SET_NODE, TAG_COIN_MARKER_V2, TAG_CONTENT_FINGERPRINT, TAG_DATA_COMMITMENT,
    TAG_DATA_FINGERPRINT_V2, TAG_DATA_KEY, TAG_DATA_LOOKUP_LEAF, TAG_DATA_LOOKUP_NODE,
    TAG_DATA_MARKER_SET_NODE, TAG_DATA_MARKER_V2, TAG_EMPTY_LEAF, TAG_KEY_CHECK, TAG_NOTE_KEY,
    TAG_NOTE_LOOKUP, TAG_NOTE_TAG, TAG_REVEAL_SECRET, TAG_SECRET,
};
use ghost_client::header_sample::{TAG_HEADER_MMR_LEAF, TAG_HEADER_MMR_NODE, TAG_HEADER_MMR_ROOT};
use ghost_client::key::{check_groups, KeyError, KeyFormat, PhantomKey};
use ghost_client::lookup::{self, LOOKUP_TAG_BYTES as INDEX_LOOKUP_TAG_BYTES};
use ghost_client::note::{
    decrypt_note_v2, decrypt_note_with_capsule, encrypt_note, encrypt_note_v2, pad_reveal_note,
    unpad_reveal_note, Capsule, NoteContents, NoteError, CAPSULE_BYTES, NOTE_BYTES,
    NOTE_NONCE_BYTES, NOTE_PLAINTEXT_BYTES, NOTE_TAG_BYTES, NOTE_V2_PLAINTEXT_BYTES,
    REVEAL_NOTE_BYTES, TAG_POLICY_PARAMS,
};
use ghost_client::note_tag::{
    bucket_bits, bucket_prefix, lookup_tag as nonce_lookup_tag, note_lookup_tag,
    LOOKUP_TAG_BYTES as NONCE_PREFIX_BYTES, MAX_BUCKET_BITS,
};
use ghost_client::receipts::{
    TAG_COMMIT_RECEIPT, TAG_DATA_COMMIT_RECEIPT, TAG_DATA_REVEAL_RECEIPT,
    TAG_POLICY_REVEAL_RECEIPT, TAG_REVEAL_RECEIPT,
};
use ghost_client::wordlist::{WORDLIST, WORD_COUNT};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};

fn word_check_byte(secret: &[u8; 32]) -> u8 {
    hash::s(TAG_KEY_CHECK, &[&[0x20], &[0x01], secret])[0]
}

fn secret_to_word_indices(secret: &[u8; 32]) -> [u16; 24] {
    let mut bytes = [0u8; 33];
    bytes[..32].copy_from_slice(secret);
    bytes[32] = word_check_byte(secret);
    let mut out = [0u16; 24];
    for i in 0..24 {
        let mut idx = 0u16;
        for b in 0..11 {
            let bit_pos = i * 11 + b;
            let bit = (bytes[bit_pos / 8] >> (7 - (bit_pos % 8))) & 1;
            idx = (idx << 1) | u16::from(bit);
        }
        out[i] = idx;
    }
    out
}

fn secret_to_words(secret: &[u8; 32]) -> String {
    secret_to_word_indices(secret)
        .iter()
        .map(|&i| WORDLIST[usize::from(i)])
        .collect::<Vec<_>>()
        .join(" ")
}

fn secret_to_decimal_be(secret: &[u8; 32]) -> String {
    let mut num = *secret;
    let mut digits = [0u8; 80];
    for slot in digits.iter_mut().rev() {
        let mut rem = 0u32;
        for b in num.iter_mut() {
            let cur = rem * 256 + u32::from(*b);
            *b = (cur / 10) as u8;
            rem = cur % 10;
        }
        *slot = rem as u8;
    }
    let first = digits.iter().position(|&d| d != 0).unwrap_or(79);
    digits[first..].iter().map(|d| char::from(b'0' + d)).collect()
}

fn parse_secret(secret: &[u8; 32]) -> PhantomKey {
    let words = secret_to_words(secret);
    let key = PhantomKey::parse(&words).expect("valid 24-word key");
    assert_eq!(&key.key_bytes().as_bytes()[1..], secret);
    key
}

#[test]
fn domain_tags_and_derivations_match_client() {
    let all_tags: Vec<&str> = vec![
        TAG_KEY_CHECK,
        TAG_SECRET,
        TAG_REVEAL_SECRET,
        TAG_BLINDING,
        TAG_NOTE_KEY,
        TAG_DATA_KEY,
        TAG_NOTE_TAG,
        TAG_NOTE_LOOKUP,
        TAG_WALLET_ACCOUNT,
        "ghost/wallet-seed-resample/v1",
        TAG_GUARD_SECRET,
        TAG_COIN_COMMITMENT,
        TAG_DATA_COMMITMENT,
        TAG_CONTENT_FINGERPRINT,
        TAG_COIN_FINGERPRINT_V2,
        TAG_DATA_FINGERPRINT_V2,
        TAG_COIN_MARKER_V2,
        TAG_DATA_MARKER_V2,
        TAG_EMPTY_LEAF,
        TAG_COIN_LOOKUP_LEAF,
        TAG_COIN_LOOKUP_NODE,
        TAG_DATA_LOOKUP_LEAF,
        TAG_DATA_LOOKUP_NODE,
        TAG_COIN_MARKER_SET_LEAF,
        TAG_COIN_MARKER_SET_NODE,
        TAG_DATA_MARKER_SET_NODE,
        TAG_BLOCK_LOOKUP_DIGEST,
        TAG_POLICY_PARAMS,
        "ghost/policy-registry/v1",
        "ghost/reveal-policy/v2",
        "ghost/policy-override/v1",
        "ghost/policy-action/v1",
        TAG_ACCOUNT_ADDRESS,
        TAG_ACCOUNT_TX,
        TAG_HEADER_MMR_LEAF,
        TAG_HEADER_MMR_NODE,
        TAG_HEADER_MMR_ROOT,
        TAG_DATA_COMMIT_RECEIPT,
        TAG_DATA_REVEAL_RECEIPT,
        TAG_COMMIT_RECEIPT,
        TAG_REVEAL_RECEIPT,
        TAG_POLICY_REVEAL_RECEIPT,
        core::str::from_utf8(TX_CONTEXT).unwrap(),
        "ghost/data-copy/v1",
    ];
    assert_eq!(all_tags.len(), 44);
    let unique: BTreeSet<&str> = all_tags.iter().copied().collect();
    assert_eq!(unique.len(), 44);
    for (i, a) in all_tags.iter().enumerate() {
        assert!(!a.is_empty() && a.len() < 256);
        assert!(a.bytes().all(|b| (32..127).contains(&b)));
        for (j, b) in all_tags.iter().enumerate() {
            if i != j {
                assert!(!b.starts_with(a), "{a} is a prefix of {b}");
            }
        }
    }

    // Live derivation outputs for one key are pairwise distinct across roles and indices.
    let key = parse_secret(&[0x42; 32]);
    let kb = key.key_bytes();
    assert_eq!(kb.as_bytes().len(), 33);
    assert_eq!(kb.as_bytes()[0], 0x20);
    let derived = vec![
        *kb.secret().as_bytes(),
        *kb.reveal_secret().as_bytes(),
        *kb.blinding(0).as_bytes(),
        *kb.blinding(1).as_bytes(),
        *kb.blinding(2).as_bytes(),
        *kb.note_key().as_bytes(),
        *kb.data_key().as_bytes(),
    ];
    let distinct_derived: BTreeSet<[u8; 32]> = derived.iter().copied().collect();
    assert_eq!(distinct_derived.len(), derived.len());

    // 3-byte nonce prefix tag vs 16-byte lookup index tag use disjoint tags.
    let nk = kb.note_key();
    assert_ne!(TAG_NOTE_TAG, TAG_NOTE_LOOKUP);
    let nt0 = nonce_lookup_tag(&nk, 0);
    let nt1 = nonce_lookup_tag(&nk, 1);
    let lk0 = lookup::lookup_tag(&nk, 0);
    let lk1 = lookup::lookup_tag(&nk, 1);
    assert_eq!(nt0.len(), NONCE_PREFIX_BYTES);
    assert_eq!(lk0.len(), INDEX_LOOKUP_TAG_BYTES);
    assert_ne!(nt0, nt1);
    assert_ne!(lk0, lk1);
    assert_ne!(&lk0[..NONCE_PREFIX_BYTES], &nt0[..]);

    // Coin vs Data fingerprints, commitments, and markers are distinct.
    let s = kb.secret();
    let r = kb.reveal_secret();
    let b0 = kb.blinding(0);
    let salt = Salt::from_bytes([0x11; 16]);
    let cf_coin = ContentFingerprint::COIN;
    let f_coin = salted_coin_fingerprint(&s, &r, &b0, &salt, &Rule::EMPTY);
    let f_data = salted_data_fingerprint(&s, &r, &b0, &salt, &cf_coin, &Rule::EMPTY);
    assert_ne!(f_coin, f_data);
    let c_coin = salted_coin_commitment(&f_coin, Amount::new(250_000_000_000_000_000).unwrap());
    let c_data = salted_data_commitment(&f_coin);
    assert_ne!(c_coin, c_data);
    let m_coin = salted_coin_marker(&r, &b0, &salt);
    let m_data = salted_data_marker(&r, &b0, &salt);
    assert_ne!(m_coin, m_data);

    // Wallet seed derivations: account, rescue account, and Guard secret are distinct.
    let seed = WalletSeed::from_bytes([0x33; 32]);
    let acc0 = account_key_seed(seed.as_bytes(), SCHEME_ML_DSA_44, 0);
    let acc1 = account_key_seed(seed.as_bytes(), SCHEME_ML_DSA_44, 1);
    let rescue0 = rescue_account_key_seed(seed.as_bytes(), 0);
    let guard0 = GuardSecret::from_seed(&seed, 0);
    let guard1 = GuardSecret::from_seed(&seed, 1);
    let seed_set: BTreeSet<[u8; 32]> = [
        acc0,
        acc1,
        rescue0[..32].try_into().unwrap(),
        *guard0.as_bytes(),
        *guard1.as_bytes(),
    ]
    .into_iter()
    .collect();
    assert_eq!(seed_set.len(), 5);

    // Guard override hash vs action tag.
    let stop = StopRoot::from_bytes([0x77; 32]).unwrap();
    let mut rng = StdRng::seed_from_u64(99);
    let policy = GuardPolicy::new([0x22; 20], [0x55; 32]).unwrap();
    let rule = GuardRule::new(&policy, &guard0, &stop, &mut rng).unwrap();
    assert_ne!(guard0.override_hash(), stop.action_tag(rule.action_salt()));

    // Account address scheme mapping: 0x0004 maps to 0x0003, distinct from 0x0001.
    assert_eq!(account_scheme(SCHEME_ML_DSA_44), SCHEME_ML_DSA_44);
    assert_eq!(account_scheme(SCHEME_RESCUE_KEY), SCHEME_RESCUE_KEY);
    assert_eq!(account_scheme(SCHEME_RESCUE), SCHEME_RESCUE_KEY);
    let dummy_pk = [0x99u8; 64];
    assert_eq!(
        account_address(SCHEME_RESCUE_KEY, &dummy_pk),
        account_address(SCHEME_RESCUE, &dummy_pk)
    );
    assert_ne!(
        account_address(SCHEME_ML_DSA_44, &dummy_pk),
        account_address(SCHEME_RESCUE_KEY, &dummy_pk)
    );
}

#[test]
fn key_encoding_round_trip_and_rejections() {
    assert_eq!(WORD_COUNT, 2048);
    assert_eq!(WORDLIST.len(), 2048);
    assert_eq!(KeyFormat::DEFAULT, KeyFormat::Words);
    assert_eq!(KeyFormat::Words.word_count(), Some(24));
    assert_eq!(KeyFormat::Words.groups(), 21);
    assert_eq!(KeyFormat::Words.digit_count(), 84);
    assert_eq!(KeyFormat::Words.secret_digit_count(), 80);

    let mut rng = StdRng::seed_from_u64(20261225);
    let mut secrets: Vec<[u8; 32]> = vec![
        [0x00; 32],
        {
            let mut s = [0u8; 32];
            s[31] = 1;
            s
        },
        [0xff; 32],
        [0x55; 32],
        [0xaa; 32],
    ];
    for _ in 0..32 {
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        secrets.push(s);
    }

    for secret in &secrets {
        let key = parse_secret(secret);
        let words = key.format_words().unwrap();
        let digits = key.format_groups();

        // Round-trip both words and digits back to identical secret bytes.
        let from_words = PhantomKey::parse(words.as_str()).unwrap();
        let from_digits = PhantomKey::parse(digits.as_str()).unwrap();
        assert_eq!(from_words.key_bytes().as_bytes(), key.key_bytes().as_bytes());
        assert_eq!(from_digits.key_bytes().as_bytes(), key.key_bytes().as_bytes());
        assert_eq!(from_digits.format_words().unwrap().as_str(), words.as_str());
        assert_eq!(from_words.format_groups().as_str(), digits.as_str());

        // Flipping ANY of the 8 checksum bits in the final word MUST fail with WordCheckMismatch.
        let mut idx = secret_to_word_indices(secret);
        let orig_last = idx[23];
        for bit in 0..8u16 {
            idx[23] = orig_last ^ (1 << bit);
            let bad_words = idx
                .iter()
                .map(|&i| WORDLIST[usize::from(i)])
                .collect::<Vec<_>>()
                .join(" ");
            assert_eq!(PhantomKey::parse(&bad_words).err(), Some(KeyError::WordCheckMismatch));
        }

        // Corrupting the 21st digit group MUST fail with ChecksumMismatch { group: 21 }.
        let mut digit_chars: Vec<u8> = digits.as_str().bytes().collect();
        let last_pos = digit_chars.len() - 1;
        digit_chars[last_pos] = if digit_chars[last_pos] == b'0' { b'1' } else { b'0' };
        let bad_digits = String::from_utf8(digit_chars).unwrap();
        assert_eq!(
            PhantomKey::parse(&bad_digits).err(),
            Some(KeyError::ChecksumMismatch { group: 21 })
        );

        // WalletSeed refuses every valid Phantom Key's words.
        assert_eq!(WalletSeed::from_words(words.as_str()).err(), Some(SeedError::PhantomKey));
    }

    // SecretOutOfRange: exact 2^256 in 80 decimal digits with valid checksum group 21.
    let pow256 =
        "00115792089237316195423570985008687907853269984665640564039457584007913129639936";
    assert_eq!(pow256.len(), 80);
    let chk = check_groups(KeyFormat::Words, pow256.as_bytes()).unwrap()[0];
    let out_of_range = format!("{pow256}{chk:04}");
    assert_eq!(
        PhantomKey::parse(&out_of_range).err(),
        Some(KeyError::SecretOutOfRange)
    );

    // Legacy 12-group (48 digits) and 24-group (96 digits) formats are rejected.
    assert_eq!(KeyFormat::from_digit_count(48), None);
    assert_eq!(KeyFormat::from_digit_count(96), None);
    assert_eq!(KeyFormat::from_digit_count(84), Some(KeyFormat::Words));
    assert_eq!(
        PhantomKey::parse(&"1".repeat(48)).err(),
        Some(KeyError::WrongLength { digits: 48 })
    );
    assert_eq!(
        PhantomKey::parse(&"1".repeat(96)).err(),
        Some(KeyError::WrongLength { digits: 96 })
    );

    // Generated WalletSeed is rejected by PhantomKey::parse.
    let seed = WalletSeed::generate(&mut rng);
    let seed_words = seed.to_words();
    assert_eq!(
        PhantomKey::parse(seed_words.as_str()).err(),
        Some(KeyError::WordCheckMismatch)
    );
}

#[test]
fn note_framing_padding_and_nonce_checks() {
    assert_eq!(NOTE_V2_PLAINTEXT_BYTES, 128);
    assert_eq!(CAPSULE_BYTES, 224);
    assert_eq!(NOTE_PLAINTEXT_BYTES, 352);
    assert_eq!(NOTE_NONCE_BYTES, 12);
    assert_eq!(NOTE_TAG_BYTES, 16);
    assert_eq!(NOTE_BYTES, 380);
    assert_eq!(REVEAL_NOTE_BYTES, 156);
    assert_eq!(SALTED_COMMIT_DATA_BYTES, 446);
    assert_eq!(NONCE_PREFIX_BYTES, 3);
    assert_eq!(MAX_BUCKET_BITS, 24);

    let mut rng = StdRng::seed_from_u64(4242);
    let key = parse_secret(&[0x19; 32]);
    let nk = key.note_key();
    let chain_id = 1234u64;
    let leaf = Commitment::from_bytes([0xab; 32]);
    let salt = Salt::from_bytes([0xcd; 16]);

    // 1. Coin v3 note with empty capsule.
    assert_ne!(COIN_V2, DATA_V2);
    let coin_contents = NoteContents::salted_coin(7, Amount::new(500).unwrap(), Rule::EMPTY, salt);
    assert_eq!(coin_contents.type_tag, COIN_V2);
    let coin_note = encrypt_note(&nk, chain_id, &leaf, &coin_contents, &Capsule::empty(), &mut rng);
    assert_eq!(coin_note.len(), 380);
    assert_eq!(note_lookup_tag(&coin_note), nonce_lookup_tag(&nk, 7));
    let (dec_coin, dec_cap) = decrypt_note_with_capsule(&nk, chain_id, &leaf, &coin_note).unwrap();
    assert!(dec_coin == coin_contents && dec_cap == Capsule::empty());

    // Tampering with nonce prefix (bytes 0..3), chain_id, or leaf fails authentication.
    let mut bad_nonce = coin_note;
    bad_nonce[0] ^= 1;
    assert_eq!(
        decrypt_note_with_capsule(&nk, chain_id, &leaf, &bad_nonce).err(),
        Some(NoteError::Unauthentic)
    );
    assert_eq!(
        decrypt_note_with_capsule(&nk, chain_id + 1, &leaf, &coin_note).err(),
        Some(NoteError::Unauthentic)
    );
    let other_leaf = Commitment::from_bytes([0xac; 32]);
    assert_eq!(
        decrypt_note_with_capsule(&nk, chain_id, &other_leaf, &coin_note).err(),
        Some(NoteError::Unauthentic)
    );

    // 2. Coin v3 notes with policy capsules of varying param lengths (0, 1, 17, 64) are all 380 bytes.
    for params_len in [0usize, 1, 17, 64] {
        let params = vec![0x3eu8; params_len];
        let cap = Capsule::policy([0x22; 20], [0x33; 32], &params, [0x44; 32], [0x55; 32], [0x66; 32])
            .unwrap();
        let contents = NoteContents::salted_coin(params_len as u64, Amount::new(V_MAX).unwrap(), cap.rule(), salt);
        let note = encrypt_note(&nk, chain_id, &leaf, &contents, &cap, &mut rng);
        assert_eq!(note.len(), 380);
        let (out_c, out_cap) = decrypt_note_with_capsule(&nk, chain_id, &leaf, &note).unwrap();
        assert!(out_c == contents && out_cap == cap);
    }
    // More than 64 bytes of params is rejected.
    assert_eq!(
        Capsule::policy([0x22; 20], [0x33; 32], &[0u8; 65], [0x44; 32], [0x55; 32], [0x66; 32]).err(),
        Some(NoteError::BadCapsule)
    );

    // 3. Data v3 notes with varying content lengths are all 380 bytes.
    for len in [0usize, 1, 1024, 65536] {
        let content = Content::new(vec![0x7au8; len]);
        let contents = NoteContents {
            type_tag: DATA_V2,
            number: 0,
            amount: Amount::new(0).unwrap(),
            content_fingerprint: content.fingerprint(),
            content_length: len as u64,
            rule: Rule::EMPTY,
            salt,
        };
        let note = encrypt_note(&nk, chain_id, &leaf, &contents, &Capsule::empty(), &mut rng);
        assert_eq!(note.len(), 380);
        let (out_c, out_cap) = decrypt_note_with_capsule(&nk, chain_id, &leaf, &note).unwrap();
        assert!(out_c == contents && out_cap == Capsule::empty());
    }

    // 4. Reveal v2 note (156 bytes) pads cleanly to 380 bytes and unpads back.
    let v2 = encrypt_note_v2(&nk, chain_id, &leaf, &coin_contents, &mut rng);
    assert_eq!(v2.len(), 156);
    assert_eq!(decrypt_note_v2(&nk, chain_id, &leaf, &v2).unwrap().number, 7);
    let padded = pad_reveal_note(&v2);
    assert_eq!(padded.len(), 380);
    assert_eq!(note_lookup_tag(&padded), nonce_lookup_tag(&nk, 7));
    assert_eq!(unpad_reveal_note(&padded), Some(v2));
    let mut bad_pad = padded;
    bad_pad[379] = 1;
    assert_eq!(unpad_reveal_note(&bad_pad), None);

    // 5. Commit data payload has fixed 446-byte width.
    let commit = key.coin_commit_with_rule(0, Amount::new(1).unwrap(), Rule::EMPTY, salt);
    let payload = salted_commit_data(
        &commit.fingerprint,
        &salt,
        &coin_note,
        &lookup::lookup_tag(&nk, 0),
    );
    assert_eq!(payload.len(), 446);

    // 6. Bucket bit schedule and prefix extraction.
    assert_eq!(bucket_bits(0), 0);
    assert_eq!(bucket_bits(4095), 0);
    assert_eq!(bucket_bits(8191), 0);
    assert_eq!(bucket_bits(8192), 1);
    assert_eq!(bucket_bits(16384), 2);
    assert_eq!(bucket_bits(1u64 << 32), 20);
    assert_eq!(bucket_bits(u64::MAX), 24);
    assert_eq!(bucket_prefix(&[0xab, 0xcd, 0xef], 0), 0);
    assert_eq!(bucket_prefix(&[0xab, 0xcd, 0xef], 8), 0xab);
    assert_eq!(bucket_prefix(&[0xab, 0xcd, 0xef], 24), 0xabcdef);
}

#[test]
fn export_verified_rows() {
    let Ok(dest) = env::var("CLIENTCRYPTO_ROWS") else {
        return;
    };

    let sample_secrets: [[u8; 32]; 6] = [
        [0x00; 32],
        {
            let mut s = [0u8; 32];
            s[31] = 1;
            s
        },
        [0xff; 32],
        [0x55; 32],
        [0xaa; 32],
        [
            0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0x10, 0x32, 0x54, 0x76, 0x98, 0xba,
            0xdc, 0xfe, 0x0f, 0x1e, 0x2d, 0x3c, 0x4b, 0x5a, 0x69, 0x78, 0x87, 0x96, 0xa5, 0xb4,
            0xc3, 0xd2, 0xe1, 0xf0,
        ],
    ];

    let mut out = String::new();
    out.push_str("-- Recorded from live ghost_client execution.\n");
    out.push_str("namespace Ghost.ClientCrypto\n\n");

    out.push_str("structure KeyRow where\n");
    out.push_str("  secret : Nat\n");
    out.push_str("  wordCheck : Nat\n");
    out.push_str("  words : List Nat\n");
    out.push_str("  digitCheck : Nat\n");
    out.push_str("  digits : List Nat\n");
    out.push_str("deriving DecidableEq\n\n");

    out.push_str("def observedKeys : List KeyRow := [\n");
    for (idx, secret) in sample_secrets.iter().enumerate() {
        let key = parse_secret(secret);
        let words_str = key.format_words().unwrap();
        let word_indices: Vec<usize> = words_str
            .as_str()
            .split(' ')
            .map(|w| WORDLIST.binary_search(&w).unwrap())
            .collect();
        let word_check = word_check_byte(secret);

        let digits_str = key.format_groups();
        let digits: Vec<u8> = digits_str
            .as_str()
            .bytes()
            .filter(|b| b.is_ascii_digit())
            .map(|b| b - b'0')
            .collect();
        assert_eq!(digits.len(), 84);
        let digit_check: u16 = digits[80..84]
            .iter()
            .fold(0, |acc, &d| acc * 10 + u16::from(d));
        let dec = secret_to_decimal_be(secret);
        let sep = if idx + 1 == sample_secrets.len() { "" } else { "," };
        let w_lit = word_indices
            .iter()
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let d_lit = digits
            .iter()
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            out,
            "  {{ secret := {dec}, wordCheck := {word_check}, words := [{w_lit}], digitCheck := {digit_check}, digits := [{d_lit}] }}{sep}"
        )
        .unwrap();
    }
    out.push_str("]\n\n");

    // Observed note lengths across v3 coin empty, v3 coin policy (0/17/64 params), v3 data (0/4096 bytes), and v2 reveal.
    let mut rng = StdRng::seed_from_u64(777);
    let key = parse_secret(&sample_secrets[5]);
    let nk = key.note_key();
    let chain_id = 1234u64;
    let leaf = Commitment::from_bytes([0x12; 32]);
    let salt = Salt::from_bytes([0x34; 16]);

    let mut note_rows: Vec<(u8, u8, usize, usize, usize, usize, usize)> = Vec::new();
    // (noteVersion, capsuleVersion, paramsLen, plaintextLen, rawWireLen, treeWireLen, noncePrefixLen)
    let coin_empty = NoteContents::salted_coin(0, Amount::new(1000).unwrap(), Rule::EMPTY, salt);
    let pt_empty = coin_empty.to_plaintext(&Capsule::empty());
    let wire_empty = encrypt_note(&nk, chain_id, &leaf, &coin_empty, &Capsule::empty(), &mut rng);
    note_rows.push((3, 0, 0, pt_empty.len(), wire_empty.len(), wire_empty.len(), note_lookup_tag(&wire_empty).len()));

    for plen in [0usize, 17, 64] {
        let cap = Capsule::policy([0x22; 20], [0x33; 32], &vec![0x5a; plen], [0x44; 32], [0x55; 32], [0x66; 32])
            .unwrap();
        let c = NoteContents::salted_coin(plen as u64 + 1, Amount::new(V_MAX).unwrap(), cap.rule(), salt);
        let pt = c.to_plaintext(&cap);
        let wire = encrypt_note(&nk, chain_id, &leaf, &c, &cap, &mut rng);
        note_rows.push((3, 1, plen, pt.len(), wire.len(), wire.len(), note_lookup_tag(&wire).len()));
    }

    for clen in [0usize, 4096] {
        let content = Content::new(vec![0x2b; clen]);
        let c = NoteContents {
            type_tag: DATA_V2,
            number: 0,
            amount: Amount::new(0).unwrap(),
            content_fingerprint: content.fingerprint(),
            content_length: clen as u64,
            rule: Rule::EMPTY,
            salt,
        };
        let pt = c.to_plaintext(&Capsule::empty());
        let wire = encrypt_note(&nk, chain_id, &leaf, &c, &Capsule::empty(), &mut rng);
        note_rows.push((3, 0, 0, pt.len(), wire.len(), wire.len(), note_lookup_tag(&wire).len()));
    }

    let pt_v2 = coin_empty.to_plaintext_v2();
    let wire_v2 = encrypt_note_v2(&nk, chain_id, &leaf, &coin_empty, &mut rng);
    let tree_v2 = pad_reveal_note(&wire_v2);
    note_rows.push((2, 0, 0, pt_v2.len(), wire_v2.len(), tree_v2.len(), note_lookup_tag(&tree_v2).len()));

    out.push_str("structure NoteRow where\n");
    out.push_str("  noteVersion : Nat\n");
    out.push_str("  capsuleVersion : Nat\n");
    out.push_str("  paramsLen : Nat\n");
    out.push_str("  plaintextLen : Nat\n");
    out.push_str("  rawWireLen : Nat\n");
    out.push_str("  treeWireLen : Nat\n");
    out.push_str("  noncePrefixLen : Nat\n");
    out.push_str("deriving DecidableEq\n\n");

    out.push_str("def observedNotes : List NoteRow := [\n");
    for (idx, r) in note_rows.iter().enumerate() {
        let sep = if idx + 1 == note_rows.len() { "" } else { "," };
        writeln!(
            out,
            "  {{ noteVersion := {}, capsuleVersion := {}, paramsLen := {}, plaintextLen := {}, rawWireLen := {}, treeWireLen := {}, noncePrefixLen := {} }}{sep}",
            r.0, r.1, r.2, r.3, r.4, r.5, r.6
        )
        .unwrap();
    }
    out.push_str("]\n\n");

    // Observed bucket bit schedule from note_tag::bucket_bits.
    let counts: [u64; 8] = [0, 4095, 4096, 8191, 8192, 16384, 1u64 << 32, u64::MAX];
    out.push_str("def observedBucketBits : List (Nat × Nat) := [\n");
    for (idx, &n) in counts.iter().enumerate() {
        let sep = if idx + 1 == counts.len() { "" } else { "," };
        writeln!(out, "  ({n}, {}){sep}", bucket_bits(n)).unwrap();
    }
    out.push_str("]\n\n");

    // Observed account address scheme mapping from account::account_scheme.
    let schemes: [u16; 3] = [SCHEME_ML_DSA_44, SCHEME_RESCUE_KEY, SCHEME_RESCUE];
    out.push_str("def observedAccountSchemes : List (Nat × Nat) := [\n");
    for (idx, &sc) in schemes.iter().enumerate() {
        let sep = if idx + 1 == schemes.len() { "" } else { "," };
        writeln!(out, "  ({sc}, {}){sep}", account_scheme(sc)).unwrap();
    }
    out.push_str("]\n\n");

    out.push_str("end Ghost.ClientCrypto\n");
    fs::write(dest, out).expect("write ClientCryptoRows.lean");
}
