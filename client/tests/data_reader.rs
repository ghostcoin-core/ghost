//! A holder can prepare and independently check a file larger than memory.

use std::io::{self, ErrorKind, Read};

use ghost_client::{
    Content, DataBackupError, DataError, DataFundingError, DataFundingTerms,
    account::SCHEME_ML_DSA_44, decrypt_note, prepare_data_commit, prepare_data_commit_from_reader,
};
use rand::{SeedableRng, rngs::StdRng};

const TERMS: DataFundingTerms = DataFundingTerms {
    chain_id: 1234,
    genesis_hash: [7; 32],
    sender: [1; 20],
    scheme: SCHEME_ML_DSA_44,
    nonce: 0,
    max_priority_fee_per_gas: 1,
    max_fee_per_gas: 2,
    debit_limit: u128::MAX,
};

// Interrupt before every successful read, including the last EOF probe.
struct Fragments<'a> {
    bytes: &'a [u8],
    width: usize,
    interrupt: bool,
}

impl Read for Fragments<'_> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        assert!((1..=8192).contains(&out.len()));
        self.interrupt = !self.interrupt;
        if self.interrupt {
            return Err(ErrorKind::Interrupted.into());
        }
        let limit = self.width.min(out.len());
        self.bytes.read(&mut out[..limit])
    }
}

#[test]
fn fragmented_files_give_the_same_key_leaf_note_and_payment() {
    // Include the 136-byte Keccak rate boundary after the 37-byte prefix.
    for size in [0, 1, 98, 99, 100, 136, 255, 8191, 8192, 8193, 65_537] {
        let content = Content::new((0..=255).cycle().take(size).collect());
        let rng = || StdRng::seed_from_u64(31);
        let (original, memory) = prepare_data_commit(TERMS.chain_id, &content, &mut rng()).unwrap();
        let digits = original.format_groups();
        let payment = memory
            .checked_funding(digits.as_str(), &content, None, TERMS)
            .unwrap();
        for width in [1, 7, 136, 4093, 8192] {
            let reader = || Fragments {
                bytes: content.as_bytes(),
                width,
                interrupt: false,
            };
            let (key, prepared) =
                prepare_data_commit_from_reader(TERMS.chain_id, size as u64, reader(), &mut rng())
                    .unwrap();
            assert!(key.format_groups().as_str() == digits.as_str());
            assert_eq!(prepared.leaf(), memory.leaf());
            assert_eq!(prepared.payload(), memory.payload());
            let words = key.format_words().unwrap();
            drop(key);
            let checked = prepared
                .checked_funding_from_reader(words.as_str(), reader(), TERMS)
                .unwrap();
            assert_eq!(checked.transaction(), payment.transaction());
            assert_eq!(checked.max_debit(), payment.max_debit());
        }
    }
}

struct Failed;
impl Read for Failed {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        Err(io::Error::other("private source details"))
    }
}

struct InvalidCount;
impl Read for InvalidCount {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        Ok(out.len() + 1)
    }
}

#[test]
fn refuse_missing_extra_and_unreadable_bytes_even_at_the_eof_probe() {
    let mut rng = StdRng::seed_from_u64(32);
    for n in [0, 1, 8192, 8193] {
        let mut reader = io::repeat(9).take(n + 3);
        let result = prepare_data_commit_from_reader(TERMS.chain_id, n, &mut reader, &mut rng);
        assert_eq!(result.err(), Some(DataError::ContentLength));
        assert_eq!(reader.limit(), 2);
        let fail_at_eof = io::repeat(9).take(n).chain(Failed);
        let result = prepare_data_commit_from_reader(TERMS.chain_id, n, fail_at_eof, &mut rng);
        assert_eq!(result.err(), Some(DataError::Read));
    }
    for n in [1, 1 << 32, u64::MAX] {
        let result = prepare_data_commit_from_reader(TERMS.chain_id, n, io::empty(), &mut rng);
        assert_eq!(result.err(), Some(DataError::ContentLength));
    }
    let result = prepare_data_commit_from_reader(TERMS.chain_id, 1, InvalidCount, &mut rng);
    assert_eq!(result.err(), Some(DataError::Read));
}

#[test]
fn check_the_saved_key_terms_and_whole_original_before_authorizing() {
    let mut rng = StdRng::seed_from_u64(33);
    let mut prepare =
        || prepare_data_commit_from_reader(TERMS.chain_id, 3, &[1, 2, 3][..], &mut rng).unwrap();
    let (key, prepared) = prepare();
    let (other, _) = prepare();
    let digits = key.format_groups();
    let saved = digits.as_str();
    let mut source = &[1, 2, 3][..];
    let bad = DataFundingTerms {
        debit_limit: 0,
        ..TERMS
    };
    assert_eq!(
        prepared
            .checked_funding_from_reader(saved, &mut source, bad)
            .err(),
        Some(DataBackupError::Funding(DataFundingError::DebitLimit)),
    );
    assert_eq!(
        prepared
            .checked_funding_from_reader(other.format_groups().as_str(), &mut source, TERMS)
            .err(),
        Some(DataBackupError::Backup),
    );
    assert_eq!(source.len(), 3);
    for changed in [&[][..], &[1, 2], &[1, 2, 4], &[1, 2, 3, 4]] {
        assert_eq!(
            prepared
                .checked_funding_from_reader(saved, changed, TERMS)
                .err(),
            Some(DataBackupError::Content),
        );
    }
    for prefix in [&[][..], &[1], &[1, 2, 3]] {
        let result = prepared.checked_funding_from_reader(saved, prefix.chain(Failed), TERMS);
        assert_eq!(result.err(), Some(DataBackupError::Read));
    }
    assert!(
        prepared
            .checked_funding_from_reader(saved, source, TERMS)
            .is_ok()
    );
}

#[test]
#[ignore = "two full passes over a generated file larger than 4 GiB"]
fn content_length_above_u32_survives_encryption_and_the_second_pass() {
    let mut rng = StdRng::seed_from_u64(34);
    let length = (1u64 << 32) + 17;
    let file = || io::repeat(0xa5).take(length);
    let mut source = file();
    let (key, prepared) =
        prepare_data_commit_from_reader(TERMS.chain_id, length, &mut source, &mut rng).unwrap();
    assert_eq!(source.limit(), 0);
    let note = decrypt_note(
        &key.note_key(),
        TERMS.chain_id,
        &prepared.leaf(),
        prepared.payload()[50..430].try_into().unwrap(),
    )
    .unwrap();
    assert_eq!(note.content_length, length);
    let mut second = file();
    let checked = prepared
        .checked_funding_from_reader(key.format_groups().as_str(), &mut second, TERMS)
        .unwrap();
    assert_eq!(second.limit(), 0);
    assert_eq!(checked.transaction().data, prepared.payload());
}

// Run each test in a fresh process. The baseline includes the owned input,
// which the holder needs during both preparation and the backup check.
#[cfg(target_os = "linux")]
mod footprint {
    use super::*;

    fn report(stage: &str) {
        let status = std::fs::read_to_string("/proc/self/status").unwrap();
        let rss = status.lines().find(|s| s.starts_with("VmRSS:")).unwrap();
        println!("{stage} {rss}");
    }

    fn measure(owned: bool) {
        const SIZE: u64 = 512 * 1024 * 1024;
        let mut rng = StdRng::seed_from_u64(56);
        report("start");
        let file = owned.then(|| Content::new(vec![0xa5; SIZE as usize]));
        let reader = || io::repeat(0xa5).take(SIZE);
        report("source ready");
        let (key, prepared) = match &file {
            Some(bytes) => prepare_data_commit(TERMS.chain_id, bytes, &mut rng),
            None => prepare_data_commit_from_reader(TERMS.chain_id, SIZE, reader(), &mut rng),
        }
        .unwrap();
        report("prepared");
        let backup = key.format_groups();
        let checked = match &file {
            Some(bytes) => prepared.checked_funding(backup.as_str(), bytes, None, TERMS),
            None => prepared.checked_funding_from_reader(backup.as_str(), reader(), TERMS),
        }
        .unwrap();
        assert_eq!(checked.transaction().data, prepared.payload());
        report("checked");
        drop(file);
    }

    #[test]
    #[ignore = "live memory comparison with a 512 MiB owned input"]
    fn owned() {
        measure(true)
    }

    #[test]
    #[ignore = "live memory comparison with a 512 MiB sequential input"]
    fn reader() {
        measure(false)
    }
}
