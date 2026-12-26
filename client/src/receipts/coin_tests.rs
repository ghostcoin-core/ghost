//! Recovery can discard a checked record as soon as it visits it.

use std::cell::Cell;

use super::*;

fn receipt(logs: &[(u8, &str, usize)]) -> Vec<u8> {
    let mut encoded = Vec::new();
    for &(byte, tag, size) in logs {
        let mut topics = Vec::new();
        rlp::bytes(&mut topics, &k(tag, &[]));
        if tag != TAG_COMMIT_RECEIPT {
            rlp::bytes(&mut topics, &[byte; 32]);
        }
        let mut log = Vec::new();
        rlp::bytes(&mut log, &COIN_TREE_ACCOUNT);
        rlp::list(&mut log, &topics);
        rlp::bytes(&mut log, &vec![byte; size]);
        rlp::list(&mut encoded, &log);
    }
    let mut fields = vec![1, 1];
    rlp::bytes(&mut fields, &[0; BLOOM_BYTES]);
    rlp::list(&mut fields, &encoded);
    let mut bytes = vec![2];
    rlp::list(&mut bytes, &fields);
    bytes
}

#[test]
fn recovery_stages_only_borrowed_payloads_and_markers() {
    // One tag, one pointer and at most one marker, independent of note size.
    const { assert!(size_of::<CoinLog>() <= 2 * size_of::<usize>() + size_of::<Marker>()) };

    struct Once<'a>(&'a [u8], Cell<bool>);
    impl AsRef<[u8]> for Once<'_> {
        fn as_ref(&self) -> &[u8] {
            assert!(!self.1.replace(true));
            self.0
        }
    }

    let receipts: Vec<_> = (0..257)
        .map(|i| {
            receipt(&[
                (i as u8, TAG_COMMIT_RECEIPT, SALTED_COMMIT_LOG_BYTES),
                (1, TAG_REVEAL_RECEIPT, REVEAL_LOG_BYTES),
                (2, TAG_REVEAL_RECEIPT, REVEAL_V2_LOG_BYTES),
                (3, TAG_POLICY_REVEAL_RECEIPT, POLICY_REVEAL_LOG_BYTES),
            ])
        })
        .collect();
    let root = receipts_root(&receipts);
    let expected = check_block_receipts(&receipts, &root).unwrap();
    assert_eq!(expected.records().len(), 257 * 4);
    let once: Vec<_> = receipts.iter().map(|b| Once(b, Cell::new(false))).collect();
    let pending = checked_coin_records(&once, &root).unwrap();
    assert!(once.iter().all(|r| r.1.get()));
    assert!(pending.eq(expected.records().iter().cloned()));
}

#[test]
fn recovery_checks_the_entire_block_before_the_first_record() {
    let good = (1, TAG_COMMIT_RECEIPT, SALTED_COMMIT_LOG_BYTES);
    let short = (2, TAG_POLICY_REVEAL_RECEIPT, POLICY_REVEAL_LOG_BYTES - 1);
    let receipts = [receipt(&[good]), receipt(&[good, short]), vec![]];
    let root = receipts_root(&receipts);
    let expected = check_block_receipts(&receipts, &root).unwrap_err();
    assert!(matches!(
        expected,
        ReceiptError::CoinLog {
            receipt: 1,
            log: 1,
            ..
        }
    ));
    assert_eq!(checked_coin_records(&receipts, &root).err(), Some(expected));
    assert!(matches!(
        checked_coin_records(&receipts, &EMPTY_ROOT),
        Err(ReceiptError::RootMismatch)
    ));
}
