//! Compare the implicit traversal with the general sorted-key trie.
//! The integration tests also have an independent insert-and-encode trie.

use super::*;

fn sorted_root(receipts: &[Vec<u8>]) -> [u8; 32] {
    let mut items: Vec<_> = receipts
        .iter()
        .enumerate()
        .map(|(index, receipt)| {
            let mut key = Vec::new();
            rlp::uint(&mut key, index as u64);
            (nibbles(&key), receipt.as_slice())
        })
        .collect();
    items.sort_by(|a, b| a.0.cmp(&b.0));
    trie_root(&items)
}

#[test]
fn index_keys_at_all_integer_widths() {
    let check = |index| {
        let mut bytes = Vec::new();
        rlp::uint(&mut bytes, index);
        assert_eq!(index_key(index, &mut [0; 18]), nibbles(&bytes), "index {index}");
    };
    for index in 0..=256 {
        check(index);
    }
    for width in 1..8 {
        let start = 1u64 << (width * 8);
        check(start - 1);
        check(start);
        check(start + 1);
    }
    check(u64::MAX);
}

#[test]
fn mixed_inline_and_hashed_children_match_the_materialized_trie() {
    // Exercise inline/hash transitions, short/long RLP headers and
    // adjoining small and large values which reuse one scratch buffer.
    let lengths = [0, 1, 2, 27, 28, 29, 30, 31, 32, 52, 53, 54, 55, 56, 57, 255, 256];
    let mut values: Vec<_> = (0..65_537)
        .map(|i| vec![(i * 197) as u8; lengths[i % lengths.len()]])
        .collect();
    values[17] = vec![7; 65_536];
    for count in [0, 1, 2, 15, 16, 17, 18, 127, 128, 129, 255, 256, 257, 4097, 65_537] {
        let block = &values[..count];
        assert_eq!(receipts_root(block), sorted_root(block), "{count} entries");
    }
}

#[test]
fn log_visitor_gets_the_whole_topic_list_even_when_it_spills() {
    fn list(payload: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        rlp::list(&mut out, payload);
        out
    }

    for count in 0..=7 {
        let topics: Vec<_> = (0..count).map(|i| [i; 32]).collect();
        let mut encoded = Vec::new();
        for topic in &topics {
            rlp::bytes(&mut encoded, topic);
        }
        let mut log = Vec::new();
        rlp::bytes(&mut log, &DATA_TREE_ACCOUNT);
        log.extend(list(&encoded));
        rlp::bytes(&mut log, &[7]);
        let mut receipt = vec![1, 1];
        rlp::bytes(&mut receipt, &[0; BLOOM_BYTES]);
        receipt.extend(list(&list(&log)));
        let mut calls = 0;
        let logs = read_receipt(0, &list(&receipt), &DATA_TREE_ACCOUNT, |i, ok, actual, data| {
            assert_eq!((i, ok), (0, true));
            assert_eq!(actual, topics);
            assert_eq!(data, [7]);
            calls += 1;
            Ok(())
        });
        assert_eq!((logs, calls), (Ok(1), 1));
    }
}
