// Compile the receipt routines as written. Record each distinct input
// to the hash boundary as a separate opaque token. No hash is computed.
use std::cell::RefCell;

// CONSTANTS
// ENTRY
// CHECKED
// READ_LOGS
// BUILDER
// REFERENCE_RLP

#[derive(Debug, PartialEq, Eq)]
enum ReceiptError {
    RootMismatch,
    Receipt { receipt: usize, reason: &'static str },
}

thread_local! {
    static TABLE: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    static BORROWS: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
}

fn keccak256(input: &[u8]) -> [u8; 32] {
    TABLE.with_borrow_mut(|rows| {
        let index = rows.iter().position(|r| r == input).unwrap_or_else(|| {
            rows.push(input.to_vec());
            rows.len() - 1
        });
        [u8::try_from(index + 1).expect("small comparison table"); 32]
    })
}

fn table() -> Vec<Vec<u8>> {
    TABLE.with_borrow_mut(std::mem::take)
}

struct Adapter(usize, Vec<u8>);

impl AsRef<[u8]> for Adapter {
    fn as_ref(&self) -> &[u8] {
        BORROWS.with_borrow_mut(|visits| visits.push(self.0));
        &self.1
    }
}

fn borrows() -> Vec<usize> {
    BORROWS.with_borrow_mut(std::mem::take)
}

fn slow(values: &[Vec<u8>]) -> [u8; 32] {
    let mut pairs: Vec<_> = values
        .iter()
        .enumerate()
        .map(|(i, value)| {
            let mut key = Vec::new();
            rlp::uint(&mut key, i as u64);
            (nibbles(&key), value.as_slice())
        })
        .collect();
    pairs.sort_by(|a, b| a.0.cmp(&b.0));
    trie_root(&pairs)
}

fn roots(compare: bool) {
    println!("def empty : List Nat := {EMPTY_ROOT:?}");
    println!("def roots : List (List (List Nat) × List Nat × List (List Nat) × List Nat) := [");
    for values in [
        vec![],
        vec![vec![]],
        vec![vec![0]],
        vec![vec![128]],
        vec![vec![0; 55]],
        vec![vec![1; 56]],
        vec![vec![4; 28], vec![5; 29]],
        vec![vec![0], vec![7], vec![128], vec![255; 32]],
    ] {
        let inputs: Vec<_> = values.iter().cloned().enumerate().map(|(i, v)| Adapter(i, v)).collect();
        let digest = receipts_root(&inputs);
        let records = table();
        let order = borrows();
        println!("({values:?}, {order:?}, {records:?}, {digest:?}),");
        if compare {
            assert_eq!(digest, slow(&values));
            assert_eq!(records, table());
            assert_eq!(order, (0..inputs.len()).collect::<Vec<_>>());
            let exact = checked_bytes(&inputs, &digest).unwrap();
            assert_eq!(exact, values);
            assert_eq!(records, table());
            assert_eq!(order, borrows());
            let mut wrong = digest;
            wrong[0] ^= 1;
            assert_eq!(checked_bytes(&inputs, &wrong), Err(ReceiptError::RootMismatch));
            assert_eq!(records, table());
            assert_eq!(order, borrows());
        }
    }
    println!("]");
}

fn intervals(compare: bool) {
    // Adjacent indices beyond 127 are in natural order. Starting inside
    // a larger input exercises long shared prefixes without a huge trace.
    println!("def intervals : List (Nat × List (List Nat) × List (List Nat) × List Nat) := [");
    for start in [128usize, 255, 256, 65536] {
        let values = vec![vec![4], vec![8; 32]];
        let mut block = vec![Vec::new(); start];
        block.extend_from_slice(&values);
        let trie = ReceiptTrie {
            receipts: &block,
            zero_rank: 127,
            zero_value: &block[0],
        };
        let mut buf = vec![77, 33, 0];
        let from = trie.node(&mut buf, start, block.len(), 0);
        let wire = &buf[from..];
        let records = table();
        assert_eq!(&buf[..3], &[77, 33, 0]);
        println!("({start}, {values:?}, {records:?}, {wire:?}),");
        if compare {
            let pairs: Vec<_> = values
                .iter()
                .enumerate()
                .map(|(i, value)| {
                    let mut bytes = Vec::new();
                    rlp::uint(&mut bytes, (start + i) as u64);
                    (nibbles(&bytes), value.as_slice())
                })
                .collect();
            assert_eq!(wire, node(&pairs, 0));
            assert_eq!(records, table());
        }
    }
    println!("]");
}

fn full_orders(compare: bool) {
    // Check the zero-rank assignment and full traversal at the index
    // boundaries, including sizes too large for the kernel traces.
    for size in [1, 2, 16, 127, 128, 129, 255, 256, 257, 350] {
        let values: Vec<_> = (0..size).map(|i| vec![i as u8]).collect();
        let inputs: Vec<_> = values.iter().cloned().enumerate().map(|(i, v)| Adapter(i, v)).collect();
        let digest = receipts_root(&inputs);
        let records = table();
        let order = borrows();
        if compare {
            assert_eq!(order, (0..size).collect::<Vec<_>>());
            assert_eq!(digest, slow(&values));
            assert_eq!(records, table());
        }
    }
}

fn keys() {
    println!("def keys : List (Nat × List Nat) := [");
    let mut ids = vec![0, 1, 15, 16, 127, 128, u64::MAX];
    for width in 1..8 {
        let edge = 1u64 << (8 * width);
        ids.extend([edge - 1, edge, edge + 1]);
    }
    for index in ids {
        println!("({index}, {:?}),", index_key(index, &mut [0; 18]));
    }
    println!("]");
    println!("def positions : List (Nat × Nat × Nat) := [");
    for n in [1usize, 2, 16, 127, 128, 129, 255, 256, 257, 65537] {
        let mut ranks = vec![0, n - 1];
        ranks.extend([1, 126, 127, 128].into_iter().filter(|&r| r < n));
        ranks.sort_unstable();
        ranks.dedup();
        let entries = vec![&[][..]; n];
        let trie = ReceiptTrie {
            receipts: &entries,
            zero_rank: (n - 1).min(127),
            zero_value: entries[0],
        };
        for r in ranks {
            println!("({n}, {r}, {}),", trie.index(r));
        }
    }
    println!("]");
}

fn framing() {
    println!("def headers : List (Nat × Nat × Nat × List Nat) := [");
    for base in [128, 192] {
        for n in [0usize, 1, 55, 56, 255, 256, 65535, 65536, 1 << 32, usize::MAX] {
            let mut bytes = [99; 9];
            let offset = 9 - rlp::prefix(&mut bytes, n, base);
            assert!(bytes[..offset].iter().all(|&b| b == 99));
            println!("({base}, {n}, {offset}, {:?}),", &bytes[offset..]);
        }
    }
    println!("]");
    println!("def paths : List (Bool × List Nat × List Nat) := [");
    for leaf in [false, true] {
        for n in [0, 1, 2, 3, 7, 16, 17, 18] {
            let path: Vec<_> = (0..n).map(|i| (15 - i % 16) as u8).collect();
            let mut wire = Vec::new();
            encode_path(&mut wire, &path, leaf);
            println!("({leaf}, {path:?}, {wire:?}),");
        }
    }
    println!("]");
}

fn topic_lists() {
    fn list(data: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        rlp::list(&mut out, data);
        out
    }

    println!("def topics : List (List Nat × List Nat) := [");
    for count in 0..=7 {
        let expected: Vec<u8> = (1..=count).collect();
        let mut fields = Vec::new();
        for i in &expected {
            rlp::bytes(&mut fields, &[*i; 32]);
        }
        let mut log = Vec::new();
        rlp::bytes(&mut log, &[42; 20]);
        log.extend(list(&fields));
        rlp::bytes(&mut log, &[7]);
        let mut payload = vec![1, 1];
        rlp::bytes(&mut payload, &[0; BLOOM_BYTES]);
        payload.extend(list(&list(&log)));
        let mut seen = Vec::new();
        let count = read_receipt(0, &list(&payload), &[42; 20], |_, ok, topics, data| {
            assert!(ok && data == [7]);
            for t in topics {
                assert_eq!(*t, [t[0]; 32]);
                seen.push(t[0]);
            }
            Ok(())
        })
        .unwrap();
        assert_eq!(count, 1);
        println!("({expected:?}, {seen:?}),");
    }
    println!("]");
}

fn main() {
    assert_eq!(usize::BITS, 64);
    let compare = std::env::args().len() == 1;
    println!("namespace Ghost.ReceiptTrie.Observed");
    keys();
    framing();
    roots(compare);
    full_orders(compare);
    intervals(compare);
    topic_lists();
    println!("end Ghost.ReceiptTrie.Observed");
}
