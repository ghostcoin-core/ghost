//! Verify the receipt path independently of the supplied-leaf interface.
use super::*;
use ghost_client::receipts::{DATA_TREE_ACCOUNT, ReceiptError, receipts_root};
use ghost_client::{DataHistoryError, DataPurpose, FoundData};

#[path = "data_authorization.rs"]
mod authorization;
#[path = "data_fields.rs"]
mod fields;
#[path = "data_hold.rs"]
mod hold;

type Block = (Vec<u8>, Vec<Vec<u8>>);

fn bytes(value: &[u8]) -> Vec<u8> {
    if value.len() == 1 && value[0] < 128 {
        return value.to_vec();
    }
    [rlp_length(value.len(), 0x80), value.to_vec()].concat()
}

fn list(items: &[Vec<u8>]) -> Vec<u8> {
    let body = items.concat();
    [rlp_length(body.len(), 0xc0), body].concat()
}

fn log(address: [u8; 20], topics: &[[u8; 32]], data: &[u8]) -> Vec<u8> {
    let topics: Vec<_> = topics.iter().map(|t| t.to_vec()).collect();
    list(&[bytes(&address), rlp_list(&topics), bytes(data)])
}

fn receipt(status: u64, logs: &[Vec<u8>]) -> Vec<u8> {
    list(&[bytes(&int(status)), bytes(&int(21_000)), bytes(&[0; 256]), list(logs)])
}

fn commit(position: u32, leaf: &TreeLeaf) -> Vec<u8> {
    let data = [
        &0u32.to_be_bytes()[..],
        &position.to_be_bytes(),
        leaf.commitment.as_bytes(),
        &leaf.note,
        leaf.salt.as_ref().unwrap().as_bytes(),
    ]
    .concat();
    log(DATA_TREE_ACCOUNT, &[tagged("ghost/data-commit-receipt/v1", &[])], &data)
}

fn spend(purpose: u8) -> Vec<u8> {
    let marker = hex(field(COMMITS, EXAMPLE, "marker"));
    let topics = [tagged("ghost/data-reveal-receipt/v1", &[]), marker];
    let mut data = [5; 21];
    data[0] = purpose;
    let body = receipt(1, &[log(DATA_TREE_ACCOUNT, &topics, &data)]);
    [vec![0x51], body].concat()
}

fn history(
    sampler: &mut HeaderSampler,
    entries: Vec<(Vec<Vec<u8>>, [u8; 32])>,
    tip_markers: [u8; 32],
) -> (ProvenChain, Vec<Block>) {
    let mut branch = Branch::genesis();
    let mut blocks = Vec::new();
    let tip = entries.len();
    for (receipts, root) in entries {
        branch.empty(1, 1);
        let draft = branch.drafts.last_mut().unwrap();
        draft.data_root = root;
        draft.receipts_root = receipts_root(&receipts);
        draft.data_markers = if draft.number as usize == tip {
            tip_markers
        } else {
            hex(field(TREES, "marker-set-empty", "root"))
        };
        branch.blocks.last_mut().unwrap().hash = draft.hash();
        blocks.push((draft.rlp(), receipts));
    }
    (prove(sampler, &branch, &mut StdRng::seed_from_u64(780)), blocks)
}

fn restore(chain: &ProvenChain, blocks: &[Block], height: u64) -> Result<Vec<FoundData>, DataHistoryError> {
    let stream = blocks.iter().map(|(h, r)| (h.as_slice(), r.as_slice()));
    chain.restore_data_from_receipts(&holder(), CHAIN_ID, height, stream)
}

#[test]
fn receipt_history_authenticates_notes_and_distinguishes_the_two_spends() {
    let mut sampler = sampler();
    let mut rng = StdRng::seed_from_u64(607);
    let a = example(EXAMPLE, &mut rng);
    let b = example(SECOND, &mut rng);
    let root = data_root(std::slice::from_ref(&a));
    let later = data_root(&[a.clone(), b.clone()]);
    let marker_root = hex(field(TREES, "marker-set-one-marker", "root"));
    let mut alternate: Option<(ProvenChain, Vec<Block>)> = None;
    for (purpose, expected) in [(1, DataPurpose::Reveal), (2, DataPurpose::Revoke)] {
        let other = log([0xaa; 20], &[tagged("ghost/data-commit-receipt/v1", &[])], &[]);
        let entries = vec![
            (vec![receipt(1, &[other]), receipt(1, &[commit(0, &a)])], root),
            (vec![receipt(1, &[commit(1, &b)])], later),
            (vec![spend(purpose)], later),
        ];
        let (proof, blocks) = history(&mut sampler, entries, marker_root);
        let found = restore(&proof, &blocks, 1).unwrap();
        // The second leaf has not settled. The marker at the tip still counts.
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].commit().commitment, a.commitment);
        assert_eq!(found[0].root(), root);
        assert!(matches!(
            found[0].status_at(&proof),
            Ok(DataMarkerStatus::Spent { position: 1 })
        ));
        assert_eq!(found[0].spent_purpose_at(&proof).unwrap(), Some(expected));
        assert_eq!(
            restore(&proof, &blocks, 2).err(),
            Some(DataHistoryError::Restore(Error::NoSettledRoot))
        );
        if let Some((ref other, ref old)) = alternate {
            assert_eq!(found[0].spent_purpose_at(other), Err(DataMarkerError::WrongTip));
            assert!(matches!(
                restore(&proof, old, 1),
                Err(DataHistoryError::Chain { height: 3 })
            ));
        }
        // Every receipt matters, even the one with no data log.
        for height in 0..blocks.len() {
            let mut missing = blocks.clone();
            missing[height].1.remove(0);
            assert_eq!(
                restore(&proof, &missing, 1).err(),
                Some(DataHistoryError::Block {
                    height: height as u64 + 1,
                    source: ReceiptError::RootMismatch
                })
            );
        }
        let mut altered = blocks.clone();
        let mut different = a.clone();
        different.note[17] ^= 1;
        altered[0].1[1] = receipt(1, &[commit(0, &different)]);
        assert_eq!(
            restore(&proof, &altered, 1).err(),
            Some(DataHistoryError::Block {
                height: 1,
                source: ReceiptError::RootMismatch
            })
        );
        alternate = Some((proof, blocks));
    }
}

#[test]
fn even_the_prefix_outside_the_tail_must_match_and_all_heights_must_be_present() {
    let mut sampler = sampler();
    let a = example(EXAMPLE, &mut StdRng::seed_from_u64(17));
    let root = data_root(std::slice::from_ref(&a));
    let mut entries = vec![(vec![], root); 10];
    entries[0].0.push(receipt(1, &[commit(0, &a)]));
    let (proof, blocks) = history(&mut sampler, entries, hex(field(TREES, "marker-set-empty", "root")));
    assert!(proof.linked_from() > 1);
    let found = restore(&proof, &blocks, 8).unwrap();
    assert_eq!(found[0].position(), 0);
    assert_eq!(found[0].spent_purpose_at(&proof).unwrap(), None);
    assert!(matches!(
        found[0].status_at(&proof),
        Ok(DataMarkerStatus::Unspent { .. })
    ));
    assert_eq!(
        merkle_root(CoinTree::Data, a.commitment.as_bytes(), 0, found[0].path()),
        root
    );
    for i in 0..blocks.len() {
        let mut shorter = blocks.clone();
        shorter.remove(i);
        assert!(matches!(
            restore(&proof, &shorter, 8),
            Err(DataHistoryError::Chain { .. })
        ));
    }
    let mut changed = blocks.clone();
    changed[0].0[5] ^= 1;
    assert!(matches!(
        restore(&proof, &changed, 8),
        Err(DataHistoryError::Chain { .. })
    ));
    changed = blocks.clone();
    changed.swap(0, 1);
    assert!(matches!(
        restore(&proof, &changed, 8),
        Err(DataHistoryError::Chain { .. })
    ));
    changed = blocks.clone();
    changed.push(blocks.last().unwrap().clone());
    assert!(matches!(
        restore(&proof, &changed, 8),
        Err(DataHistoryError::Chain { .. })
    ));
    assert_eq!(
        proof.restore_data_from_receipts(&key(), CHAIN_ID, 8, blocks).err(),
        Some(DataHistoryError::Restore(Error::NoMatch))
    );
}

#[test]
fn authenticated_receipts_still_need_valid_records_and_both_header_roots() {
    let mut sampler = sampler();
    let a = example(EXAMPLE, &mut StdRng::seed_from_u64(808));
    let root = data_root(std::slice::from_ref(&a));
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    let markers = hex(field(TREES, "marker-set-one-marker", "root"));
    let good = receipt(1, &[commit(0, &a)]);
    let check = |s: &mut HeaderSampler, first: Vec<u8>, last, data_root, marker_root| {
        let entries = vec![(vec![first], data_root), (vec![], data_root), (last, data_root)];
        let (proof, blocks) = history(s, entries, marker_root);
        restore(&proof, &blocks, 1).err().unwrap()
    };
    for invalid in [
        receipt(0, &[commit(0, &a)]),
        receipt(1, &[log(DATA_TREE_ACCOUNT, &[], &[0; 436])]),
        receipt(
            1,
            &[log(
                DATA_TREE_ACCOUNT,
                &[tagged("ghost/data-commit-receipt/v1", &[])],
                &[0; 420],
            )],
        ),
        spend(3), // A proof code, not a receipt code.
    ] {
        assert!(matches!(
            check(&mut sampler, invalid, vec![], root, empty),
            DataHistoryError::Block {
                source: ReceiptError::DataLog { .. },
                ..
            }
        ));
    }
    assert!(matches!(
        check(&mut sampler, receipt(1, &[commit(1, &a)]), vec![], root, empty),
        DataHistoryError::Block {
            source: ReceiptError::RecordSequence { .. },
            ..
        }
    ));
    assert_eq!(
        check(&mut sampler, good.clone(), vec![], [0x55; 32], empty),
        DataHistoryError::Restore(Error::InvalidTree)
    );
    for (spends, marker_root) in [(vec![], markers), (vec![spend(1)], empty)] {
        assert_eq!(
            check(&mut sampler, good.clone(), spends, root, marker_root),
            DataHistoryError::Restore(Error::Markers(DataMarkerError::Root))
        );
    }
}

#[test]
fn a_note_error_does_not_shorten_the_bulk_read() {
    let mut a = example(EXAMPLE, &mut StdRng::seed_from_u64(809));
    let root = data_root(std::slice::from_ref(&a));
    a.salt = Some(Salt::from_bytes([0x55; 16]));
    let entries = vec![
        (vec![receipt(1, &[commit(0, &a)])], root),
        (vec![], root),
        (vec![], root),
    ];
    let (proof, blocks) = history(&mut sampler(), entries, hex(field(TREES, "marker-set-empty", "root")));
    for (k, error) in [(holder(), Error::LeafMismatch), (key(), Error::NoMatch)] {
        let mut count = 0;
        let input = blocks.iter().map(|(h, r)| (h, r)).inspect(|_| count += 1);
        let result = proof.restore_data_from_receipts(&k, CHAIN_ID, 1, input);
        assert_eq!(count, blocks.len());
        assert_eq!(result.err(), Some(DataHistoryError::Restore(error)));
    }
}
