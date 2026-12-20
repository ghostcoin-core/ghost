//! Reuse an earlier settled tree while still checking each new spend.
use super::*;

type Row = (Vec<Vec<u8>>, [u8; 32], [u8; 32]);

fn checked_rows(sampler: &mut HeaderSampler, entries: &[Row]) -> (ProvenChain, Vec<Block>) {
    let mut branch = Branch::genesis();
    let mut blocks = Vec::new();
    for (receipts, data, markers) in entries {
        branch.empty(1, 1);
        let draft = branch.drafts.last_mut().unwrap();
        draft.data_root = *data;
        draft.data_markers = *markers;
        draft.receipts_root = receipts_root(receipts);
        branch.blocks.last_mut().unwrap().hash = draft.hash();
        blocks.push((draft.rlp(), receipts.clone()));
    }
    (
        prove(sampler, &branch, &mut StdRng::seed_from_u64(245)),
        blocks,
    )
}

fn same(chain: &ProvenChain, blocks: &[Block], height: u64, actual: &[FoundData]) {
    let expected = restore(chain, blocks, height).unwrap();
    assert_eq!(actual.len(), expected.len());
    for (a, b) in actual.iter().zip(&expected) {
        assert!(a.commit() == b.commit());
        assert_eq!(a.chain_id(), b.chain_id());
        assert_eq!(a.content_length(), b.content_length());
        assert_eq!(a.position(), b.position());
        assert_eq!(a.root(), b.root());
        assert_eq!(a.path(), b.path());
        assert_eq!(a.spent_purpose_at(chain), b.spent_purpose_at(chain));
        match (a.status_at(chain).unwrap(), b.status_at(chain).unwrap()) {
            (DataMarkerStatus::Spent { position: x }, DataMarkerStatus::Spent { position: y }) => {
                assert_eq!(x, y)
            }
            (
                DataMarkerStatus::Unspent { witness: x },
                DataMarkerStatus::Unspent { witness: y },
            ) => {
                assert_eq!(x.position, y.position);
                assert_eq!(x.low_value, y.low_value);
                assert_eq!(x.low_next_value, y.low_next_value);
                assert_eq!(x.low_next_index, y.low_next_index);
                assert_eq!(x.siblings, y.siblings);
            }
            _ => panic!("different marker status"),
        }
    }
}

fn second_spend() -> Vec<u8> {
    let marker = hex(field(COMMITS, SECOND, "marker"));
    let topics = [tagged("ghost/data-reveal-receipt/v1", &[]), marker];
    let mut data = [5; 21];
    data[0] = 2;
    receipt(1, &[log(DATA_TREE_ACCOUNT, &topics, &data)])
}

#[test]
fn first_match_new_siblings_and_changed_spend_purposes_match_whole_history() {
    let mut sampler = sampler();
    let mut rng = StdRng::seed_from_u64(825);
    let k = holder();
    let a = example(EXAMPLE, &mut rng);
    let b = example(SECOND, &mut rng);
    let first = data_root(std::slice::from_ref(&a));
    let second = data_root(&[a.clone(), b.clone(), a.clone()]);
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    let one = hex(field(TREES, "marker-set-one-marker", "root"));
    let both = hex(field(TREES, "marker-set-two-markers", "root"));
    let mut entries = vec![
        (vec![], data_root(&[]), empty),
        (vec![receipt(1, &[commit(0, &a)])], first, empty),
        (vec![], first, empty),
        (
            vec![receipt(1, &[commit(1, &b), commit(2, &a)])],
            second,
            empty,
        ),
        (vec![spend(1)], second, one),
        (vec![], second, one),
        (vec![second_spend()], second, both),
        (vec![], second, both),
        (vec![], second, both),
    ];
    let (base, blocks) = checked_rows(&mut sampler, &entries[..3]);
    assert!(matches!(
        restore(&base, &blocks, 1),
        Err(DataHistoryError::Restore(Error::NoMatch))
    ));
    let (mut session, first) = base.begin_data_recovery(&k, CHAIN_ID, 1, blocks).unwrap();
    assert!(first.is_empty());
    for end in 4..=entries.len() {
        let (chain, blocks) = checked_rows(&mut sampler, &entries[..end]);
        let height = end as u64 - 2;
        let skip = session.first_height() as usize - 1;
        assert_eq!(skip, end - 3);
        let mut count = 0;
        let input = blocks.iter().skip(skip).map(|(h, r)| {
            count += 1;
            (h, r)
        });
        let records = session.refresh(&chain, height, input).unwrap();
        assert_eq!(count, 3);
        same(&chain, &blocks, height, &records);
        assert_eq!(
            records[0].spent_purpose_at(&chain).unwrap(),
            (end >= 5).then_some(DataPurpose::Reveal)
        );
        if end >= 6 {
            assert_eq!(records.len(), 2);
            assert_eq!(
                records[1].spent_purpose_at(&chain).unwrap(),
                (end >= 7).then_some(DataPurpose::Revoke)
            );
        }
        let repeat = session
            .refresh(&chain, height, blocks[end - 2..].iter().cloned())
            .unwrap();
        same(&chain, &blocks, height, &repeat);
    }
    entries[4].0 = vec![spend(2)];
    let (fork, replacement) = checked_rows(&mut sampler, &entries);
    // Even with the original roots the earlier spend purpose is different.
    assert!(matches!(
        session.refresh(&fork, 7, replacement.into_iter().skip(7)),
        Err(DataHistoryError::Chain { .. })
    ));
}

#[test]
fn errors_and_interrupted_updates_do_not_advance_or_damage_the_saved_set() {
    let k = holder();
    let mut sampler = sampler();
    let a = example(EXAMPLE, &mut StdRng::seed_from_u64(879));
    let root = data_root(std::slice::from_ref(&a));
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    let one = hex(field(TREES, "marker-set-one-marker", "root"));
    let initial = vec![
        (vec![receipt(1, &[commit(0, &a)])], root, empty),
        (vec![], root, empty),
        (vec![], root, empty),
    ];
    let (old, blocks) = checked_rows(&mut sampler, &initial);
    let (mut session, original) = old.begin_data_recovery(&k, CHAIN_ID, 1, blocks).unwrap();
    let mut paid = initial;
    paid[2] = (vec![spend(1)], root, one);
    paid.resize(11, (vec![], root, one));
    let (chain, blocks) = checked_rows(&mut sampler, &paid);
    assert!(chain.linked_from() > 2);
    let suffix = &blocks[1..];
    assert!(matches!(
        session.refresh(&chain, 10, suffix.iter().cloned()),
        Err(DataHistoryError::Restore(Error::NoSettledRoot))
    ));
    assert!(matches!(
        session.refresh(&chain, 9, suffix[..9].iter().cloned()),
        Err(DataHistoryError::Chain { .. })
    ));
    let mut missing = suffix.to_vec();
    missing[1].1.clear();
    assert!(matches!(
        session.refresh(&chain, 9, missing),
        Err(DataHistoryError::Block {
            height: 3,
            source: ReceiptError::RootMismatch
        })
    ));
    let interrupted = suffix.iter().cloned().enumerate().map(|(n, item)| {
        assert!(n < 9, "block source interrupted");
        item
    });
    let stopped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = session.refresh(&chain, 9, interrupted);
    }));
    assert!(stopped.is_err());
    let mut duplicate = paid.clone();
    duplicate[9].0.push(spend(2));
    let (bad, input) = checked_rows(&mut sampler, &duplicate);
    assert!(matches!(
        session.refresh(&bad, 9, input.into_iter().skip(1)),
        Err(DataHistoryError::Restore(Error::Markers(
            DataMarkerError::Invalid(ghost_client::lookup::InsertError::Duplicate)
        )))
    ));
    for index in [1, 9] {
        for marker in [false, true] {
            let mut changed = paid.clone();
            if marker {
                changed[index].2 = [1; 32];
            } else {
                changed[index].1 = [2; 32];
            }
            let (bad, input) = checked_rows(&mut sampler, &changed);
            let expected = if marker {
                Error::Markers(DataMarkerError::Root)
            } else {
                Error::InvalidTree
            };
            assert_eq!(
                session.refresh(&bad, 9, input.into_iter().skip(1)).err(),
                Some(DataHistoryError::Restore(expected))
            );
            assert_eq!(session.first_height(), 2);
        }
    }
    let restored = session.refresh(&chain, 9, suffix.iter().cloned()).unwrap();
    same(&chain, &blocks, 9, &restored);
    assert_eq!(session.first_height(), 10);
    assert_eq!(
        original[0].spent_purpose_at(&chain),
        Err(DataMarkerError::WrongTip)
    );
    assert!(matches!(
        session.refresh(&chain, 8, blocks.into_iter().skip(9)),
        Err(DataHistoryError::Chain { .. })
    ));
}

#[test]
fn a_bad_private_note_does_not_change_the_requested_range() {
    let mut sampler = sampler();
    let a = example(EXAMPLE, &mut StdRng::seed_from_u64(483));
    let mut bad = a.clone();
    bad.salt = Some(Salt::from_bytes([0x91; 16]));
    let root = data_root(std::slice::from_ref(&a));
    let both = data_root(&[a.clone(), bad.clone()]);
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    let entries = [
        (vec![receipt(1, &[commit(0, &a)])], root, empty),
        (vec![receipt(1, &[commit(1, &bad)])], both, empty),
        (vec![], both, empty),
        (vec![], both, empty),
    ];
    let (before, blocks) = checked_rows(&mut sampler, &entries[..3]);
    let (later, all) = checked_rows(&mut sampler, &entries);
    let k = holder();
    let other = key();
    for (bearer, id, matching) in [
        (&k, CHAIN_ID, true),
        (&other, CHAIN_ID, false),
        (&k, CHAIN_ID + 1, false),
    ] {
        let (mut session, found) = before
            .begin_data_recovery(bearer, id, 1, blocks.iter().cloned())
            .unwrap();
        assert_eq!(found.len(), usize::from(matching));
        let mut read = 0;
        let input = all[1..].iter().cloned().inspect(|_| read += 1);
        let result = session.refresh(&later, 2, input);
        assert_eq!(read, 3);
        if matching {
            assert_eq!(
                result.err(),
                Some(DataHistoryError::Restore(Error::LeafMismatch))
            );
            assert_eq!(session.first_height(), 2);
            let old = session
                .refresh(&later, 1, all[1..].iter().cloned())
                .unwrap();
            same(&later, &all, 1, &old);
        } else {
            assert!(result.unwrap().is_empty());
        }
    }
}
