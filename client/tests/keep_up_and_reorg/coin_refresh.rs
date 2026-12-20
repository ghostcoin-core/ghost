//! An in-memory replay must agree with starting from genesis.
use super::*;

fn same(chain: &ProvenChain, key: &PhantomKey, blocks: &[Block], result: &CoinHistory) {
    let full = recover(chain, key, blocks).unwrap();
    assert!(result.discarded() == full.discarded());
    assert_eq!(result.coins().len(), full.coins().len());
    for (left, right) in result.coins().iter().zip(full.coins()) {
        assert!(left.coin() == right.coin());
        assert_eq!(left.block(), right.block());
        assert_eq!(state(left, chain), state(right, chain));
        if let Some((_, current)) = left.owned_at(chain, CHAIN_ID).unwrap() {
            let (_, expected) = right.owned_at(chain, CHAIN_ID).unwrap().unwrap();
            assert_eq!(current.path, expected.path);
        }
    }
}

#[test]
fn from_genesis_through_new_siblings_duplicates_spends_and_replacements() {
    let mut sampler = sampler();
    let k = key();
    let first = event(&k, 0, 30, 1, None);
    let other = event(&k, 0, 40, 2, None);
    let change = event(&k, 1, 7, 3, Some(first.coin.marker));
    let empty = event(&k, 2, 0, 4, Some(change.coin.marker));
    let mut bad = other;
    bad.amount = Amount::new(34).unwrap();
    let mut entries = vec![
        vec![first, bad],
        vec![],
        vec![other, first],
        vec![change],
        vec![],
        vec![],
        vec![empty],
        vec![],
    ];

    let (genesis, none) = History::new(&[]).check(&mut sampler);
    let (mut session, initial) = genesis.begin_coin_recovery(&k, CHAIN_ID, none).unwrap();
    assert!(initial.coins().is_empty());
    for end in 1..=entries.len() {
        let (chain, blocks) = History::new(&entries[..end]).check(&mut sampler);
        let skip = end.saturating_sub(3);
        assert_eq!(session.first_height(), skip as u64 + 1);
        let mut count = 0;
        let stream = blocks[skip..].iter().map(|(h, r)| {
            count += 1;
            (h, r)
        });
        let result = session.refresh(&chain, stream).unwrap();
        assert_eq!(count, end.min(3));
        same(&chain, &k, &blocks, &result);
        assert_eq!(result.discarded().len(), 1);
        if end == entries.len() {
            assert_eq!(state(&result.coins()[2], &chain), CoinStatus::Spent);
            assert_eq!(state(&result.coins()[3], &chain), CoinStatus::Empty);
        }
    }
    assert_eq!(session.first_height(), 7);
    // A same-height replacement removes the most recent spend.
    entries[6].clear();
    let (chain, blocks) = History::new(&entries).check(&mut sampler);
    for _ in 0..2 {
        let result = session
            .refresh(&chain, blocks[6..].iter().cloned())
            .unwrap();
        same(&chain, &k, &blocks, &result);
        assert_eq!(result.coins().len(), 3);
        assert_eq!(
            state(&result.coins()[2], &chain),
            CoinStatus::Settled(header(&chain, 6))
        );
    }
}

#[test]
fn rejected_or_interrupted_suffix_keeps_the_original_prefix_for_retry() {
    let mut sampler = sampler();
    let k = key();
    let first = event(&k, 0, 30, 1, None);
    let change = event(&k, 1, 25, 2, Some(first.coin.marker));
    let next = event(&k, 2, 20, 3, Some(change.coin.marker));
    let mut entries = vec![vec![first], vec![], vec![], vec![], vec![]];
    let (old, blocks) = History::new(&entries).check(&mut sampler);
    let (mut session, original) = old.begin_coin_recovery(&k, CHAIN_ID, blocks).unwrap();
    assert_eq!(session.first_height(), 4);

    entries[3].push(change);
    entries.extend([vec![], vec![next], vec![], vec![]]);
    entries.resize(14, vec![]);
    let (chain, all) = History::new(&entries).check(&mut sampler);
    // This time even the first new header lies before the checked tail.
    assert!(chain.linked_from() > 4);
    let suffix = &all[3..];
    assert!(matches!(
        session.refresh(&chain, suffix[1..].iter().cloned()),
        Err(Error::Chain { .. })
    ));
    assert!(matches!(
        session.refresh(&chain, suffix[..10].iter().cloned()),
        Err(Error::Chain { .. })
    ));
    let mut altered = suffix.to_vec();
    altered.last_mut().unwrap().1 = all[0].1.clone();
    assert!(matches!(
        session.refresh(&chain, altered),
        Err(Error::Block { height: 14, .. })
    ));

    let interrupted = suffix.iter().cloned().enumerate().map(|(i, block)| {
        assert!(i < 10, "interrupted block source");
        block
    });
    let stopped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = session.refresh(&chain, interrupted);
    }));
    assert!(stopped.is_err());
    let mut deep = entries.clone();
    deep[1].push(event(&k, 0, 20, 9, None));
    let (fork, replacement) = History::new(&deep).check(&mut sampler);
    assert!(matches!(
        session.refresh(&fork, replacement.into_iter().skip(3)),
        Err(Error::Chain { height: 4 })
    ));
    let mut broken = History::new(&entries);
    broken.branch.drafts[13].roots.coin_marker_root = CoinMarkerSet::genesis_root();
    let (wrong, receipts) = broken.check(&mut sampler);
    assert!(matches!(
        session.refresh(&wrong, receipts.into_iter().skip(3)),
        Err(Error::Root {
            height: 13,
            tree: TreeRoot::CoinMarker
        })
    ));
    assert_eq!(session.first_height(), 4);
    let result = session.refresh(&chain, suffix.iter().cloned()).unwrap();
    same(&chain, &k, &all, &result);
    assert_eq!(session.first_height(), 13);
    assert_eq!(
        original.coins()[0].status_at(&chain, CHAIN_ID),
        Err(Error::WrongContext)
    );
    assert!(matches!(
        session.refresh(&old, Vec::<Block>::new()),
        Err(Error::WrongContext)
    ));
    let result = session.refresh(&chain, all[12..].iter().cloned()).unwrap();
    same(&chain, &k, &all, &result);
}
