//! Complete coin histories, independent of the caller-supplied leaf helpers.
use super::*;
use ghost_client::lookup::InsertError;
use ghost_client::receipts::{COIN_TREE_ACCOUNT, ReceiptError, receipts_root};
use ghost_client::{
    CoinCommit, CoinHistory, CoinHistoryError as Error, CoinStatus, DiscardReason, HeaderRoot,
    RecoveredCoin, Salt,
};
use ghost_proofs::merkle_root;
use std::cell::Cell;

#[path = "coin_refresh.rs"]
mod refresh;
#[path = "coin_spend.rs"]
mod spend;

type Block = (Vec<u8>, Vec<Vec<u8>>);

#[derive(Clone, Copy)]
struct Event {
    coin: CoinCommit,
    amount: Amount,
    note: [u8; NOTE_BYTES],
    input: Option<Marker>,
}

fn event(key: &PhantomKey, number: u64, amount: u128, seed: u64, input: Option<Marker>) -> Event {
    let mut rng = StdRng::seed_from_u64(seed);
    let amount = Amount::new(amount).unwrap();
    let coin = key
        .salted_coin_commit(number, amount, Rule::EMPTY, &mut rng)
        .unwrap();
    let note = encrypt_note(
        &key.note_key(),
        CHAIN_ID,
        &coin.commitment,
        &NoteContents::salted_coin(number, amount, Rule::EMPTY, coin.salt),
        &Capsule::empty(),
        &mut rng,
    );
    Event {
        coin,
        amount,
        note,
        input,
    }
}

impl Event {
    fn log(&self, position: u32) -> Vec<u8> {
        let mut data = vec![0; 4];
        data.extend(position.to_be_bytes());
        data.extend(self.coin.commitment.as_bytes());
        let topics = if let Some(marker) = self.input {
            data.extend(self.note);
            data.extend([3; 20]);
            data.extend([0; 32]);
            vec![tagged("ghost/reveal-receipt/v1", &[]), *marker.as_bytes()]
        } else {
            data.extend(self.amount.to_bytes());
            data.extend(self.note);
            data.extend(self.coin.salt.as_bytes());
            vec![tagged("ghost/commit-receipt/v1", &[])]
        };
        log(COIN_TREE_ACCOUNT, &topics, &data)
    }
}

struct History {
    branch: Branch,
    receipts: Vec<Vec<Vec<u8>>>,
}

impl History {
    fn new(entries: &[Vec<Event>]) -> Self {
        let mut branch = Branch::genesis();
        let mut receipts = Vec::new();
        let mut position = 0u32;
        for batch in entries {
            let mut contents = Contents::default();
            let mut block = Vec::new();
            for event in batch {
                contents
                    .coins
                    .push((tag((position % 251 + 1) as u8), event.coin.commitment));
                if let Some(marker) = event.input {
                    contents
                        .spends
                        .push((*marker.as_bytes(), Some(u64::from(position))));
                }
                block.push(receipt(1, &[event.log(position)]));
                position += 1;
            }
            branch.push(1, contents);
            receipts.push(block);
        }
        Self { branch, receipts }
    }

    fn check(&mut self, sampler: &mut HeaderSampler) -> (ProvenChain, Vec<Block>) {
        let mut parent = self.branch.drafts[0].hash();
        let mut blocks = Vec::new();
        for (draft, receipts) in self.branch.drafts.iter_mut().skip(1).zip(&self.receipts) {
            draft.parent = parent;
            draft.receipts_root = receipts_root(receipts);
            parent = draft.hash();
            blocks.push((draft.rlp(), receipts.clone()));
        }
        let proof = prove(sampler, &self.branch, &mut StdRng::seed_from_u64(4911));
        (proof, blocks)
    }
}

fn recover(chain: &ProvenChain, key: &PhantomKey, blocks: &[Block]) -> Result<CoinHistory, Error> {
    chain.restore_coins_from_receipts(key, CHAIN_ID, blocks.iter().map(|(h, r)| (h, r)))
}

fn state(entry: &RecoveredCoin, chain: &ProvenChain) -> CoinStatus {
    let status = entry.status_at(chain, CHAIN_ID).unwrap();
    let owned = entry.owned_at(chain, CHAIN_ID).unwrap();
    if let CoinStatus::Settled(header) = status {
        let (root, coin) = owned.unwrap();
        assert_eq!(root, header);
        assert_eq!(coin.position, entry.coin().position);
        assert_eq!(coin.amount, entry.coin().amount);
        assert!(coin.salt == entry.coin().salt);
        assert_eq!(
            merkle_root(
                CoinTree::Coin,
                entry.coin().commitment.as_bytes(),
                coin.position,
                &coin.path
            ),
            root.root
        );
    } else {
        assert!(owned.is_none());
    }
    status
}

fn header(chain: &ProvenChain, height: u64) -> HeaderRoot {
    HeaderRoot {
        height,
        root: chain.recovery_roots_at(height).unwrap().coin_tree_root,
    }
}

#[test]
fn multiple_coins_partial_remainders_and_a_claim_follow_their_own_tip() {
    let mut sampler = sampler();
    let a = key();
    let b = PhantomKey::generate(KeyFormat::Words, &mut StdRng::seed_from_u64(1891));
    let first = event(&a, 0, 30, 1, None);
    let separate = event(&a, 0, 19, 2, None);
    let other = event(&b, 0, 15, 3, None);
    let remainder = event(&a, 1, 17, 4, Some(first.coin.marker));
    let claim = event(&b, 0, 14, 5, Some(remainder.coin.marker));
    let another = event(&a, 2, 12, 6, Some(remainder.coin.marker));

    let mut entries = vec![
        vec![other, first, separate, first],
        vec![],
        vec![],
        vec![remainder],
    ];
    let mut initial = History::new(&entries);
    let (early, blocks) = initial.check(&mut sampler);
    let history = recover(&early, &a, &blocks).unwrap();
    let coins = history.coins();
    assert_eq!(coins.len(), 3);
    assert_eq!(
        coins.iter().map(|e| e.coin().position).collect::<Vec<_>>(),
        [1, 2, 4]
    );
    assert_eq!(state(&coins[0], &early), CoinStatus::Spent);
    assert_eq!(
        state(&coins[1], &early),
        CoinStatus::Settled(header(&early, 2))
    );
    assert_eq!(state(&coins[2], &early), CoinStatus::Waiting);
    assert_eq!(coins[2].block(), header(&early, 4));
    assert_eq!(coins[2].coin().amount.wei(), 17);
    assert_eq!(coins[2].coin().number, 1);
    assert!(history.discarded().is_empty());
    assert!(matches!(
        coins[1].owned_at(&early, CHAIN_ID + 1),
        Err(Error::WrongContext)
    ));

    entries.extend([vec![], vec![], vec![claim], vec![], vec![]]);
    let (paid, blocks) = History::new(&entries).check(&mut sampler);
    assert!(paid.first_height() > 1);
    assert_eq!(
        coins[1].status_at(&paid, CHAIN_ID),
        Err(Error::WrongContext)
    );
    let original = recover(&paid, &a, &blocks).unwrap();
    assert_eq!(state(&original.coins()[2], &paid), CoinStatus::Spent);
    let claimed = recover(&paid, &b, &blocks).unwrap();
    assert_eq!(claimed.coins().len(), 2);
    assert_eq!(claimed.coins()[1].coin().number, 0);
    assert_eq!(claimed.coins()[1].coin().amount.wei(), 14);
    assert_eq!(
        state(&claimed.coins()[1], &paid),
        CoinStatus::Settled(header(&paid, 7))
    );

    // A competing spend in a replacement block leaves a different owner.
    entries[6] = vec![another];
    let (fork, replacement) = History::new(&entries).check(&mut sampler);
    assert_eq!(paid.tip_height(), fork.tip_height());
    assert!(matches!(
        claimed.coins()[1].owned_at(&fork, CHAIN_ID),
        Err(Error::WrongContext)
    ));
    assert!(matches!(
        recover(&paid, &b, &replacement),
        Err(Error::Chain { .. })
    ));
    let fresh = recover(&fork, &a, &replacement).unwrap();
    assert_eq!(state(&fresh.coins()[2], &fork), CoinStatus::Spent);
    assert_eq!(
        state(&fresh.coins()[3], &fork),
        CoinStatus::Settled(header(&fork, 7))
    );
    assert_eq!(recover(&fork, &b, &replacement).unwrap().coins().len(), 1);
    entries[6].clear();
    let (unspent, blocks) = History::new(&entries).check(&mut sampler);
    let returned = recover(&unspent, &a, &blocks).unwrap();
    assert_eq!(
        state(&returned.coins()[2], &unspent),
        CoinStatus::Settled(header(&unspent, 7))
    );
}

#[test]
fn full_payment_is_spent_and_its_zero_remainder_has_no_spend_path() {
    let mut sampler = sampler();
    let a = key();
    let old = event(&a, 0, 12, 1, None);
    let empty = event(&a, 1, 0, 2, Some(old.coin.marker));
    let mut history = History::new(&[vec![old], vec![], vec![], vec![empty], vec![], vec![]]);
    let (proof, blocks) = history.check(&mut sampler);
    let owned = recover(&proof, &a, &blocks).unwrap();
    assert_eq!(owned.coins().len(), 2);
    assert_eq!(state(&owned.coins()[0], &proof), CoinStatus::Spent);
    assert_eq!(state(&owned.coins()[1], &proof), CoinStatus::Empty);
}

#[test]
fn missing_substituted_extra_or_disconnected_history_never_returns_a_balance() {
    let mut sampler = sampler();
    let a = key();
    let first = event(&a, 0, 70, 91, None);
    let second = event(&a, 0, 41, 92, None);
    let change = event(&a, 1, 25, 93, Some(first.coin.marker));
    let mut history = History::new(&[
        vec![first, second],
        vec![],
        vec![],
        vec![],
        vec![],
        vec![],
        vec![],
        vec![],
        vec![change],
    ]);
    let (chain, blocks) = history.check(&mut sampler);
    assert!(chain.first_height() > 2);
    assert!(recover(&chain, &a, &blocks).is_ok());
    for i in 0..blocks.len() {
        let mut missing = blocks.clone();
        missing.remove(i);
        assert!(matches!(
            recover(&chain, &a, &missing),
            Err(Error::Chain { .. })
        ));
        let mut extra = blocks.clone();
        extra.insert(i, blocks[i].clone());
        assert!(matches!(
            recover(&chain, &a, &extra),
            Err(Error::Chain { .. })
        ));
    }
    let mut wrong = blocks.clone();
    wrong[0].1.reverse();
    assert!(matches!(
        recover(&chain, &a, &wrong),
        Err(Error::Block {
            height: 1,
            source: ReceiptError::RootMismatch
        })
    ));
    let mut missing = blocks.clone();
    missing.last_mut().unwrap().1.clear();
    assert!(matches!(
        recover(&chain, &a, &missing),
        Err(Error::Block {
            height: 9,
            source: ReceiptError::RootMismatch
        })
    ));
    let mut early = blocks.clone();
    let mut changed = history.branch.drafts[1].clone();
    changed.branch ^= 1;
    early[0].0 = changed.rlp();
    assert!(matches!(
        recover(&chain, &a, &early),
        Err(Error::Chain { height: 2 })
    ));
    let mut malformed = blocks.clone();
    malformed[0].0.push(0);
    assert!(matches!(
        recover(&chain, &a, &malformed),
        Err(Error::Block {
            height: 1,
            source: ReceiptError::Header(_)
        })
    ));

    let found = recover(&chain, &a, &blocks).unwrap();
    let mut other = HeaderSampler::new(
        &history.branch.drafts[0].rlp(),
        ChainParams {
            future_drift: CHAIN.future_drift + 1,
            ..CHAIN
        },
        SampleSettings {
            tail_headers: TAIL,
            check: HeaderCheck::Sampled {
                attacker_ratio: 0.5,
                assurance_bits: 4.0,
            },
        },
    )
    .unwrap();
    let (different, _) = history.check(&mut other);
    assert_eq!(chain.tip_hash(), different.tip_hash());
    assert!(matches!(
        found.coins()[1].owned_at(&different, CHAIN_ID),
        Err(Error::WrongContext)
    ));
}

#[test]
fn every_header_agrees_with_the_appends_and_spends_even_when_the_tree_is_quiet() {
    let mut sampler = sampler();
    let a = key();
    let first = event(&a, 0, 70, 21, None);
    let payment = event(&a, 1, 26, 22, Some(first.coin.marker));
    let entries = [vec![first], vec![], vec![], vec![payment], vec![]];
    let check = |mut h: History, sampler: &mut HeaderSampler| {
        let (chain, blocks) = h.check(sampler);
        recover(&chain, &a, &blocks).err().unwrap()
    };
    let mut wrong = History::new(&entries);
    wrong.branch.drafts[2].roots.coin_tree_root[0] ^= 1;
    assert_eq!(
        check(wrong, &mut sampler),
        Error::Root {
            height: 2,
            tree: TreeRoot::CoinTree
        }
    );

    let mut wrong = History::new(&entries);
    wrong.branch.drafts[4].roots.coin_marker_root = CoinMarkerSet::genesis_root();
    assert_eq!(
        check(wrong, &mut sampler),
        Error::Root {
            height: 4,
            tree: TreeRoot::CoinMarker
        }
    );

    let mut wrong = History::new(&entries);
    let mut markers = CoinMarkerSet::new();
    markers
        .insert(*first.coin.marker.as_bytes(), Some(0))
        .unwrap();
    wrong.branch.drafts[5].roots.coin_marker_root = markers.root();
    assert_eq!(
        check(wrong, &mut sampler),
        Error::Root {
            height: 5,
            tree: TreeRoot::CoinMarker
        }
    );

    let mut repeated = History::new(&entries);
    repeated.receipts[4].push(receipt(1, &[payment.log(2)]));
    assert_eq!(
        check(repeated, &mut sampler),
        Error::Marker {
            height: 5,
            source: InsertError::Duplicate
        }
    );
    let mut skipped = History::new(&entries);
    skipped.receipts[3][0] = receipt(1, &[payment.log(2)]);
    assert_eq!(
        check(skipped, &mut sampler),
        Error::Block {
            height: 4,
            source: ReceiptError::RecordSequence {
                tree_index: 0,
                position: 2
            }
        }
    );
    let mut failed = History::new(&entries);
    failed.receipts[3][0] = receipt(0, &[payment.log(1)]);
    assert!(matches!(
        check(failed, &mut sampler),
        Error::Block {
            height: 4,
            source: ReceiptError::CoinLog { .. }
        }
    ));
}

#[test]
fn private_results_and_conflicts_consume_the_same_public_blocks() {
    let mut sampler = sampler();
    let a = key();
    let other = PhantomKey::generate(KeyFormat::Words, &mut StdRng::seed_from_u64(55));
    let first = event(&a, 0, 70, 41, None);
    let mut wrong_value = first;
    wrong_value.amount = Amount::new(69).unwrap();
    let mut wrong_salt = first;
    wrong_salt.coin.salt = Salt::from_bytes([0; 16]);
    let mut conflict = event(&a, 0, 61, 42, None);
    conflict.coin = a
        .coin_commit_with_salt(0, conflict.amount, Rule::EMPTY, first.coin.salt)
        .unwrap();
    conflict.note = encrypt_note(
        &a.note_key(),
        CHAIN_ID,
        &conflict.coin.commitment,
        &NoteContents::salted_coin(0, conflict.amount, Rule::EMPTY, conflict.coin.salt),
        &Capsule::empty(),
        &mut StdRng::seed_from_u64(47),
    );
    assert!(conflict.coin.marker == first.coin.marker);
    let prefix = [vec![first, wrong_salt, wrong_value], vec![], vec![]];
    let (base, before) = History::new(&prefix).check(&mut sampler);
    for last in [first, conflict] {
        let entries = [
            vec![first, wrong_salt, wrong_value],
            vec![last],
            vec![],
            vec![],
        ];
        let (chain, blocks) = History::new(&entries).check(&mut sampler);
        for (holder, matching) in [(&a, true), (&other, false)] {
            let read = Cell::new(0);
            let stream = blocks.iter().map(|(h, r)| {
                read.set(read.get() + 1);
                (h, r)
            });
            let result = chain.restore_coins_from_receipts(holder, CHAIN_ID, stream);
            assert_eq!(read.get(), blocks.len());
            let (mut session, _) = base
                .begin_coin_recovery(holder, CHAIN_ID, before.iter().cloned())
                .unwrap();
            assert_eq!(session.first_height(), 2);
            read.set(0);
            let suffix = blocks[1..].iter().map(|(h, r)| {
                read.set(read.get() + 1);
                (h, r)
            });
            let fresh = session.refresh(&chain, suffix);
            assert_eq!(read.get(), blocks.len() - 1);
            assert_eq!(fresh.as_ref().err(), result.as_ref().err());
            if let Ok(history) = &fresh {
                assert_eq!(history.coins().len(), usize::from(matching));
                assert!(history.discarded() == result.as_ref().ok().unwrap().discarded());
            } else {
                assert_eq!(session.first_height(), 2);
                session.refresh(&base, before[1..].iter().cloned()).unwrap();
            }
            if !matching {
                let result = result.unwrap();
                assert!(result.coins().is_empty() && result.discarded().is_empty());
            } else if last.coin.commitment == first.coin.commitment {
                let result = result.unwrap();
                assert_eq!(result.coins().len(), 1);
                assert_eq!(result.discarded().len(), 2);
                for (i, (tree, note)) in result.discarded().iter().enumerate() {
                    assert_eq!(
                        (*tree, note.position, note.reason),
                        (0, i as u32 + 1, DiscardReason::LeafMismatch)
                    );
                }
            } else {
                assert!(matches!(result, Err(Error::ConflictingMarker)));
            }
        }
    }
}

#[test]
fn empty_history_and_the_first_settlement_boundary() {
    let mut sampler = sampler();
    let a = key();
    let (genesis, blocks) = History::new(&[]).check(&mut sampler);
    let history = recover(&genesis, &a, &blocks).unwrap();
    assert!(history.coins().is_empty() && history.discarded().is_empty());

    let first = event(&a, 0, 70, 93, None);
    let mut entries = Vec::from([vec![first]]);
    for age in 0..=3 {
        let (chain, blocks) = History::new(&entries).check(&mut sampler);
        let history = recover(&chain, &a, &blocks).unwrap();
        assert_eq!(history.coins().len(), 1);
        let status = state(&history.coins()[0], &chain);
        if age < 2 {
            assert_eq!(status, CoinStatus::Waiting);
        } else {
            assert_eq!(status, CoinStatus::Settled(header(&chain, age - 1)));
        }
        let different = chain
            .restore_coins_from_receipts(&a, CHAIN_ID + 1, blocks)
            .unwrap();
        assert!(different.coins().is_empty() && different.discarded().is_empty());
        entries.push(Vec::new());
    }
}

#[test]
fn both_short_and_policy_reveal_logs_recover_from_the_checked_bytes() {
    use ghost_client::encrypt_note_v2;

    struct Once<T>(T, Cell<bool>);
    impl<T> AsRef<[T]> for Once<Vec<T>> {
        fn as_ref(&self) -> &[T] {
            assert!(!self.1.replace(true));
            &self.0
        }
    }

    let mut sampler = sampler();
    let k = key();
    let first = event(&k, 0, 96, 61, None);
    let next = event(&k, 1, 49, 62, Some(first.coin.marker));
    let short = encrypt_note_v2(
        &k.note_key(),
        CHAIN_ID,
        &next.coin.commitment,
        &NoteContents::salted_coin(1, next.amount, Rule::EMPTY, next.coin.salt),
        &mut StdRng::seed_from_u64(63),
    );
    for policy in [false, true] {
        let mut history = History::new(&[vec![first], vec![], vec![], vec![next], vec![], vec![]]);
        let mut data = vec![0; 4];
        data.extend(1u32.to_be_bytes());
        data.extend(next.coin.commitment.as_bytes());
        let topic = if policy {
            data.extend(next.note);
            data.extend([3; 20]);
            data.extend([0; 32]);
            data.extend([4; 32]);
            "ghost/policy-reveal-receipt/v1"
        } else {
            data.extend(short);
            data.extend([3; 20]);
            data.extend([0; 32]);
            "ghost/reveal-receipt/v1"
        };
        let topics = [tagged(topic, &[]), *first.coin.marker.as_bytes()];
        history.receipts[3][0] = receipt(1, &[log(COIN_TREE_ACCOUNT, &topics, &data)]);
        let (proof, blocks) = history.check(&mut sampler);
        let blocks = blocks.into_iter().map(|(h, r)| {
            let receipts = r
                .into_iter()
                .map(|bytes| Once(bytes, Cell::new(false)))
                .collect::<Vec<_>>();
            (Once(h, Cell::new(false)), Once(receipts, Cell::new(false)))
        });
        let found = proof
            .restore_coins_from_receipts(&k, CHAIN_ID, blocks)
            .unwrap();
        assert_eq!(found.coins().len(), 2);
        assert_eq!(state(&found.coins()[0], &proof), CoinStatus::Spent);
        assert_eq!(
            state(&found.coins()[1], &proof),
            CoinStatus::Settled(header(&proof, 4))
        );
        assert!(found.coins()[1].coin().commitment == next.coin.commitment);
    }
}
