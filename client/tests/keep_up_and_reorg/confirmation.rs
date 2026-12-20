//! Header and body fixtures check the client independently of execution.
use super::*;
use ghost_client::account::{ACCOUNT_TX_TYPE, SCHEME_ML_DSA_44};
use ghost_client::receipts::{COIN_TREE_ACCOUNT, DATA_TREE_ACCOUNT};
use ghost_client::{
    CommitFunding, CommitFundingError, CommitFundingTerms, ConfirmationError as Error, Content, V_MAX,
    WalletSeed, prepare_coin_commit, prepare_data_commit, receipts_root,
};
use std::cell::Cell;

fn terms(sender: [u8; 20]) -> CommitFundingTerms {
    CommitFundingTerms {
        chain_id: CHAIN_ID,
        genesis_hash: Branch::genesis().hash(0),
        sender,
        scheme: SCHEME_ML_DSA_44,
        nonce: 0,
        max_priority_fee_per_gas: 1_000_000,
        max_fee_per_gas: 2_000_000_000,
        debit_limit: u128::MAX,
    }
}

fn typed(status: u64, logs: &[Vec<u8>]) -> Vec<u8> {
    [vec![ACCOUNT_TX_TYPE], receipt(status, logs)].concat()
}

fn branch(tag: u8, txs: &[Vec<u8>], outcomes: &[Vec<u8>]) -> Branch {
    let mut b = Branch::genesis();
    b.empty(tag, 1);
    b.drafts[1].transactions_root = receipts_root(txs);
    b.drafts[1].receipts_root = receipts_root(outcomes);
    b
}

fn fields(request: &CommitFunding, leaf: Commitment, coin: bool) -> Vec<u8> {
    let tx = request.transaction();
    let mut data = 3u32.to_be_bytes().to_vec();
    data.extend(500u32.to_be_bytes());
    data.extend(leaf.as_bytes());
    if coin {
        data.extend(Amount::new(tx.value).unwrap().to_bytes());
    }
    data.extend(&tx.data[50..430]);
    data.extend(&tx.data[34..50]);
    data
}

struct Once<'a>(&'a [u8], Cell<bool>);
impl AsRef<[u8]> for Once<'_> {
    fn as_ref(&self) -> &[u8] {
        assert!(!self.1.replace(true));
        self.0
    }
}

#[test]
fn exact_payments_in_a_mixed_block_are_relative_to_the_selected_branch() {
    let mut rng = StdRng::seed_from_u64(18105);
    let payer = WalletSeed::generate(&mut rng).account(3);
    let choices = terms(*payer.address());
    let amount = Amount::new(V_MAX).unwrap();
    let (key, draft) = prepare_coin_commit(CHAIN_ID, amount, &mut rng).unwrap();
    let coin = draft
        .check_backup(key.format_groups().as_str(), CHAIN_ID, amount)
        .unwrap();
    let payment = coin.funding(choices).unwrap();
    let file = Content::new(vec![50, 51]);
    let (_, data) = prepare_data_commit(CHAIN_ID, &file, &mut rng).unwrap();
    let reserve = data.funding(CommitFundingTerms { nonce: 1, ..choices }).unwrap();
    let mut signer =
        |request: &CommitFunding| payer.sign(request.transaction(), request.genesis_hash(), &mut rng);
    let a = signer(&payment);
    let b = signer(&reserve);
    let sent = payment.verify(&a.envelope).unwrap();
    let other = reserve.verify(&b.envelope).unwrap();
    // Exercise both sides of the one-byte RLP key boundary.
    let mut txs: Vec<_> = (0..127).map(|i| vec![0xc1, i]).collect();
    let mut results = vec![receipt(1, &[]); 127];
    for (tx, account, tag, bytes) in [
        (
            a.envelope,
            COIN_TREE_ACCOUNT,
            "ghost/commit-receipt/v1",
            fields(&payment, coin.leaf(), true),
        ),
        (
            b.envelope,
            DATA_TREE_ACCOUNT,
            "ghost/data-commit-receipt/v1",
            fields(&reserve, data.leaf(), false),
        ),
    ] {
        txs.push(tx);
        results.push(typed(1, &[log(account, &[tagged(tag, &[])], &bytes)]));
    }
    let mut sampler = sampler();
    let mut selected = branch(1, &txs, &results);
    let tip = prove(&mut sampler, &selected, &mut rng);
    let once = |bytes| Once(bytes, Cell::new(false));
    let t: Vec<_> = txs.iter().map(|v| once(v.as_slice())).collect();
    let r: Vec<_> = results.iter().map(|v| once(v.as_slice())).collect();
    let confirmed = payment.confirm(&tip, 1, sent, &t, &r).unwrap();
    let inclusion = confirmed.inclusion();
    assert_eq!(inclusion.transaction_hash(), sent);
    assert_eq!(inclusion.transaction_index(), 127);
    assert_eq!(inclusion.block_hash(), selected.hash(1));
    assert_eq!(inclusion.height(), 1);
    assert_eq!(inclusion.depth_at(&tip), Ok(0));
    let event = confirmed.appended();
    assert_eq!(event.leaf, coin.leaf());
    assert_eq!((event.tree_index, event.position), (3, 500));
    assert_eq!(event.note, coin.payload()[50..430]);
    assert_eq!(event.salt.unwrap().as_bytes(), &coin.payload()[34..50]);
    let stored = reserve.confirm(&tip, 1, other, &txs, &results).unwrap();
    assert_eq!(stored.appended().leaf, data.leaf());
    assert_eq!(stored.inclusion().transaction_index(), 128);
    assert_eq!(stored.appended().note, data.payload()[50..430]);

    let mut wrong = choices;
    wrong.genesis_hash[0] ^= 1;
    assert_eq!(
        coin.funding(wrong)
            .unwrap()
            .confirm(&tip, 1, sent, &txs, &results),
        Err(Error::Network)
    );
    let higher = coin
        .funding(CommitFundingTerms {
            max_fee_per_gas: choices.max_fee_per_gas + 1,
            ..choices
        })
        .unwrap();
    assert_eq!(
        higher.confirm(&tip, 1, sent, &txs, &results),
        Err(Error::Funding(CommitFundingError::Mismatch))
    );
    assert_eq!(
        payment.confirm(&tip, 1, other, &txs, &results),
        Err(Error::Funding(CommitFundingError::Mismatch))
    );
    assert_eq!(
        payment.confirm(&tip, 1, [0; 32], &txs, &results),
        Err(Error::Transaction)
    );
    assert_eq!(payment.confirm(&tip, 0, sent, &txs, &results), Err(Error::Block));
    assert_eq!(payment.confirm(&tip, 2, sent, &txs, &results), Err(Error::Block));
    assert_eq!(
        payment.confirm(&tip, 1, sent, &txs, &results[1..]),
        Err(Error::Body)
    );
    assert_eq!(
        payment.confirm(&tip, 1, sent, &txs[1..], &results[1..]),
        Err(Error::Transactions)
    );
    let excessive = vec![&[0u8]; 4097];
    assert_eq!(
        payment.confirm(&tip, 1, sent, &excessive, &excessive),
        Err(Error::Body)
    );
    txs.swap(127, 128);
    assert_eq!(
        payment.confirm(&tip, 1, sent, &txs, &results),
        Err(Error::Transactions)
    );
    txs.swap(127, 128);
    results.swap(127, 128);
    assert_eq!(
        payment.confirm(&tip, 1, sent, &txs, &results),
        Err(Error::Receipts)
    );
    // Even an authenticated pair of roots cannot substitute a different
    // transaction's successful receipt.
    let reordered = prove(&mut sampler, &branch(2, &txs, &results), &mut rng);
    assert_eq!(
        payment.confirm(&reordered, 1, sent, &txs, &results),
        Err(Error::Effect)
    );
    assert_eq!(
        reserve.confirm(&reordered, 1, other, &txs, &results),
        Err(Error::Effect)
    );
    results.swap(127, 128);

    for depth in 1..=2 {
        selected.empty(1, 1);
        let later = prove(&mut sampler, &selected, &mut rng);
        assert_eq!(inclusion.depth_at(&later), Ok(depth));
        assert_eq!(inclusion.settled_at(&later), Ok(depth == 2));
    }
    let mut replacement = branch(3, &txs, &results);
    replacement.empty(3, 3);
    let changed = prove(&mut sampler, &replacement, &mut rng);
    assert_eq!(inclusion.depth_at(&changed), Err(Error::Block));
    let again = payment.confirm(&changed, 1, sent, &txs, &results).unwrap();
    assert_ne!(inclusion.block_hash(), again.inclusion().block_hash());
    assert_eq!(again.inclusion().settled_at(&changed), Ok(true));
    let mut other_rules = HeaderSampler::new(
        &selected.drafts[0].rlp(),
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
    let rechecked = prove(&mut other_rules, &selected, &mut rng);
    assert_eq!(inclusion.depth_at(&rechecked), Err(Error::Network));
    drop(other_rules);
    selected.empty(1, 4);
    let truncated = prove(&mut sampler, &selected, &mut rng);
    assert_eq!(truncated.hash_at(1), Some(inclusion.block_hash()));
    assert_eq!(inclusion.settled_at(&truncated), Err(Error::Block));
    assert_eq!(
        payment.confirm(&truncated, 1, sent, &txs, &results),
        Err(Error::Block)
    );

    // A fee replacement can commit precisely the same leaf. Its receipt
    // still cannot establish inclusion of the first signed envelope.
    let revised = payer.sign(higher.transaction(), higher.genesis_hash(), &mut rng);
    let amended = vec![revised.envelope];
    let outputs = vec![results[127].clone()];
    let repriced = prove(&mut sampler, &branch(4, &amended, &outputs), &mut rng);
    assert_eq!(
        payment.confirm(&repriced, 1, sent, &amended, &outputs),
        Err(Error::Transaction)
    );
    assert_eq!(
        higher
            .confirm(&repriced, 1, revised.hash, &amended, &outputs)
            .unwrap()
            .appended(),
        event
    );

    txs.push(txs[127].clone());
    results.push(results[127].clone());
    let duplicate = prove(&mut sampler, &branch(4, &txs, &results), &mut rng);
    assert_eq!(
        payment.confirm(&duplicate, 1, sent, &txs, &results),
        Err(Error::Transaction)
    );
}

#[test]
fn a_matching_leaf_in_the_wrong_outcome_cannot_confirm_a_payment() {
    let mut rng = StdRng::seed_from_u64(30961);
    let payer = WalletSeed::generate(&mut rng).account(1);
    let choices = terms(*payer.address());
    let value = Amount::new(300_000).unwrap();
    let (key, draft) = prepare_coin_commit(CHAIN_ID, value, &mut rng).unwrap();
    let coin = draft
        .check_backup(key.format_groups().as_str(), CHAIN_ID, value)
        .unwrap();
    let (_, data) = prepare_data_commit(CHAIN_ID, &Content::new(vec![2]), &mut rng).unwrap();
    let mut sampler = sampler();
    for is_coin in [true, false] {
        let (account, tag, leaf) = if is_coin {
            (COIN_TREE_ACCOUNT, "ghost/commit-receipt/v1", coin.leaf())
        } else {
            (DATA_TREE_ACCOUNT, "ghost/data-commit-receipt/v1", data.leaf())
        };
        let payment = |terms| {
            if is_coin {
                coin.funding(terms)
            } else {
                data.funding(terms)
            }
            .unwrap()
        };
        let payload = fields(&payment(choices), leaf, is_coin);
        let topics = [tagged(tag, &[])];
        let event = log(account, &topics, &payload);
        let other = log([7; 20], &topics, &payload);
        let one = std::slice::from_ref(&event);
        let mut results = vec![
            typed(0, one),
            typed(1, &[]),
            typed(1, std::slice::from_ref(&other)),
            typed(1, &[event.clone(), other]),
            typed(1, &[event.clone(), event.clone()]),
            typed(1, &[log(account, &[[1; 32]], &payload)]),
            typed(1, &[log(account, &[topics[0], [2; 32]], &payload)]),
            typed(1, &[log(account, &topics, &payload[1..])]),
            receipt(1, one),
            [vec![2], receipt(1, one)].concat(),
            [typed(1, one), vec![0]].concat(),
            typed(2, one),
        ];
        // Leaf, amount (coin only), encrypted note, salt and trailing data.
        let mut edits = vec![8, payload.len() - 396, payload.len() - 1, payload.len()];
        if is_coin {
            edits.push(71);
        }
        for i in edits {
            let mut bad = payload.clone();
            if i == bad.len() {
                bad.push(1);
            } else {
                bad[i] ^= 1;
            }
            results.push(typed(1, &[log(account, &topics, &bad)]));
        }
        let requests: Vec<_> = (0..results.len())
            .map(|n| {
                payment(CommitFundingTerms {
                    nonce: n as u64,
                    ..choices
                })
            })
            .collect();
        let txs: Vec<_> = requests
            .iter()
            .map(|p| payer.sign(p.transaction(), p.genesis_hash(), &mut rng).envelope)
            .collect();
        let current = prove(&mut sampler, &branch(1, &txs, &results), &mut rng);
        for (i, request) in requests.iter().enumerate() {
            let hash = request.verify(&txs[i]).unwrap();
            let result = request.confirm(&current, 1, hash, &txs, &results);
            assert!(
                matches!(result, Err(Error::Effect | Error::Receipt(_))),
                "case {i}: {result:?}"
            );
        }
    }
}

// Use real, locally encoded reveals from the spend tests. These synthetic
// branches select individual transaction and receipt roots. The tests
// exercise confirmation, without running a block execution engine.
pub(super) fn reveal(
    sampler: &mut HeaderSampler,
    pending: ghost_client::PendingReveal,
    tx: &[u8],
    marker: [u8; 32],
    payload: &[u8],
    changes: &[usize],
) -> (ProvenChain, ghost_client::Inclusion) {
    let (account, tag) = match tx[0] {
        0x50 => (COIN_TREE_ACCOUNT, "ghost/reveal-receipt/v1"),
        0x51 => (DATA_TREE_ACCOUNT, "ghost/data-reveal-receipt/v1"),
        _ => panic!("unexpected type"),
    };
    let typed_log = |code, success, marker, data: &[u8]| {
        let event = log(account, &[tagged(tag, &[]), marker], data);
        [vec![code], receipt(success, &[event])].concat()
    };
    let mut rng = StdRng::seed_from_u64(31063);
    let mut txs = [tx.to_vec()];
    let outcome = typed_log(tx[0], 1, marker, payload);
    let outcomes = std::slice::from_ref(&outcome);
    let mut block = branch(2, &txs, outcomes);
    let current = prove(sampler, &block, &mut rng);
    let inclusion = pending.confirm(&current, 1, &txs, outcomes).unwrap();
    assert_eq!(inclusion.transaction_hash(), keccak(tx));
    assert_eq!(pending.transaction_hash(), keccak(tx));
    assert_eq!(inclusion.depth_at(&current), Ok(0));
    block.empty(2, 2);
    let later = prove(sampler, &block, &mut rng);
    assert_eq!(inclusion.settled_at(&later), Ok(true));
    assert_eq!(pending.confirm(&later, 1, &txs, outcomes), Ok(inclusion));
    assert_eq!(pending.confirm(&later, 1, &txs, &outcomes[..0]), Err(Error::Body));
    txs[0][191] ^= 1;
    assert_eq!(
        pending.confirm(&later, 1, &txs, outcomes),
        Err(Error::Transactions)
    );
    let other = prove(sampler, &branch(1, &txs, outcomes), &mut rng);
    assert_eq!(
        pending.confirm(&other, 1, &txs, outcomes),
        Err(Error::Transaction)
    );
    txs[0][191] ^= 1;
    let mut wrong = marker;
    wrong[0] ^= 1;
    let mut bad = vec![
        typed_log(tx[0], 1, wrong, payload),
        typed_log(tx[0], 0, marker, payload),
        typed_log(ACCOUNT_TX_TYPE, 1, marker, payload),
        typed_log(tx[0], 1, marker, &payload[1..]),
    ];
    for &i in changes {
        let mut changed = payload.to_vec();
        changed[i] ^= 1;
        bad.push(typed_log(tx[0], 1, marker, &changed));
    }
    for receipt in bad {
        let outcomes = [receipt];
        let changed = prove(sampler, &branch(1, &txs, &outcomes), &mut rng);
        assert_eq!(pending.confirm(&changed, 1, &txs, &outcomes), Err(Error::Effect));
    }
    (later, inclusion)
}
