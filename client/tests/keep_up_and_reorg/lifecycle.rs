//! Deterministic, synthetic header history. The node job replays the
//! exact transactions and compares their full typed receipts and roots.
//! No bearer keys are written to the exchange directory.
use super::*;
use ghost_client::account::SCHEME_ML_DSA_44;
use ghost_client::{CommitFundingTerms, WalletSeed, prepare_coin_commit};
use std::path::PathBuf;

fn typed(code: u8, gas: u64, topics: &[[u8; 32]], data: &[u8]) -> Vec<u8> {
    let mut bloom = [0u8; 256];
    for value in
        std::iter::once(COIN_TREE_ACCOUNT.as_slice()).chain(topics.iter().map(|x| x.as_slice()))
    {
        for pair in keccak(value)[..6].chunks_exact(2) {
            let i = (usize::from(pair[0]) * 256 + usize::from(pair[1])) & 2047;
            bloom[255 - i / 8] |= 1 << (i % 8);
        }
    }
    let entry = log(COIN_TREE_ACCOUNT, topics, data);
    [
        vec![code],
        list(&[bytes(&[1]), bytes(&int(gas)), bytes(&bloom), list(&[entry])]),
    ]
    .concat()
}

fn write(case: &str, file: String, data: &[u8]) {
    if let Some(dir) = std::env::var_os("GHOST_BEARER_CASES") {
        let path = PathBuf::from(dir).join(case);
        std::fs::create_dir_all(&path).unwrap();
        std::fs::write(path.join(file), data).unwrap();
    }
}

struct Trail {
    case: &'static str,
    history: History,
    sampler: HeaderSampler,
    first: Vec<u8>,
    leaf: Commitment,
}

impl Trail {
    // Append an event and three confirmations. The reference price in
    // every four-block window is fixed by the synthetic draft headers.
    fn append(
        &mut self,
        envelope: &[u8],
        result: &[u8],
        tag: LookupTag,
        leaf: Commitment,
        marker: Option<[u8; 32]>,
    ) -> (ProvenChain, Vec<Block>) {
        let h = self.history.branch.tip() + 1;
        let position = (h - 1) / 4;
        let mut batch = Contents::default();
        batch.coins.push((tag, leaf));
        if let Some(spent) = marker {
            batch.spends.push((spent, Some(position)));
        }
        self.history.branch.push(1, batch);
        self.history.branch.drafts[h as usize].transactions_root = receipts_root(&[envelope]);
        self.history.receipts.push(vec![result.to_vec()]);
        self.history.branch.empty(1, 3);
        self.history.receipts.extend([vec![], vec![], vec![]]);
        let (chain, blocks) = self.history.check(&mut self.sampler);
        write(self.case, format!("tx-{h}"), envelope);
        write(self.case, format!("receipt-{h}"), result);
        for n in h..=h + 3 {
            write(self.case, format!("header-{n}"), &blocks[n as usize - 1].0);
        }
        (chain, blocks)
    }
}

fn fund(
    case: &'static str,
    value: u128,
    rng: &mut StdRng,
) -> (Trail, PhantomKey, ProvenChain, Vec<Block>) {
    let (key, draft) = prepare_coin_commit(CHAIN_ID, amount(value), rng).unwrap();
    let backup = key.format_groups();
    drop(key);
    let coin = draft
        .check_backup(backup.as_str(), CHAIN_ID, amount(value))
        .unwrap();
    let holder = PhantomKey::parse(backup.as_str()).unwrap();
    let signer = WalletSeed::generate(rng).account(2);
    let genesis = Branch::genesis();
    let payment = coin
        .funding(CommitFundingTerms {
            chain_id: CHAIN_ID,
            genesis_hash: genesis.hash(0),
            sender: *signer.address(),
            scheme: SCHEME_ML_DSA_44,
            nonce: 0,
            max_priority_fee_per_gas: 1_000_000,
            max_fee_per_gas: 2_000_000_000,
            debit_limit: 2 * VALUE,
        })
        .unwrap();
    let tx = payment.transaction();
    assert_eq!(tx.value, value);
    assert_eq!(tx.data, coin.payload());
    assert_eq!(tx.to, Some(ghost_client::COIN_COMMIT_ENTRY));
    let signed = signer.sign(tx, payment.genesis_hash(), rng);
    assert_eq!(payment.verify(&signed.envelope), Ok(signed.hash));
    let mut changed = tx.clone();
    changed.value -= 1;
    let other = signer.sign(&changed, payment.genesis_hash(), rng);
    assert!(payment.verify(&other.envelope).is_err());
    let mut data = vec![0; 8];
    data.extend(coin.leaf().as_bytes());
    data.extend(amount(value).to_bytes());
    data.extend(&tx.data[50..430]);
    data.extend(&tx.data[34..50]);
    let result = typed(
        signed.envelope[0],
        tx.gas_limit,
        &[tagged("ghost/commit-receipt/v1", &[])],
        &data,
    );
    let mut trail = Trail {
        case,
        history: History::new(&[]),
        sampler: sampler(),
        first: tx.data.clone(),
        leaf: coin.leaf(),
    };
    write(case, "header-0".into(), &genesis.drafts[0].rlp());
    write(case, "payer".into(), signer.address());
    let tag = key_lookup_tag(&holder, 0);
    assert_eq!(&tx.data[430..], tag);
    let (chain, blocks) = trail.append(&signed.envelope, &result, tag, coin.leaf(), None);
    let found = payment
        .confirm(&chain, 1, signed.hash, &[&signed.envelope], &[&result])
        .unwrap();
    assert_eq!(found.appended().leaf, coin.leaf());
    assert_eq!(found.inclusion().settled_at(&chain), Ok(true));
    (trail, holder, chain, blocks)
}

fn reveal_receipt(position: u32, tx: &ghost_proofs::CoinRevealV2) -> Vec<u8> {
    let mut data = vec![0; 4];
    data.extend(position.to_be_bytes());
    data.extend(tx.remainder);
    data.extend(tx.remainder_note);
    data.extend(tx.recipient);
    data.extend(tx.out);
    typed(
        0x50,
        COIN_REVEAL_GAS,
        &[tagged("ghost/reveal-receipt/v1", &[]), tx.marker],
        &data,
    )
}

// A direct byte check on these public fixtures. It is not a claim
// about what metadata, ciphertext or proof distributions can reveal.
fn check_fields(
    data: &[u8],
    original: &Trail,
    coin: &RecoveredCoin,
    key: &PhantomKey,
    next: &PhantomKey,
) {
    let absent = |needle: &[u8]| {
        assert!(needle.len() >= 16);
        assert!(!data.windows(needle.len()).any(|word| word == needle));
    };
    for k in [key, next] {
        absent(k.key_bytes().as_bytes());
        absent(k.secret().as_bytes());
        absent(k.reveal_secret().as_bytes());
        absent(k.note_key().as_bytes());
    }
    absent(key.blinding(coin.coin().number).as_bytes());
    absent(coin.coin().commitment.as_bytes());
    absent(coin.coin().salt.as_bytes());
    absent(original.leaf.as_bytes());
    absent(&original.first[2..34]);
    absent(&original.first[34..50]);
    absent(&original.first[50..430]);
    absent(&original.first[430..]);
}

#[test]
fn signed_payment_to_claim_and_final_payout() {
    let mut rng = StdRng::seed_from_u64(8151);
    let (mut trail, holder, mut chain, mut blocks) = fund("transfer", VALUE, &mut rng);
    let incoming = PhantomKey::generate_default(&mut rng);
    let backup = incoming.format_words().unwrap();
    let recipient = PhantomKey::parse(backup.as_str()).unwrap();
    let mut left = VALUE;
    let mut total = 0;
    let mut markers = std::collections::HashSet::new();
    for i in 0..4u32 {
        let key = if i == 3 { &recipient } else { &holder };
        let remaining = match i {
            2 => &incoming,
            3 => &recipient,
            _ => &holder,
        };
        let history = recover(&chain, key, &blocks).unwrap();
        let owned: Vec<_> = history
            .coins()
            .iter()
            .filter(|x| matches!(state(x, &chain), CoinStatus::Settled(_)))
            .collect();
        assert_eq!(owned.len(), 1);
        let record = owned[0];
        assert_eq!(record.coin().amount.wei(), left);
        let fee = chain.coin_reveal_fee().unwrap();
        let (action, number, paid) = match i {
            0 => (partial(75_000_000_000_000_000), 1, 75_000_000_000_000_000),
            1 => (partial(80_000_000_000_000_000), 2, 80_000_000_000_000_000),
            2 => (
                CoinSpend::Claim {
                    new_key: &incoming,
                    backup: backup.as_str(),
                },
                0,
                0,
            ),
            _ => (full(), 1, left - fee.wei()),
        };
        let built = record
            .prove_coin_reveal(&chain, key, terms(action, fee), &mut rng)
            .unwrap();
        let bytes = check_payment(&built, &chain, record, remaining, number, paid);
        let (wire, pending) = built.encode_tracked(&chain, record).unwrap();
        assert!(wire == bytes);
        let tx = built.statement();
        assert!(markers.insert(tx.marker));
        assert_eq!(tx.marker, *record.coin().marker.as_bytes());
        let mut wrong = tx.clone();
        wrong.recipient[0] ^= 1;
        assert!(verify_coin_reveal_v2(built.params(), &wrong, built.proof()).is_err());
        let mut wrong = tx.clone();
        wrong.remainder_tag[0] ^= 1;
        assert!(verify_coin_reveal_v2(built.params(), &wrong, built.proof()).is_err());
        left -= paid + fee.wei();
        total += paid + fee.wei();
        assert_eq!(built.remainder().amount.wei(), left);
        let result = reveal_receipt(i + 1, tx);
        for data in [&wire, &result] {
            check_fields(data, &trail, record, key, remaining);
        }
        let height = chain.tip_height() + 1;
        (chain, blocks) = trail.append(
            &wire,
            &result,
            tx.remainder_tag,
            built.remainder().commitment,
            Some(tx.marker),
        );
        let confirmed = pending
            .confirm(&chain, height, &[&wire], &[&result])
            .unwrap();
        assert_eq!(confirmed.transaction_hash(), keccak(&wire));
        assert_eq!(confirmed.settled_at(&chain), Ok(true));
        let mut wrong_receipt = result.clone();
        wrong_receipt.pop();
        assert!(
            pending
                .confirm(&chain, height, &[&wire], &[&wrong_receipt])
                .is_err()
        );
        let prior = recover(&chain, key, &blocks).unwrap();
        let consumed = prior
            .coins()
            .iter()
            .find(|x| x.coin().commitment == record.coin().commitment)
            .unwrap();
        assert_eq!(state(consumed, &chain), CoinStatus::Spent);
        if i == 2 {
            assert!(
                prior
                    .coins()
                    .iter()
                    .all(|x| state(x, &chain) == CoinStatus::Spent)
            );
            let recovered = recover(&chain, &recipient, &blocks).unwrap();
            assert_eq!(recovered.coins().len(), 1);
            let handed = &recovered.coins()[0];
            assert_eq!(handed.coin().number, 0);
            assert_eq!(handed.coin().amount.wei(), left);
            assert_eq!(handed.coin().commitment, built.remainder().commitment);
            refused(
                handed,
                &chain,
                &holder,
                terms(full(), fee),
                Refusal::WrongKey,
            );
        }
    }
    assert_eq!((total, left), (VALUE, 0));
    let final_state = recover(&chain, &recipient, &blocks).unwrap();
    assert_eq!(final_state.coins().len(), 2);
    assert_eq!(state(&final_state.coins()[0], &chain), CoinStatus::Spent);
    assert_eq!(state(&final_state.coins()[1], &chain), CoinStatus::Empty);
    assert!(
        final_state
            .coins()
            .iter()
            .all(|x| x.owned_at(&chain, CHAIN_ID).unwrap().is_none())
    );
}

// When the whole coin would go to fees, the sender refuses to spend
// it. Check the statement boundary separately using the proof library.
#[test]
fn exact_fee_is_a_distinct_boundary() {
    let mut rng = StdRng::seed_from_u64(8167);
    let cost = 1_125_050_001 * u128::from(COIN_REVEAL_GAS);
    let fee = amount(cost + cost.div_ceil(10));
    let (mut trail, holder, chain, blocks) = fund("exact", fee.wei(), &mut rng);
    assert_eq!(chain.coin_reveal_fee(), Ok(fee));
    let history = recover(&chain, &holder, &blocks).unwrap();
    let record = &history.coins()[0];
    refused(record, &chain, &holder, terms(full(), fee), Refusal::Amount);
    let (anchor, owned) = record.owned_at(&chain, CHAIN_ID).unwrap().unwrap();
    let params = ghost_client::reveal_params(CHAIN_ID, chain.expected_genesis_hash());
    let choice = ghost_client::RevealTerms {
        root: anchor.root,
        recipient: [0; 20],
        fee,
    };
    let built =
        ghost_client::full_reveal(&params, &holder, &owned, &choice, &mut rng, [43; 32]).unwrap();
    let tx = &built.reveal;
    verify_coin_reveal_v2(&params, tx, &built.proof).unwrap();
    assert_eq!(
        (tx.out, tx.fee, built.remainder.amount.wei()),
        ([0; 32], fee.to_bytes(), 0)
    );
    let mut wire = vec![0x50, 0, 2];
    wire.extend(CHAIN_ID.to_be_bytes());
    wire.extend(tx.marker);
    wire.extend(tx.root);
    wire.extend(tx.remainder);
    wire.extend(tx.recipient);
    wire.extend(tx.out);
    wire.extend(tx.fee);
    assert_eq!(wire.len(), 191);
    assert!(built.proof.as_bytes().len() <= PROOF_FIELD_BYTES);
    wire.extend(built.proof.as_bytes());
    wire.resize(191 + PROOF_FIELD_BYTES, 0);
    wire.extend(tx.remainder_note);
    wire.extend(tx.remainder_tag);
    assert_eq!(wire.len(), COIN_REVEAL_BYTES);
    let result = reveal_receipt(1, tx);
    let (chain, blocks) = trail.append(
        &wire,
        &result,
        tx.remainder_tag,
        built.remainder.commitment,
        Some(tx.marker),
    );
    let after = recover(&chain, &holder, &blocks).unwrap();
    assert_eq!(after.coins().len(), 2);
    assert_eq!(state(&after.coins()[0], &chain), CoinStatus::Spent);
    assert_eq!(state(&after.coins()[1], &chain), CoinStatus::Empty);
}
