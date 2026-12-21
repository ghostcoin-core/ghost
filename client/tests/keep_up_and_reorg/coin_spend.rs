//! Use recovered records for ordinary spends on checked branches.
use super::*;
use ghost_client::{
    COIN_REVEAL_BYTES, COIN_REVEAL_GAS, CoinSpend, CoinSpendError as Refusal, CoinSpendTerms,
    RevealError,
};
use ghost_proofs::{PROOF_FIELD_BYTES, verify_coin_reveal_v2};
use rand_core::Rng;

#[path = "lifecycle.rs"]
mod lifecycle;

const VALUE: u128 = 800_000_000_000_000_000;
const ADDRESS: [u8; 20] = [23; 20];

fn amount(value: u128) -> Amount {
    Amount::new(value).unwrap()
}

fn full() -> CoinSpend<'static> {
    CoinSpend::Full { recipient: ADDRESS }
}

fn partial(value: u128) -> CoinSpend<'static> {
    CoinSpend::Partial {
        recipient: ADDRESS,
        amount: amount(value),
    }
}

fn terms(action: CoinSpend<'_>, max_fee: Amount) -> CoinSpendTerms<'_> {
    CoinSpendTerms {
        chain_id: CHAIN_ID,
        max_fee,
        action,
    }
}

fn checked(
    sampler: &mut HeaderSampler,
    holder: &PhantomKey,
    entries: &[Vec<Event>],
) -> (ProvenChain, CoinHistory) {
    let (proof, blocks) = History::new(entries).check(sampler);
    let records = recover(&proof, holder, &blocks).unwrap();
    (proof, records)
}

fn refused(
    record: &RecoveredCoin,
    current: &ProvenChain,
    key: &PhantomKey,
    terms: CoinSpendTerms<'_>,
    expected: Refusal,
) {
    let mut rng = StdRng::seed_from_u64(411);
    let result = record.prove_coin_reveal(current, key, terms, &mut rng);
    assert_eq!(result.err(), Some(expected));
    // No proof randomness, salt or note nonce was drawn for a rejected action.
    assert_eq!(rng.next_u64(), StdRng::seed_from_u64(411).next_u64());
}

#[test]
fn rejected_choices_do_not_start_a_proof() {
    let holder = key();
    let other = PhantomKey::generate_default(&mut StdRng::seed_from_u64(51));
    let first = event(&holder, 0, VALUE, 1, None);
    let mut sampler = sampler();
    let mut entries = vec![vec![first], vec![]];
    let (early, waiting) = checked(&mut sampler, &holder, &entries);
    let high = amount(VALUE);
    refused(
        &waiting.coins()[0],
        &early,
        &holder,
        terms(full(), high),
        Refusal::Waiting,
    );
    entries.push(vec![]);
    let (current, history) = checked(&mut sampler, &holder, &entries);
    let record = &history.coins()[0];
    let fee = current.coin_reveal_fee().unwrap();
    assert_eq!(fee.wei(), 28_820_110_328_641_272);
    let left = VALUE - fee.wei();
    refused(
        &waiting.coins()[0],
        &current,
        &holder,
        terms(full(), fee),
        Refusal::WrongContext,
    );
    refused(
        record,
        &current,
        &other,
        terms(full(), fee),
        Refusal::WrongKey,
    );
    refused(
        record,
        &current,
        &holder,
        CoinSpendTerms {
            chain_id: CHAIN_ID + 1,
            ..terms(full(), fee)
        },
        Refusal::WrongContext,
    );
    refused(
        record,
        &current,
        &holder,
        terms(full(), amount(fee.wei() - 1)),
        Refusal::FeeLimit,
    );
    for value in [0, left, left + 1, ghost_client::V_MAX] {
        refused(
            record,
            &current,
            &holder,
            terms(partial(value), fee),
            Refusal::Amount,
        );
    }
    let zero = [0; 20];
    for action in [
        CoinSpend::Full { recipient: zero },
        CoinSpend::Partial {
            recipient: zero,
            amount: amount(1),
        },
    ] {
        refused(
            record,
            &current,
            &holder,
            terms(action, fee),
            Refusal::Recipient,
        );
    }
    let backup = holder.format_groups();
    let same = PhantomKey::parse(backup.as_str()).unwrap();
    let action = CoinSpend::Claim {
        new_key: &same,
        backup: backup.as_str(),
    };
    refused(
        record,
        &current,
        &holder,
        terms(action, fee),
        Refusal::Reveal(RevealError::ClaimToSameKey),
    );
    for text in ["", backup.as_str()] {
        let action = CoinSpend::Claim {
            new_key: &other,
            backup: text,
        };
        refused(
            record,
            &current,
            &holder,
            terms(action, fee),
            Refusal::ClaimBackup,
        );
    }
    let mut guarded = event(&holder, 0, VALUE, 53, None);
    let capsule = Capsule::policy([5; 20], [6; 32], &[], [0; 32], [0; 32], [0; 32]).unwrap();
    let rule = capsule.rule();
    let salt = guarded.coin.salt;
    guarded.coin = holder.coin_commit_with_rule(0, guarded.amount, rule, salt);
    guarded.note = encrypt_note(
        &holder.note_key(),
        CHAIN_ID,
        &guarded.coin.commitment,
        &NoteContents::salted_coin(0, guarded.amount, rule, salt),
        &capsule,
        &mut StdRng::seed_from_u64(54),
    );
    let (chain, invalid) = checked(
        &mut sampler,
        &holder,
        &[
            vec![
                event(&holder, 0, fee.wei(), 7, None),
                event(&holder, 0, fee.wei() - 1, 8, None),
                event(&holder, u64::MAX, VALUE, 9, None),
                guarded,
            ],
            vec![],
            vec![],
        ],
    );
    for (coin, error) in invalid.coins().iter().zip([
        Refusal::Amount,
        Refusal::Amount,
        Refusal::Reveal(RevealError::NumbersExhausted),
        Refusal::Rule,
    ]) {
        refused(coin, &chain, &holder, terms(full(), high), error);
    }
    assert_eq!(invalid.coins().len(), 4);
    entries.push(vec![event(&holder, 1, 0, 22, Some(first.coin.marker))]);
    let (spent, closed) = checked(&mut sampler, &holder, &entries);
    refused(
        &closed.coins()[0],
        &spent,
        &holder,
        terms(full(), high),
        Refusal::Spent,
    );
    refused(
        &closed.coins()[1],
        &spent,
        &holder,
        terms(full(), high),
        Refusal::Empty,
    );
}

#[test]
fn inclusion_quotes_use_checked_references_and_the_coin_gas_charge() {
    let mut sampler = sampler();
    assert_eq!(COIN_REVEAL_GAS, 26_614_792);
    let mut entries = vec![vec![]; 2];
    let (early, _) = History::new(&entries).check(&mut sampler);
    let previous = early.coin_reveal_fee().unwrap();
    assert_eq!(previous.wei(), 32_937_268_942_836_272);
    assert_eq!(
        early.check_coin_reveal_fee(early.data_reveal_fee().unwrap()),
        Err(Refusal::FeeWindow)
    );
    assert_eq!(
        early.check_coin_reveal_fee(amount(0)),
        Err(Refusal::FeeRange)
    );
    entries.push(vec![]);
    let (boundary, _) = History::new(&entries).check(&mut sampler);
    let price = boundary.coin_reveal_fee().unwrap();
    assert_ne!(price, previous);
    assert_eq!(boundary.check_coin_reveal_fee(price), Ok(()));
    assert_eq!(boundary.check_coin_reveal_fee(previous), Ok(()));
    assert_eq!(
        boundary.check_coin_reveal_fee(amount(price.wei() + 1)),
        Err(Refusal::FeeWindow)
    );
    entries.resize(6, vec![]);
    let (short, _) = History::new(&entries).check(&mut sampler);
    assert_eq!(short.first_height(), 1);
    assert_eq!(short.coin_reveal_fee(), Ok(previous));
    assert_eq!(short.check_coin_reveal_fee(previous), Ok(()));
    assert_eq!(short.check_coin_reveal_fee(price), Err(Refusal::FeeHeader));
}

fn check_payment(
    built: &ghost_client::BuiltCoinReveal,
    chain: &ProvenChain,
    record: &RecoveredCoin,
    remaining_key: &PhantomKey,
    number: u64,
    paid: u128,
) -> Vec<u8> {
    let fee = chain.coin_reveal_fee().unwrap();
    let tx = built.statement();
    let left = built.remainder();
    let address = if paid == 0 { [0; 20] } else { ADDRESS };
    assert_eq!(built.params().domain, chain.expected_genesis_hash());
    assert_eq!(built.params().chain_id, CHAIN_ID.to_be_bytes());
    assert_eq!(built.params().version, [0, 2]);
    assert_eq!(tx.recipient, address);
    assert_eq!(tx.out, amount(paid).to_bytes());
    assert_eq!(tx.fee, fee.to_bytes());
    assert_eq!(&tx.marker, record.coin().marker.as_bytes());
    assert_eq!(tx.root, header(chain, chain.tip_height() - 2).root);
    assert_eq!(&tx.remainder, left.commitment.as_bytes());
    assert_eq!(tx.remainder_tag, key_lookup_tag(remaining_key, number));
    assert_eq!(left.number, number);
    assert_eq!(
        left.amount.wei() + paid + fee.wei(),
        record.coin().amount.wei()
    );
    let opened = ghost_client::decrypt_note(
        &remaining_key.note_key(),
        CHAIN_ID,
        &left.commitment,
        &tx.remainder_note,
    )
    .unwrap();
    assert!(opened == NoteContents::salted_coin(number, left.amount, Rule::EMPTY, left.salt));
    verify_coin_reveal_v2(built.params(), tx, built.proof()).unwrap();

    let bytes = built.encode_for(chain, record).unwrap();
    assert_eq!(bytes.len(), COIN_REVEAL_BYTES);
    assert_eq!(bytes.len(), 1_638_987);
    assert_eq!(&bytes[..3], &[0x50, 0, 2]);
    assert_eq!(bytes[3..11], CHAIN_ID.to_be_bytes());
    assert_eq!(bytes[11..43], tx.marker);
    assert_eq!(bytes[43..75], tx.root);
    assert_eq!(bytes[75..107], tx.remainder);
    assert_eq!(bytes[107..127], address);
    assert_eq!(bytes[127..159], amount(paid).to_bytes());
    assert_eq!(bytes[159..191], fee.to_bytes());
    let proof = built.proof().as_bytes();
    let end = 191 + PROOF_FIELD_BYTES;
    assert!(&bytes[191..191 + proof.len()] == proof);
    assert!(bytes[191 + proof.len()..end].iter().all(|&b| b == 0));
    assert_eq!(bytes[end..end + 380], tx.remainder_note);
    assert_eq!(bytes[end + 380..], tx.remainder_tag);
    bytes
}

fn confirmation(
    sampler: &mut HeaderSampler,
    built: &ghost_client::BuiltCoinReveal,
    chain: &ProvenChain,
    record: &RecoveredCoin,
) -> (ProvenChain, ghost_client::Inclusion) {
    let (envelope, pending) = built.encode_tracked(chain, record).unwrap();
    assert!(envelope == built.encode_for(chain, record).unwrap());
    let tx = built.statement();
    let mut data = vec![0; 8];
    data.extend(tx.remainder);
    data.extend(tx.remainder_note);
    data.extend(tx.recipient);
    data.extend(tx.out);
    crate::confirmation::reveal(sampler, pending, &envelope, tx.marker, &data, &[8, 40, 420, 471])
}

#[test]
fn partial_payment_can_keep_its_proof_only_on_a_checked_unspent_ancestor() {
    let mut sampler = sampler();
    let mut rng = StdRng::seed_from_u64(712);
    let holder = key();
    let original = event(&holder, 0, VALUE, 34, None);
    let other = event(&holder, 0, VALUE, 35, None);
    let mut entries = vec![vec![original, other], vec![], vec![], vec![], vec![]];
    let (current, blocks) = History::new(&entries).check(&mut sampler);
    let (mut session, records) = current
        .begin_coin_recovery(&holder, CHAIN_ID, blocks)
        .unwrap();
    let record = &records.coins()[0];
    let fee = current.coin_reveal_fee().unwrap();
    let paid = VALUE - fee.wei() - 1;
    let built = record
        .prove_coin_reveal(&current, &holder, terms(partial(paid), fee), &mut rng)
        .unwrap();
    assert_eq!(built.remainder().amount.wei(), 1);
    let bytes = check_payment(&built, &current, record, &holder, 1, paid);
    confirmation(&mut sampler, &built, &current, record);
    let (_, pending) = built.encode_tracked(&current, record).unwrap();
    assert_eq!(
        built.encode_for(&current, &records.coins()[1]).err(),
        Some(Refusal::RecordMismatch)
    );

    let mut different = HeaderSampler::new(
        &Branch::genesis().drafts[0].rlp(),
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
    let (different, fresh) = checked(&mut different, &holder, &entries);
    assert_eq!(different.tip_hash(), current.tip_hash());
    assert_eq!(
        pending.confirm(&different, 1, &[bytes.as_slice()], &[&[] as &[u8]]),
        Err(ghost_client::ConfirmationError::Network)
    );
    assert!(matches!(
        session.refresh(&different, Vec::<Block>::new()),
        Err(Error::WrongContext)
    ));
    assert_eq!(
        built.encode_for(&different, &fresh.coins()[0]).err(),
        Some(Refusal::WrongContext)
    );

    entries[3].push(event(&holder, 0, VALUE, 36, None));
    entries.resize(7, vec![]);
    let (next, blocks) = History::new(&entries).check(&mut sampler);
    assert_eq!(session.first_height(), 4);
    let fresh = session.refresh(&next, blocks.into_iter().skip(3)).unwrap();
    assert_ne!(header(&next, 5).root, built.statement().root);
    assert_ne!(next.coin_reveal_fee().unwrap(), fee);
    assert_eq!(next.check_coin_reveal_fee(fee), Ok(()));
    assert_eq!(
        built.encode_for(&next, record).err(),
        Some(Refusal::WrongContext)
    );
    assert!(built.encode_for(&next, &fresh.coins()[0]).unwrap() == bytes);

    // Same original coin at the same position, but the original root is gone.
    let mut fork = entries.clone();
    fork[2].push(event(&holder, 0, VALUE, 37, None));
    let (alternate, changed) = checked(&mut sampler, &holder, &fork);
    assert!(changed.coins()[0].coin() == record.coin());
    assert_eq!(
        built.encode_for(&alternate, &changed.coins()[0]).err(),
        Some(Refusal::RecordMismatch)
    );

    // An authenticated change note spends the input even at the tip.
    let mut spent = entries.clone();
    spent[6].push(event(&holder, 1, 5, 39, Some(original.coin.marker)));
    let (alternate, blocks) = History::new(&spent).check(&mut sampler);
    assert_eq!(session.first_height(), 6);
    let changed = session
        .refresh(&alternate, blocks.into_iter().skip(5))
        .unwrap();
    assert_eq!(
        built.encode_for(&alternate, &changed.coins()[0]).err(),
        Some(Refusal::Spent)
    );
    entries.resize(10, vec![]);
    let (later, old) = checked(&mut sampler, &holder, &entries);
    assert!(later.recovery_roots_at(3).is_none());
    assert_eq!(
        built.encode_for(&later, &old.coins()[0]).err(),
        Some(Refusal::RecordMismatch)
    );
}

#[test]
fn full_payout_and_claim_have_distinct_destinations_and_expire_with_their_fees() {
    let holder = key();
    let mut sampler = sampler();
    let mut rng = StdRng::seed_from_u64(186);
    let next = PhantomKey::generate_default(&mut rng);
    let backup = next.format_words().unwrap();
    let mut entries = vec![vec![event(&holder, 2, VALUE, 73, None)], vec![], vec![]];
    let (current, records) = checked(&mut sampler, &holder, &entries);
    let record = &records.coins()[0];
    let fee = current.coin_reveal_fee().unwrap();
    let payout = record
        .prove_coin_reveal(&current, &holder, terms(full(), fee), &mut rng)
        .unwrap();
    check_payment(&payout, &current, record, &holder, 3, VALUE - fee.wei());
    assert_eq!(payout.remainder().amount.wei(), 0);
    let claim = CoinSpend::Claim {
        new_key: &next,
        backup: backup.as_str(),
    };
    let moved = record
        .prove_coin_reveal(&current, &holder, terms(claim, fee), &mut rng)
        .unwrap();
    check_payment(&moved, &current, record, &next, 0, 0);
    assert_eq!(moved.statement().marker, payout.statement().marker);
    let (payment_branch, payment) = confirmation(&mut sampler, &payout, &current, record);
    let (claim_branch, transfer) = confirmation(&mut sampler, &moved, &current, record);
    assert_ne!(payment.transaction_hash(), transfer.transaction_hash());
    assert!(payment.settled_at(&claim_branch).is_err());
    assert!(transfer.settled_at(&payment_branch).is_err());
    assert!(
        ghost_client::decrypt_note(
            &holder.note_key(),
            CHAIN_ID,
            &moved.remainder().commitment,
            &moved.statement().remainder_note
        )
        .is_err()
    );

    // The next synthetic header has a different fee reference, with
    // unchanged coin and marker sets. Both proofs must be rebuilt.
    entries.push(vec![]);
    let (later, fresh) = checked(&mut sampler, &holder, &entries);
    for proof in [&payout, &moved] {
        assert_eq!(
            proof.encode_tracked(&later, &fresh.coins()[0]).err(),
            Some(Refusal::FeeWindow)
        );
        assert_eq!(
            proof.encode_for(&later, &fresh.coins()[0]).err(),
            Some(Refusal::FeeWindow)
        );
    }
}
