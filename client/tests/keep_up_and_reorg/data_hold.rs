//! The verifier chooses the question. Only proof bytes travel back.
use super::*;
use ghost_client::{DataError, DataHoldTerms, IssuedDataHold};
use ghost_proofs::{ChallengeBook, Proof, ProofError, verify_hold};

fn terms() -> DataHoldTerms {
    let contents = Content::new(field(COMMITS, EXAMPLE, "content-ascii").as_bytes().to_vec());
    DataHoldTerms {
        chain_id: CHAIN_ID,
        tree_height: 1,
        verifier: [90; 32],
        content_fingerprint: contents.fingerprint(),
    }
}

fn answer(
    found: &FoundData,
    current: &ProvenChain,
    question: &IssuedDataHold,
    rng: &mut StdRng,
) -> Result<Proof, DataError> {
    found.prove_data_hold(current, &holder(), question.params(), question.context(), rng)
}

#[test]
fn a_fresh_challenge_can_be_repeated_but_an_answer_can_be_accepted_only_once() {
    let mut sampler = sampler();
    let mut rng = StdRng::seed_from_u64(351);
    let a = example(EXAMPLE, &mut rng);
    let root = data_root(std::slice::from_ref(&a));
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    let mut entries = vec![(vec![receipt(1, &[commit(0, &a)])], root), (vec![], root), (vec![], root)];
    let (before, blocks) = history(&mut sampler, entries.clone(), empty);
    let records = restore(&before, &blocks, 1).unwrap();
    let found = &records[0];
    let mut book = ChallengeBook::new(10);
    let unsettled = DataHoldTerms { tree_height: 2, ..terms() };
    assert_eq!(
        before.issue_data_hold(unsettled, &mut book, 5, &mut rng).err(),
        Some(DataError::NoSettledRoot)
    );
    let first = before.issue_data_hold(terms(), &mut book, 5, &mut rng).unwrap();
    let next = before.issue_data_hold(terms(), &mut book, 6, &mut rng).unwrap();
    assert_ne!(first.context().challenge, next.context().challenge);
    assert_eq!(first.context().verifier, terms().verifier);
    assert_eq!(first.params().domain, before.expected_genesis_hash());
    assert_eq!(first.context().root, root);
    assert_eq!(first.context().marker_set_root, empty);
    let proof = answer(found, &before, &first, &mut rng).unwrap();
    let proof = Proof::from_bytes(proof.into_bytes());
    // Failed verification must leave the intended request usable.
    assert!(next.verify(&before, &mut book, &proof, || 6).is_err());
    assert!(first.verify(&before, &mut book, &Proof::from_bytes(vec![]), || 6).is_err());
    let mut other = first.context().clone();
    other.verifier[0] ^= 1;
    assert!(verify_hold(first.params(), &other, &proof).is_err());
    let mut unknown = ChallengeBook::new(10);
    assert_eq!(
        first.verify(&before, &mut unknown, &proof, || 7),
        Err(DataError::Proof(ProofError::ChallengeUnknown))
    );
    first.verify(&before, &mut book, &proof, || 7).unwrap();
    assert_eq!(
        first.verify(&before, &mut book, &proof, || 8),
        Err(DataError::Proof(ProofError::ChallengeUsed))
    );

    let another = answer(found, &before, &next, &mut rng).unwrap();
    assert_ne!(another, proof);
    for response in [&proof, &another] {
        fields::holding(response.as_bytes(), &holder(), found.commit());
    }
    assert!(matches!(found.status_at(&before), Ok(DataMarkerStatus::Unspent { .. })));
    // One more block changed neither of the selected roots.
    entries.push((vec![], root));
    let (later, recent) = history(&mut sampler, entries, empty);
    next.verify(&later, &mut book, &another, || 9).unwrap();

    // An answer valid at the start can expire during verification.
    let k = holder();
    let (mut session, _) = before.begin_data_recovery(&k, CHAIN_ID, 1, blocks).unwrap();
    let refreshed = session.refresh(&later, 1, recent.into_iter().skip(1)).unwrap();
    let last = later.issue_data_hold(terms(), &mut book, 10, &mut rng).unwrap();
    let late = answer(&refreshed[0], &later, &last, &mut rng).unwrap();
    let mut clock = [19, 20].into_iter();
    assert_eq!(
        last.verify(&later, &mut book, &late, || clock.next().unwrap()),
        Err(DataError::Proof(ProofError::ChallengeExpired))
    );
    assert!(clock.next().is_none());
}

#[test]
fn stale_membership_and_either_kind_of_spend_end_the_old_answer() {
    let mut sampler = sampler();
    let mut rng = StdRng::seed_from_u64(352);
    let a = example(EXAMPLE, &mut rng);
    let b = example(SECOND, &mut rng);
    let root = data_root(&[a.clone(), b.clone()]);
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    let used = hex(field(TREES, "marker-set-one-marker", "root"));
    let entries =
        vec![(vec![receipt(1, &[commit(0, &a), commit(1, &b)])], root), (vec![], root), (vec![], root)];
    let (before, blocks) = history(&mut sampler, entries.clone(), empty);
    let records = restore(&before, &blocks, 1).unwrap();
    let mut book = ChallengeBook::new(20);
    let issued = before.issue_data_hold(terms(), &mut book, 1, &mut rng).unwrap();
    let old = answer(&records[0], &before, &issued, &mut rng).unwrap();
    let replaced = checked(&mut sampler, data_root(&[b]), false);
    assert_eq!(issued.verify(&replaced, &mut book, &old, || 2), Err(DataError::StaleChallenge));
    let mut other_network = HeaderSampler::new(
        &Branch::genesis().drafts[0].rlp(),
        ChainParams { future_drift: CHAIN.future_drift + 1, ..CHAIN },
        SampleSettings {
            tail_headers: TAIL,
            check: HeaderCheck::Sampled { attacker_ratio: 0.5, assurance_bits: 4.0 },
        },
    )
    .unwrap();
    let (wrong, _) = history(&mut other_network, entries.clone(), empty);
    assert_eq!(before.tip_hash(), wrong.tip_hash());
    assert_eq!(issued.verify(&wrong, &mut book, &old, || 2), Err(DataError::StaleChallenge));
    let k = holder();
    let (mut session, _) = before.begin_data_recovery(&k, CHAIN_ID, 1, blocks.iter().cloned()).unwrap();
    assert!(matches!(session.refresh(&wrong, 1, blocks.into_iter().skip(1)), Err(DataHistoryError::Chain { .. })));
    for purpose in [1, 2] {
        let mut changed = entries.clone();
        changed[2].0.push(spend(purpose));
        let (after, history) = history(&mut sampler, changed, used);
        assert_eq!(issued.verify(&after, &mut book, &old, || 3), Err(DataError::StaleChallenge));
        assert_eq!(answer(&records[0], &after, &issued, &mut rng), Err(DataError::WrongTip));
        let fresh = after.issue_data_hold(terms(), &mut book, 4, &mut rng).unwrap();
        let spent = session.refresh(&after, 1, history.into_iter().skip(1)).unwrap();
        assert_eq!(
            spent[0].spent_purpose_at(&after).unwrap(),
            Some(if purpose == 1 { DataPurpose::Reveal } else { DataPurpose::Revoke })
        );
        assert_eq!(answer(&spent[0], &after, &fresh, &mut rng), Err(DataError::Spent));
        // A second commitment to the same file is still usable. Its
        // private witness must now be for the nonempty marker set.
        assert_eq!(answer(&spent[1], &after, &issued, &mut rng), Err(DataError::RecordMismatch));
        if purpose == 2 {
            let proof = answer(&spent[1], &after, &fresh, &mut rng).unwrap();
            fresh.verify(&after, &mut book, &proof, || 5).unwrap();
        }
    }
    book.check(&issued.context().challenge, 6).unwrap();
}

#[test]
fn the_holder_requires_the_right_key_content_chain_and_roots() {
    let mut rng = StdRng::seed_from_u64(353);
    let leaves = [example(EXAMPLE, &mut rng)];
    let chain = checked(&mut sampler(), data_root(&leaves), false);
    let markers = chain.check_data_markers(&[]).unwrap();
    let records = chain.restore_data(&holder(), CHAIN_ID, 1, &leaves, &markers).unwrap();
    let issued = chain.issue_data_hold(terms(), &mut ChallengeBook::new(20), 1, &mut rng).unwrap();
    let mut prove = |k: &PhantomKey, params: &ghost_proofs::ChainParams, ctx: &ghost_proofs::HoldContext| {
        records[0].prove_data_hold(&chain, k, params, ctx, &mut rng)
    };
    let ctx = issued.context();
    let params = issued.params();
    let other = key();
    let own = holder();
    assert_eq!(prove(&other, params, ctx), Err(DataError::WrongKey));
    let mut changed = ctx.clone();
    changed.type_tag = ghost_client::COIN_V2;
    assert_eq!(prove(&own, params, &changed), Err(DataError::Proof(ProofError::HoldCoinUnsettled)));
    for field in 0..3 {
        let mut other = ctx.clone();
        match field {
            0 => other.cf[31] ^= 1,
            1 => other.root[0] ^= 1,
            _ => other.marker_set_root[0] ^= 1,
        }
        assert_eq!(prove(&own, params, &other), Err(DataError::RecordMismatch));
        let mut different = params.clone();
        match field {
            0 => different.version[1] ^= 1,
            1 => different.domain[0] ^= 1,
            _ => different.chain_id[1] ^= 1,
        }
        assert_eq!(prove(&own, &different, ctx), Err(DataError::RecordMismatch));
    }
}
