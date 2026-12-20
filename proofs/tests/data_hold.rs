//! The checked S3 prover needs no test features.
use ghost_proofs::*;

fn fixture() -> (ChainParams, SaltedHoldOpening, HoldContext) {
    let params =
        ChainParams { chain_id: 7u64.to_be_bytes(), version: PROTOCOL_VERSION_1, domain: [0x91; 32] };
    let mut empty = empty_leaf();
    let absence = AbsenceWitness {
        low_value: [0; 32],
        low_next_value: [0; 32],
        low_next_index: [0; MARKER_SET_INDEX_BYTES],
        position: 0,
        siblings: std::array::from_fn(|level| {
            let value = empty;
            empty = marker_set_node(level as u8, &value, &value);
            value
        }),
    };
    empty = empty_leaf();
    let o = SaltedHoldOpening {
        s: [1; 32],
        r: [2; 32],
        b: [3; 32],
        salt: [4; SALT_BYTES],
        cf: [5; 32],
        rule: EMPTY_RULE,
        position: 0,
        path: std::array::from_fn(|level| {
            let value = empty;
            empty = tree_node(Tree::Data, level as u8, &value, &value);
            value
        }),
        absence,
    };
    let fingerprint = data_fingerprint_v2(&o.s, &o.r, &o.b, &o.salt, &o.cf, &o.rule);
    let ctx = HoldContext {
        type_tag: DATA_V2,
        root: merkle_root(Tree::Data, &data_commitment_v2(&fingerprint), o.position, &o.path),
        marker_set_root: o.absence.root().unwrap(),
        cf: o.cf,
        verifier: [6; 32],
        challenge: [7; 32],
    };
    (params, o, ctx)
}

#[test]
fn standard_prover_and_verifier_agree_on_the_existing_statement() {
    let (params, opening, ctx) = fixture();
    let proof = prove_data_hold(&params, &opening, &ctx, [8; 32]).unwrap();
    verify_hold(&params, &ctx, &proof).unwrap();
    verify_hold_framed(&params, &ctx, proof.as_bytes()).unwrap();
    #[cfg(feature = "unsettled-points-test")]
    assert_eq!(proof, prove_salted_hold(&params, &opening, &ctx, [8; 32]).unwrap());
}

#[test]
fn refusal_before_proving_requires_no_test_features() {
    let (params, mut o, mut ctx) = fixture();
    let check = |opening: &SaltedHoldOpening, request: &HoldContext| {
        prove_data_hold(&params, opening, request, [9; 32]).unwrap_err()
    };
    let wrong = ChainParams { version: PROTOCOL_VERSION_2, ..params.clone() };
    assert_eq!(prove_data_hold(&wrong, &o, &ctx, [9; 32]), Err(ProofError::Rejected));
    ctx.type_tag = COIN_V2;
    assert_eq!(check(&o, &ctx), ProofError::HoldCoinUnsettled);
    ctx.type_tag = [1, 2];
    assert_eq!(check(&o, &ctx), ProofError::UnknownType);
    ctx.type_tag = DATA_V2;
    ctx.cf[0] ^= 1;
    assert_eq!(check(&o, &ctx), ProofError::WrongContentFingerprint);
    ctx.cf = o.cf;
    o.rule[31] = 1;
    assert_eq!(check(&o, &ctx), ProofError::RuleNotEmpty);
    o.rule = EMPTY_RULE;
    o.position = 1;
    assert_eq!(check(&o, &ctx), ProofError::NotInTree);
    o.position = 0;
    o.salt[0] ^= 1;
    assert_eq!(check(&o, &ctx), ProofError::NotInTree);
    o.salt[0] ^= 1;
    o.absence.position = 1 << MARKER_SET_DEPTH;
    assert_eq!(check(&o, &ctx), ProofError::NotInMarkerSet);
    o.absence.position = 0;
    o.absence.siblings[0][0] ^= 1;
    assert_eq!(check(&o, &ctx), ProofError::NotInMarkerSet);
}

#[test]
fn membership_of_a_low_leaf_alone_does_not_establish_absence() {
    let (params, mut o, mut ctx) = fixture();
    let marker = data_marker_v2(&o.r, &o.b, &o.salt);
    let zero = [0; 32];
    let one = {
        let mut n = zero;
        n[31] = 1;
        n
    };
    let last = [255; 32];
    assert!(one < marker && marker < last);
    for (lo, hi) in [(marker, zero), (last, zero), (zero, marker), (zero, one)] {
        o.absence.low_value = lo;
        o.absence.low_next_value = hi;
        ctx.marker_set_root = o.absence.root().unwrap();
        assert_eq!(prove_data_hold(&params, &o, &ctx, [10; 32]), Err(ProofError::NotInMarkerSet));
    }
}
