// Fixed test inputs only, using the ordinary checked constructor.
#[cfg(test)]
pub(crate) fn example_assignment(over: bool) -> Assignment {
    use crate::amount_word;
    let secret = [0x0e; 32];
    let policy = PolicyRule {
        policy_address: [0x50; 20],
        policy_codehash: [0x51; 32],
        params_hash: [0x52; 32],
        override_hash: policy_override_hash(&secret),
        action_tag: [0x53; 32],
        action_salt: [0x54; 32],
    };
    let input = if over {
        InputRule::with_override(policy, secret)
    } else {
        InputRule::plain()
    };
    let rule = input.checked_rule().unwrap();
    let o = SaltedCoinOpening {
        s: [1; 32],
        r: [2; 32],
        b: [3; 32],
        salt: [4; 16],
        v: amount_word(10),
        position: 0,
        path: [[9; 32]; TREE_DEPTH],
    };
    let f = coin_fingerprint_v2(&o.s, &o.r, &o.b, &o.salt, &rule);
    let root = merkle_root(
        Tree::Coin,
        &coin_commitment_v2(&f, &o.v),
        o.position,
        &o.path,
    );
    let rem = SaltedCoinRemainder {
        s: [5; 32],
        r: [6; 32],
        b: [7; 32],
        salt: [8; 16],
        v: amount_word(4),
    };
    let req = CoinRevealV2Request {
        root,
        recipient: [17; 20],
        out: amount_word(5),
        fee: amount_word(1),
        remainder_note: [3; NOTE_V3_BYTES],
        remainder_tag: [4; REMAINDER_TAG_BYTES],
    };
    let (tx, carries) = checked_reveal(&o, &input, &rem, &EMPTY_RULE, &req).unwrap();
    let w = Witness {
        opening: &o,
        input: &input,
        remainder: &rem,
        remainder_rule: &EMPTY_RULE,
    };
    let p = ChainParams {
        chain_id: 1234u64.to_be_bytes(),
        version: [0, 2],
        domain: [1; 32],
    };
    assignment(&p, &w, &tx, carries)
}
