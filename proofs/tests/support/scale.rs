use ghost_proofs::*;

/// Example chain constants of protocol version 2, not Ghost's.
pub(super) fn params() -> ChainParams {
    ChainParams {
        chain_id: 1234u64.to_be_bytes(),
        version: PROTOCOL_VERSION_2,
        domain: [0x47; 32],
    }
}

pub(super) fn request(o: &SaltedCoinOpening) -> CoinRevealV2Request {
    let leaf = coin_commitment_v2(&coin_fingerprint_v2(&o.s, &o.r, &o.b, &o.salt, &EMPTY_RULE), &o.v);
    CoinRevealV2Request {
        root: merkle_root(Tree::Coin, &leaf, o.position, &o.path),
        recipient: [0x11; 20],
        out: amount_word(600_000),
        fee: amount_word(21),
        remainder_note: [0x33; NOTE_V3_BYTES],
        remainder_tag: [0x5a; REMAINDER_TAG_BYTES],
    }
}
