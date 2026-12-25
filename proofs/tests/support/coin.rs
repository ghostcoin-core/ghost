use ghost_proofs::*;

#[path = "coin_path.rs"]
mod coin_path;

/// A salted coin of 1,000,000 at position 5, revealed for 600,000 and a fee
/// of 21.
pub(super) fn opening() -> SaltedCoinOpening {
    SaltedCoinOpening {
        s: [1; 32],
        r: [2; 32],
        b: [3; 32],
        salt: [0xa5; SALT_BYTES],
        v: amount_word(1_000_000),
        position: 5,
        path: coin_path::path(),
    }
}

pub(super) fn remainder() -> SaltedCoinRemainder {
    SaltedCoinRemainder {
        s: [1; 32],
        r: [2; 32],
        b: [4; 32],
        salt: [0x3c; SALT_BYTES],
        v: amount_word(1_000_000 - 600_000 - 21),
    }
}
