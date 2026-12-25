use super::CHAIN_ID;
use ghost_client::note::{chacha20poly1305_seal, note_associated_data};
use ghost_client::{Commitment, PhantomKey};

/// `plaintext` sealed under `key`'s note key for `leaf` into a note of
/// `N` bytes: nonce, ciphertext, tag.
pub(super) fn seal_as<const N: usize>(
    key: &PhantomKey,
    leaf: &Commitment,
    plaintext: &[u8],
    nonce: [u8; 12],
) -> [u8; N] {
    assert_eq!(N, 12 + plaintext.len() + 16);
    let mut note = [0u8; N];
    note[..12].copy_from_slice(&nonce);
    note[12..N - 16].copy_from_slice(plaintext);
    let tag = chacha20poly1305_seal(
        key.note_key().as_bytes(),
        &nonce,
        &note_associated_data(CHAIN_ID, leaf),
        &mut note[12..N - 16],
    );
    note[N - 16..].copy_from_slice(&tag);
    note
}
