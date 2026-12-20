//! Direct field checks on the serialized outputs of the data lifecycle.
//! The content fingerprint is public in the question and the spend. Shared
//! roots, constants, timing and correlations outside the fields are separate.

use ghost_client::{DataCommit, PhantomKey, key_lookup_tag};

pub(super) fn contains(bytes: &[u8], value: &[u8]) -> bool {
    bytes.windows(value.len()).any(|w| w == value)
}

// Keep secret values out of assertion diagnostics.
pub(super) fn no_key(bytes: &[u8], key: &PhantomKey) {
    let parts = key.key_bytes();
    for value in [
        &parts.as_bytes()[1..],
        parts.secret().as_bytes(),
        parts.reveal_secret().as_bytes(),
        parts.blinding(0).as_bytes(),
        parts.note_key().as_bytes(),
        parts.data_key().as_bytes(),
    ] {
        assert!(!contains(bytes, value));
    }
}

pub(super) fn links_commit(bytes: &[u8], key: &PhantomKey, c: &DataCommit) -> bool {
    contains(bytes, c.commitment.as_bytes())
        || contains(bytes, c.fingerprint.as_bytes())
        || contains(bytes, c.salt.as_bytes())
        || contains(bytes, &key_lookup_tag(key, 0))
}

pub(super) fn holding(bytes: &[u8], key: &PhantomKey, c: &DataCommit) {
    no_key(bytes, key);
    assert!(!links_commit(bytes, key, c));
    assert!(!contains(bytes, c.marker.as_bytes()));
}
