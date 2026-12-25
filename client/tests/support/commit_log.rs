use ghost_client::{Commitment, Salt};

pub(super) fn commit_data(position: u32, leaf: &Commitment, note: &[u8], salt: Option<&Salt>) -> Vec<u8> {
    let mut data = [
        &0u32.to_be_bytes()[..],
        &position.to_be_bytes(),
        leaf.as_bytes(),
        &[0x05; 32],
        note,
    ]
    .concat();
    if let Some(salt) = salt {
        data.extend_from_slice(salt.as_bytes());
    }
    data
}
