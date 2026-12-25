use super::receipt_rlp::{rlp_bytes, rlp_list, rlp_uint};
use ghost_client::receipts::COIN_TREE_ACCOUNT;

pub(super) fn log(topics: &[[u8; 32]], data: &[u8]) -> Vec<u8> {
    let topics: Vec<Vec<u8>> = topics.iter().map(|t| rlp_bytes(t)).collect();
    rlp_list(&[rlp_bytes(&COIN_TREE_ACCOUNT), rlp_list(&topics), rlp_bytes(data)])
}

pub(super) fn receipt(logs: &[Vec<u8>]) -> Vec<u8> {
    let body = rlp_list(&[rlp_uint(1), rlp_uint(21_000), rlp_bytes(&[0u8; 256]), rlp_list(logs)]);
    [vec![0x50], body].concat()
}
