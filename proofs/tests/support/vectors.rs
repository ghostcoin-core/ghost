use ghost_proofs::mldsa::{self, SignedTx};

/// The known-answer vectors: public key, message, signature, made with the
/// pinned RustCrypto ml-dsa by client/tests/ml_dsa_vectors.rs.
const VECTORS: &str = include_str!("../data/ml_dsa_44_vectors.txt");

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// The vectors as transactions, account `i` the byte `i + 1` twenty times.
pub(super) fn vectors() -> Vec<SignedTx> {
    let mut out = Vec::new();
    let (mut pk, mut msg) = (None, None);
    for line in VECTORS.lines() {
        if let Some(h) = line.strip_prefix("pk ") {
            pk = Some(unhex(h));
        } else if let Some(h) = line.strip_prefix("msg ") {
            msg = Some(unhex(h));
        } else if let Some(h) = line.strip_prefix("sig ") {
            let account = [out.len() as u8 + 1; 20];
            out.push(SignedTx::new(account, pk.take().unwrap(), msg.take().unwrap(), unhex(h)));
        }
    }
    out
}

/// The vectors that sign 32 bytes, a transaction hash's length.
pub(super) fn hash_vectors() -> Vec<SignedTx> {
    vectors().into_iter().filter(|t| t.message.len() == mldsa::TX_HASH_BYTES).collect()
}
