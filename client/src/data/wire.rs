//! The deployed data layout and class fee. Match the pinned node's
//! `GhostDataRevealTx` and `ghostpriv.DataReveal` (webapp/test/e2e/NODE_COMMIT).
//! The earlier draft sizes in specs 07 and 10 predate this proof field.

use ghost_proofs::PROOF_FIELD_BYTES;

use super::{Amount, BuiltDataReveal, DataError, DataPurpose, FoundData, ProvenChain};
use crate::fees::{FeeClass, FeeError};

/// The data reveal and revocation transaction type, with version 1.
pub const DATA_REVEAL_TX_TYPE: u8 = 0x51;
// Type, version, chain, marker, root, purpose, address, zero output and fee.
const PROOF_START: usize = 1 + 2 + 8 + 3 * 32 + 20 + 2 * 32;
const NOTE_START: usize = PROOF_START + PROOF_FIELD_BYTES;
/// Envelope size including the type byte and a 156-byte fingerprint slot.
pub const DATA_REVEAL_BYTES: usize = NOTE_START + 156;
/// Gas charged for a data reveal or revocation, independent of proof length.
pub const DATA_REVEAL_GAS: u64 = 16 * DATA_REVEAL_BYTES as u64 + 21_000 + 92_300;
const _: () = assert!(DATA_REVEAL_BYTES == 1_638_747 && DATA_REVEAL_GAS == 26_333_252);

impl From<FeeError> for DataError {
    fn from(error: FeeError) -> Self {
        match error {
            FeeError::Amount => Self::Fee,
            FeeError::Header => Self::FeeHeader,
            FeeError::Range => Self::FeeRange,
            FeeError::Window => Self::FeeWindow,
            FeeError::Cover => Self::FeeCover,
        }
    }
}

impl ProvenChain {
    /// Quote the current data window for the block immediately after the
    /// checked tip. Use this for a new reveal or revocation. A high base
    /// fee can make the window unaffordable even with the entire reserve.
    pub fn data_reveal_fee(&self) -> Result<Amount, DataError> {
        self.data_fee(None)
    }

    /// Check a previously quoted fee for the next block. The previous
    /// window is eligible only if the fee still covers that block. A
    /// missing reference in the checked tail fails closed.
    pub fn check_data_reveal_fee(&self, fee: Amount) -> Result<(), DataError> {
        self.data_fee(Some(fee.wei())).map(|_| ())
    }

    fn data_fee(&self, requested: Option<u128>) -> Result<Amount, DataError> {
        FeeClass::Data.quote(self, requested).map_err(Into::into)
    }
}

impl BuiltDataReveal {
    /// Encode for the block after `current`. Supply the checked unspent
    /// record from that tip. If the tip changed during proving, recover at
    /// the same settled tree root first. A proof can be reused while that
    /// root, commitment, network, unspent status and fee are still valid.
    ///
    /// These bytes authorize the action. Share only when ready to publish
    /// the fingerprint. Inclusion still depends on the chain at that time.
    pub fn encode_for(&self, current: &ProvenChain, record: &FoundData) -> Result<Vec<u8>, DataError> {
        record.require_unspent(current)?;
        if self.network != current.network() {
            return Err(DataError::WrongTip);
        }
        let tx = &self.statement;
        if self.params.chain_id != record.chain_id().to_be_bytes()
            || tx.root != record.root()
            || &tx.marker != record.commit().marker.as_bytes()
            || &tx.cf != record.commit().content_fingerprint.as_bytes()
        {
            return Err(DataError::RecordMismatch);
        }
        // The public inputs and proof are immutable and can only be built
        // together by prove_data_reveal. Compare the whole fee word.
        let amount = u128::from_be_bytes(tx.fee[16..].try_into().expect("half a word"));
        if current.data_fee(Some(amount))?.to_bytes() != tx.fee {
            return Err(DataError::Fee);
        }
        let proof = self.proof.as_bytes();
        if proof.len() > PROOF_FIELD_BYTES {
            return Err(DataError::ProofSize);
        }
        // The node maps the envelope purpose to the proof statement's
        // different code. Only the low byte of the purpose word is set.
        let mut purpose = [0; 32];
        purpose[31] = match tx.purpose {
            DataPurpose::Reveal => 1,
            DataPurpose::Revoke => 2,
        };
        let mut out = Vec::with_capacity(DATA_REVEAL_BYTES);
        out.push(DATA_REVEAL_TX_TYPE);
        out.extend_from_slice(&self.params.version);
        out.extend_from_slice(&self.params.chain_id);
        out.extend_from_slice(&tx.marker);
        out.extend_from_slice(&tx.root);
        out.extend_from_slice(&purpose);
        out.extend_from_slice(&tx.party[12..]);
        out.extend_from_slice(&[0; 32]);
        out.extend_from_slice(&tx.fee);
        debug_assert_eq!(out.len(), PROOF_START);
        out.extend_from_slice(proof);
        out.resize(NOTE_START, 0);
        out.extend_from_slice(&tx.cf);
        out.resize(DATA_REVEAL_BYTES, 0);
        Ok(out)
    }
}
