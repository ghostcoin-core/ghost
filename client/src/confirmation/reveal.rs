use super::{ConfirmationError, Inclusion, Network, Pair, ProvenChain, included_pair, k, keccak256};
use crate::receipts::{
    COIN_TREE_ACCOUNT, DATA_TREE_ACCOUNT, REVEAL_V2_LOG_BYTES, TAG_DATA_REVEAL_RECEIPT, TAG_REVEAL_RECEIPT,
    coin_record,
};
use crate::{
    AppendedLeaf, BuiltCoinReveal, BuiltDataReveal, COIN_REVEAL_BYTES, CoinRecord, CoinSpendError,
    DATA_REVEAL_BYTES, DATA_REVEAL_TX_TYPE, DataError, FoundData, NOTE_BYTES, REVEAL_TX_TYPE, REVEAL_VERSION,
    RecoveredCoin,
};

/// Identifies a particular spend across changes of fee window and tip.
/// Holds only the selected network and a hash of the complete transaction.
/// It contains no key, proof, opening or link to the original commitment.
///
/// Keep this locally when submitting the bytes from
/// [`BuiltCoinReveal::encode_tracked`] or [`BuiltDataReveal::encode_tracked`].
/// The endpoint's answer must not choose which transaction to confirm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PendingReveal {
    network: Network,
    hash: [u8; 32],
}

impl BuiltCoinReveal {
    /// Run all checks of [`Self::encode_for`] and identify the exact
    /// payment or change of bearer to look for after submission.
    pub fn encode_tracked(
        &self,
        current: &ProvenChain,
        record: &RecoveredCoin,
    ) -> Result<(Vec<u8>, PendingReveal), CoinSpendError> {
        let bytes = self.encode_for(current, record)?;
        Ok(PendingReveal::track(current, bytes))
    }
}

impl BuiltDataReveal {
    /// Run all checks of [`Self::encode_for`] and identify the exact
    /// release or revocation to look for after submission.
    pub fn encode_tracked(
        &self,
        current: &ProvenChain,
        record: &FoundData,
    ) -> Result<(Vec<u8>, PendingReveal), DataError> {
        let bytes = self.encode_for(current, record)?;
        Ok(PendingReveal::track(current, bytes))
    }
}

impl PendingReveal {
    fn track(current: &ProvenChain, bytes: Vec<u8>) -> (Vec<u8>, Self) {
        let pending = Self {
            network: current.network(),
            hash: keccak256(&bytes),
        };
        (bytes, pending)
    }

    /// Compare this with the submission response. A match alone
    /// establishes neither inclusion nor success.
    pub fn transaction_hash(&self) -> [u8; 32] {
        self.hash
    }

    /// Require the exact transaction, a successful typed receipt at its
    /// index, and the corresponding effect in the selected block. Supply
    /// complete ordered transaction and receipt lists as consensus bytes
    /// with the limits of [`crate::CommitFunding::confirm`].
    ///
    /// The input can already be spent and the original quote can have
    /// expired. These conditions matter before submission. A competing
    /// spend of the same marker is never confirmation of this action.
    ///
    /// On error the outcome is unresolved. Refresh the selected chain
    /// and check the spend history before considering any further action.
    ///
    /// ```
    /// use ghost_client::{ConfirmationError, PendingReveal, ProvenChain};
    ///
    /// fn settled(
    ///     action: &PendingReveal, current: &ProvenChain, height: u64,
    ///     transactions: &[Vec<u8>], receipts: &[Vec<u8>],
    /// ) -> Result<bool, ConfirmationError> {
    ///     let included = action.confirm(current, height, transactions, receipts)?;
    ///     included.settled_at(current)
    /// }
    /// ```
    pub fn confirm<T: AsRef<[u8]>, R: AsRef<[u8]>>(
        &self,
        current: &ProvenChain,
        height: u64,
        transactions: &[T],
        receipts: &[R],
    ) -> Result<Inclusion, ConfirmationError> {
        if current.network() != self.network {
            return Err(ConfirmationError::Network);
        }
        let (inclusion, pair) = included_pair(current, height, self.hash, transactions, receipts)?;
        match pair.tx.first() {
            Some(&REVEAL_TX_TYPE) => {
                pair.coin_reveal()?;
            }
            Some(&DATA_REVEAL_TX_TYPE) => pair.data_reveal()?,
            _ => return Err(ConfirmationError::Effect),
        }
        Ok(inclusion)
    }
}

// These checks compare an already authenticated envelope with its
// corresponding log. Both layouts start with the type, version, chain,
// marker and root. The next word is a remainder or a data purpose.
const MARKER: usize = 1 + 2 + 8;
const WORD: usize = MARKER + 32 + 32;
const ADDRESS: usize = WORD + 32;
const OUT: usize = ADDRESS + 20;
const OUT_END: usize = OUT + 32;

impl Pair<'_> {
    pub(crate) fn coin_reveal(&self) -> Result<AppendedLeaf, ConfirmationError> {
        let bytes = self.tx;
        if bytes.len() != COIN_REVEAL_BYTES || bytes[1..3] != REVEAL_VERSION {
            return Err(ConfirmationError::Effect);
        }
        let marker = bytes[MARKER..MARKER + 32].try_into().expect("fixed marker");
        let topics = [k(TAG_REVEAL_RECEIPT, &[]), marker];
        let data = self.effect(REVEAL_TX_TYPE, &COIN_TREE_ACCOUNT, &topics)?;
        if data.len() != REVEAL_V2_LOG_BYTES {
            return Err(ConfirmationError::Effect);
        }
        let Ok(CoinRecord::Reveal {
            remainder,
            recipient,
            out,
            ..
        }) = coin_record(&topics, data)
        else {
            return Err(ConfirmationError::Effect);
        };
        let start = crate::spend::NOTE_START;
        if remainder.leaf.as_bytes() != &bytes[WORD..ADDRESS]
            || remainder.note != bytes[start..start + NOTE_BYTES]
            || recipient != bytes[ADDRESS..OUT]
            || out != bytes[OUT..OUT_END]
        {
            return Err(ConfirmationError::Effect);
        }
        Ok(remainder)
    }

    fn data_reveal(&self) -> Result<(), ConfirmationError> {
        let bytes = self.tx;
        if bytes.len() != DATA_REVEAL_BYTES || bytes[1..3] != ghost_proofs::PROTOCOL_VERSION_1 {
            return Err(ConfirmationError::Effect);
        }
        let marker = bytes[MARKER..MARKER + 32].try_into().expect("fixed marker");
        let topics = [k(TAG_DATA_REVEAL_RECEIPT, &[]), marker];
        let data = self.effect(DATA_REVEAL_TX_TYPE, &DATA_TREE_ACCOUNT, &topics)?;
        // The node publishes the last byte of the 32-byte purpose word
        // followed by the party. The other purpose bytes and output are zero.
        if bytes[WORD..ADDRESS - 1] != [0; 31]
            || !matches!(bytes[ADDRESS - 1], 1 | 2)
            || bytes[OUT..OUT_END] != [0; 32]
            || data != &bytes[ADDRESS - 1..OUT]
        {
            return Err(ConfirmationError::Effect);
        }
        Ok(())
    }
}
