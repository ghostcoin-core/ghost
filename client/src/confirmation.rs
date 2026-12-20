//! Confirmation of a particular transaction against a selected header.
//!
//! Keep the expected transaction hash locally. A node's transaction hash,
//! index and status are hints for finding the block. The evidence is the
//! block's two complete lists in consensus order. The same index must hold
//! the approved bytes and a successful receipt with the expected effect.
//!
//! A confirmation is relative to a checked chain. Check the branch again
//! before relying on it. Inclusion does not establish finality, availability
//! of the balance, or independent validation of the execution of the block.
//! A failed check alone is never a reason to pay again.

use core::fmt;

use crate::account::ACCOUNT_TX_TYPE;
use crate::commit::{salted_coin_commitment, salted_commit_note, salted_data_commitment};
use crate::hash::{k, keccak256};
use crate::header_sample::Network;
use crate::receipts::{
    COIN_TREE_ACCOUNT, DATA_TREE_ACCOUNT, TAG_COMMIT_RECEIPT, TAG_DATA_COMMIT_RECEIPT, read_receipt,
};
use crate::{
    Amount, AppendedLeaf, COIN_COMMIT_ENTRY, CommitFunding, CommitFundingError, DATA_COMMIT_ENTRY,
    Fingerprint, ProvenChain, ReceiptError, SALT_BYTES, SALTED_COMMIT_DATA_BYTES,
    SALTED_COMMIT_FORMAT_VERSION, SETTLE_DEPTH, Salt, receipts_root,
};

mod reveal;
pub use reveal::PendingReveal;

/// Why the evidence cannot confirm the intended transaction.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ConfirmationError {
    /// The requested network differs from the checked one.
    Network,
    /// The full non-genesis header is missing or no longer on this branch.
    Block,
    /// Empty, incomplete, or over the client's evidence limits.
    Body,
    /// The ordered transactions disagree with the header.
    Transactions,
    /// The ordered receipts disagree with the header.
    Receipts,
    /// The locally retained transaction hash was absent or ambiguous.
    Transaction,
    /// The approved account payment did not match the included transaction.
    Funding(CommitFundingError),
    /// Invalid consensus receipt encoding.
    Receipt(ReceiptError),
    /// Wrong transaction type, missing success, or a different log.
    Effect,
    /// The parent state or the block's ordered coin appends do not verify.
    CoinTree,
}

impl fmt::Display for ConfirmationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self {
            Self::Network => "the confirmation belongs to another network",
            Self::Block => "the selected branch lacks the required block",
            Self::Body => "missing, inconsistent or oversized block evidence",
            Self::Transactions => "the transaction root differs from the selected block",
            Self::Receipts => "the receipt root differs from the selected block",
            Self::Transaction => "the intended transaction was not found exactly once",
            Self::Funding(error) => return write!(f, "the payment differs from the request: {error}"),
            Self::Receipt(error) => return fmt::Display::fmt(error, f),
            Self::Effect => "the receipt does not confirm the intended action",
            Self::CoinTree => "the coin tree update does not match the checked headers",
        };
        f.write_str(message)
    }
}

impl std::error::Error for ConfirmationError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Funding(error) => Some(error),
            Self::Receipt(error) => Some(error),
            _ => None,
        }
    }
}

/// One position in both ordered lists of a checked block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inclusion {
    network: Network,
    height: u64,
    block_hash: [u8; 32],
    index: usize,
    hash: [u8; 32],
}

impl Inclusion {
    pub fn height(&self) -> u64 {
        self.height
    }

    pub fn block_hash(&self) -> [u8; 32] {
        self.block_hash
    }

    /// Zero-based transaction and receipt index.
    pub fn transaction_index(&self) -> usize {
        self.index
    }

    pub fn transaction_hash(&self) -> [u8; 32] {
        self.hash
    }

    /// Blocks above this inclusion. Zero means the tip itself. The full
    /// header must still be within the current chain's checked tail.
    pub fn depth_at(&self, current: &ProvenChain) -> Result<u64, ConfirmationError> {
        if self.network != current.network() {
            return Err(ConfirmationError::Network);
        }
        if current.header_at(self.height).is_none() || current.hash_at(self.height) != Some(self.block_hash) {
            return Err(ConfirmationError::Block);
        }
        current
            .tip_height()
            .checked_sub(self.height)
            .ok_or(ConfirmationError::Block)
    }

    /// Whether the block is at least [`SETTLE_DEPTH`] below this tip.
    /// A settled output can already have been spent.
    pub fn settled_at(&self, current: &ProvenChain) -> Result<bool, ConfirmationError> {
        Ok(self.depth_at(current)? >= SETTLE_DEPTH)
    }
}

/// The inclusion and leaf recorded for one particular payment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfirmedCommit {
    inclusion: Inclusion,
    appended: AppendedLeaf,
}

impl ConfirmedCommit {
    pub fn inclusion(&self) -> Inclusion {
        self.inclusion
    }

    /// The event's tree location, commitment, encrypted note and salt.
    /// Use recovery to check the tree itself and the latest spent history.
    pub fn appended(&self) -> &AppendedLeaf {
        &self.appended
    }
}

// Client resource limits, independent of the consensus rules. Require
// callers to limit transport bytes before collecting any untrusted block.
const MAX_ITEMS: usize = 4096;
const MAX_LIST_BYTES: usize = 64 * 1024 * 1024;

fn borrow_list<T: AsRef<[u8]>>(items: &[T]) -> Result<Vec<&[u8]>, ConfirmationError> {
    let mut available = MAX_LIST_BYTES;
    items
        .iter()
        .map(|item| {
            // Capture once even for adapters with interior state.
            let bytes = item.as_ref();
            if bytes.is_empty() {
                return Err(ConfirmationError::Body);
            }
            available = available
                .checked_sub(bytes.len())
                .ok_or(ConfirmationError::Body)?;
            Ok(bytes)
        })
        .collect()
}

pub(crate) struct Pair<'a> {
    index: usize,
    pub(crate) tx: &'a [u8],
    receipt: &'a [u8],
}

// The caller supplies a canonical header from its checked chain. Both
// ordered tries use the RLP of the zero-based index as the key.
pub(crate) fn check_pair<'a, T: AsRef<[u8]>, R: AsRef<[u8]>>(
    header: &[u8],
    hash: [u8; 32],
    transactions: &'a [T],
    receipts: &'a [R],
) -> Result<Pair<'a>, ConfirmationError> {
    if transactions.len() != receipts.len() || !(1..=MAX_ITEMS).contains(&transactions.len()) {
        return Err(ConfirmationError::Body);
    }
    let (tx_root, receipt_root) =
        crate::seal::execution_roots(header).map_err(|_| ConfirmationError::Block)?;
    let txs = borrow_list(transactions)?;
    let outcomes = borrow_list(receipts)?;
    if receipts_root(&txs) != tx_root {
        return Err(ConfirmationError::Transactions);
    }
    if receipts_root(&outcomes) != receipt_root {
        return Err(ConfirmationError::Receipts);
    }
    let mut matches = txs.iter().enumerate().filter(|(_, tx)| keccak256(tx) == hash);
    let (index, &tx) = matches.next().ok_or(ConfirmationError::Transaction)?;
    if matches.next().is_some() {
        return Err(ConfirmationError::Transaction);
    }
    Ok(Pair {
        index,
        tx,
        receipt: outcomes[index],
    })
}

pub(crate) fn included_pair<'a, T: AsRef<[u8]>, R: AsRef<[u8]>>(
    current: &ProvenChain,
    height: u64,
    hash: [u8; 32],
    transactions: &'a [T],
    receipts: &'a [R],
) -> Result<(Inclusion, Pair<'a>), ConfirmationError> {
    if height == 0 {
        return Err(ConfirmationError::Block);
    }
    let header = current.header_at(height).ok_or(ConfirmationError::Block)?;
    let block_hash = current.hash_at(height).ok_or(ConfirmationError::Block)?;
    let pair = check_pair(header, hash, transactions, receipts)?;
    let inclusion = Inclusion {
        network: current.network(),
        height,
        block_hash,
        index: pair.index,
        hash,
    };
    Ok((inclusion, pair))
}

impl<'a> Pair<'a> {
    // The top-level commit and ordinary reveal handlers emit exactly
    // one log. Count every log, even one emitted by another account.
    pub(crate) fn effect(
        &self,
        kind: u8,
        account: &[u8; 20],
        topics: &[[u8; 32]],
    ) -> Result<&'a [u8], ConfirmationError> {
        if self.tx.first() != Some(&kind) || self.receipt.first() != Some(&kind) || self.receipt.len() > 1024
        {
            return Err(ConfirmationError::Effect);
        }
        let mut output = None;
        let count = read_receipt(self.index, self.receipt, account, |_, success, actual, data| {
            if success && actual == topics {
                output = Some(data);
            }
            Ok(())
        })
        .map_err(ConfirmationError::Receipt)?;
        output.filter(|_| count == 1).ok_or(ConfirmationError::Effect)
    }

    pub(crate) fn commit(&self, tx: &crate::AccountTx) -> Result<AppendedLeaf, ConfirmationError> {
        let bad = ConfirmationError::Effect;
        let payload: &[u8; SALTED_COMMIT_DATA_BYTES] =
            tx.data.as_slice().try_into().map_err(|_| bad.clone())?;
        let prefix = SALTED_COMMIT_FORMAT_VERSION;
        if !payload.starts_with(&prefix) {
            return Err(bad);
        }
        let begin = prefix.len();
        let end = begin + 32;
        let fingerprint = Fingerprint::from_bytes(payload[begin..end].try_into().expect("fixed fingerprint"));
        let salt = Salt::from_bytes(payload[end..end + SALT_BYTES].try_into().expect("fixed salt"));
        let note = salted_commit_note(payload);
        let value = Amount::new(tx.value).map_err(|_| bad.clone())?;
        let (account, tag, leaf, amount) = match tx.to {
            Some(COIN_COMMIT_ENTRY) if value.wei() != 0 => (
                COIN_TREE_ACCOUNT,
                TAG_COMMIT_RECEIPT,
                salted_coin_commitment(&fingerprint, value),
                Some(value.to_bytes()),
            ),
            Some(DATA_COMMIT_ENTRY) if value.wei() == crate::DATA_RESERVE_WEI => (
                DATA_TREE_ACCOUNT,
                TAG_DATA_COMMIT_RECEIPT,
                salted_data_commitment(&fingerprint),
                None,
            ),
            _ => return Err(bad),
        };
        let data = self.effect(ACCOUNT_TX_TYPE, &account, &[k(tag, &[])])?;
        let mut expected = Vec::new();
        expected.extend_from_slice(leaf.as_bytes());
        if let Some(amount) = amount {
            expected.extend_from_slice(&amount);
        }
        expected.extend_from_slice(note);
        expected.extend_from_slice(salt.as_bytes());
        let (location, rest) = data.split_first_chunk::<8>().ok_or(bad.clone())?;
        if rest != expected {
            return Err(bad);
        }
        Ok(AppendedLeaf {
            tree_index: u32::from_be_bytes(location[..4].try_into().expect("fixed index")),
            position: u32::from_be_bytes(location[4..].try_into().expect("fixed position")),
            leaf,
            note: *note,
            salt: Some(salt),
        })
    }
}

impl CommitFunding {
    /// Match the hash returned by [`Self::verify`] and the retained
    /// request to a successful coin or data commitment at `height`.
    /// Supply both complete ordered lists as raw consensus bytes. Limit
    /// downloads before decoding. This client checks up to 4,096 items
    /// and 64 MiB per list. These limits are local to this API.
    ///
    /// Check [`Inclusion::settled_at`] on the latest selected branch.
    /// This checks the receipt's append, without replacing recovery or
    /// demonstrating that the coin or data commitment is still available.
    ///
    /// ```
    /// use ghost_client::{CommitFunding, ConfirmationError, ProvenChain};
    ///
    /// fn confirmed(
    ///     request: &CommitFunding, sent: [u8; 32], chain: &ProvenChain,
    ///     height: u64, txs: &[Vec<u8>], receipts: &[Vec<u8>],
    /// ) -> Result<bool, ConfirmationError> {
    ///     let result = request.confirm(chain, height, sent, txs, receipts)?;
    ///     result.inclusion().settled_at(chain)
    /// }
    /// ```
    pub fn confirm<T: AsRef<[u8]>, R: AsRef<[u8]>>(
        &self,
        current: &ProvenChain,
        height: u64,
        sent: [u8; 32],
        transactions: &[T],
        receipts: &[R],
    ) -> Result<ConfirmedCommit, ConfirmationError> {
        if *self.genesis_hash() != current.expected_genesis_hash() {
            return Err(ConfirmationError::Network);
        }
        let (inclusion, pair) = included_pair(current, height, sent, transactions, receipts)?;
        if self.verify(pair.tx).map_err(ConfirmationError::Funding)? != sent {
            return Err(ConfirmationError::Transaction);
        }
        Ok(ConfirmedCommit {
            inclusion,
            appended: pair.commit(self.transaction())?,
        })
    }
}

/// The coin action a signer or prover already checked locally. Retain the
/// hash of the approved bytes, never an unverified submission response.
/// This is the full-header counterpart to the sampled-chain checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoinAction {
    pub chain_id: u64,
    pub genesis: [u8; 32],
    pub transaction_hash: [u8; 32],
    /// The commitment created by a payment or the remainder of a reveal.
    pub commitment: [u8; 32],
}

impl CoinAction {
    /// Check the approved bytes and the corresponding successful coin log
    /// in this exact block of the selected chain. Supply both complete
    /// ordered lists with the limits of [`CommitFunding::confirm`]. Use
    /// the returned tree and position to check the leaf against the block.
    ///
    /// The caller chooses the network and a trusted start on it. A pinned
    /// chain need not hold genesis. This verifies inclusion of an already
    /// approved action, without redoing a private proof or establishing
    /// that the output is still unspent. Recheck if the block changes.
    pub fn confirm<T: AsRef<[u8]>, R: AsRef<[u8]>>(
        &self,
        current: &crate::HeaderChain,
        height: u64,
        block_hash: [u8; 32],
        transactions: &[T],
        receipts: &[R],
    ) -> Result<AppendedLeaf, ConfirmationError> {
        if height == 0 || current.best_hash_at(height) != Some(block_hash) {
            return Err(ConfirmationError::Block);
        }
        if current.best_hash_at(0).is_some_and(|hash| hash != self.genesis) {
            return Err(ConfirmationError::Network);
        }
        let header = current.header(&block_hash).ok_or(ConfirmationError::Block)?;
        let pair = check_pair(header, self.transaction_hash, transactions, receipts)?;
        let appended = match pair.tx.first() {
            Some(&ACCOUNT_TX_TYPE) => {
                let signed = crate::account::verify_envelope(pair.tx, self.chain_id, &self.genesis)
                    .map_err(|_| ConfirmationError::Transaction)?;
                if signed.tx.to != Some(COIN_COMMIT_ENTRY) {
                    return Err(ConfirmationError::Effect);
                }
                pair.commit(&signed.tx)?
            }
            Some(&crate::REVEAL_TX_TYPE) => {
                let coin = pair.coin_reveal()?;
                if pair.tx[3..11] != self.chain_id.to_be_bytes() {
                    return Err(ConfirmationError::Network);
                }
                coin
            }
            _ => return Err(ConfirmationError::Effect),
        };
        if appended.leaf.as_bytes() != &self.commitment {
            return Err(ConfirmationError::Effect);
        }
        Ok(appended)
    }
}
