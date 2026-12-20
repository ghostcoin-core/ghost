//! Spending a recovered ordinary coin.
//!
//! Pin the intended network and chain identifier. Read a checked history
//! with [`ProvenChain::restore_coins_from_receipts`]. Review the amount,
//! recipient and [`ProvenChain::coin_reveal_fee`] before proving, and
//! supply an explicit fee limit. Keep the proof and remainder private
//! until the payment is intended. This library never broadcasts.
//!
//! ```
//! use ghost_client::{
//!     Amount, BuiltCoinReveal, CoinSpend, CoinSpendError, CoinSpendTerms,
//!     PhantomKey, ProvenChain, RecoveredCoin,
//! };
//! use rand_core::CryptoRng;
//!
//! fn pay_balance(
//!     current: &ProvenChain, record: &RecoveredCoin, key: &PhantomKey,
//!     recipient: [u8; 20], chain_id: u64, max_fee: Amount, rng: &mut impl CryptoRng,
//! ) -> Result<BuiltCoinReveal, CoinSpendError> {
//!     let action = CoinSpend::Full { recipient };
//!     record.prove_coin_reveal(current, key, CoinSpendTerms { chain_id, max_fee, action }, rng)
//! }
//! ```
//!
//! Call [`BuiltCoinReveal::encode_for`] with the latest checked chain and
//! the record recovered at that tip. The node still checks inclusion,
//! including its current policy registry, spent markers and hidden funds.
//! A payment competing for the same coin can win until one is included.

use core::fmt;

use ghost_proofs::PROOF_FIELD_BYTES;
use rand_core::CryptoRng;

use crate::fees::{FeeClass, FeeError};
use crate::header_sample::Network;
use crate::lookup::{LOOKUP_TAG_BYTES, ZERO_TAG};
use crate::reveal::{ChainParams, CoinRevealV2, Proof};
use crate::wipe::wipe;
use crate::{
    Amount, BuiltReveal, CoinStatus, Commitment, HeaderRoot, NOTE_BYTES, PhantomKey, ProvenChain,
    REVEAL_TX_TYPE, RecoveredCoin, RemainderCoin, RevealError, RevealTerms, SETTLE_DEPTH, claim_to_new_key,
    full_reveal, partial_reveal, reveal_params,
};

// Ordinary version 2 in the pinned node's tx_ghost_private.go and reveal.go.
// Type, version, chain, marker, root, remainder, recipient, output and fee.
const PROOF_START: usize = 1 + 2 + 8 + 3 * 32 + 20 + 2 * 32;
pub(crate) const NOTE_START: usize = PROOF_START + PROOF_FIELD_BYTES;
/// The full transaction, including its type byte and fixed proof field.
pub const COIN_REVEAL_BYTES: usize = NOTE_START + NOTE_BYTES + LOOKUP_TAG_BYTES;
/// Gas charged for one ordinary version 2 coin reveal.
pub const COIN_REVEAL_GAS: u64 = 16 * COIN_REVEAL_BYTES as u64 + 21_000 + 370_000;
const _: () = assert!(COIN_REVEAL_BYTES == 1_638_987 && COIN_REVEAL_GAS == 26_614_792);

/// The intended public payment or private change of bearer.
pub enum CoinSpend<'a> {
    /// Pay a positive amount, keeping positive change under this key.
    Partial { recipient: [u8; 20], amount: Amount },
    /// Pay everything after the fee. The change note has zero value.
    Full { recipient: [u8; 20] },
    /// Move all value after the fee to number zero of a fresh key. Give
    /// the newly generated key and its re-entered words or digits. Keep
    /// both local. This checks agreement, not durable storage or whether
    /// the key has ever been used elsewhere.
    Claim {
        new_key: &'a PhantomKey,
        backup: &'a str,
    },
}

/// The holder's approved action, network identifier and fee ceiling.
pub struct CoinSpendTerms<'a> {
    /// The chain identifier used to open the note.
    pub chain_id: u64,
    /// The largest acceptable fee, in wei. Use the current quote to
    /// refuse any increase since the last review.
    pub max_fee: Amount,
    /// A partial payment, full payment or change of key.
    pub action: CoinSpend<'a>,
}

/// Why an ordinary payment could not be made or reused.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum CoinSpendError {
    /// The checked tip, network parameters or chain identifier changed.
    WrongContext,
    /// The coin's marker is already present.
    Spent,
    /// A zero remainder has no spend path.
    Empty,
    /// No settled root is available for this input yet.
    Waiting,
    /// The supplied key did not reconstruct the input.
    WrongKey,
    /// This coin needs a policy spend.
    Rule,
    /// The recipient of a public payment is the zero address.
    Recipient,
    /// Insufficient value after fees, or invalid partial payment.
    Amount,
    /// The saved words or digits do not open the intended new key.
    ClaimBackup,
    /// The current quote exceeds the holder's ceiling.
    FeeLimit,
    /// A checked reference header is missing or malformed.
    FeeHeader,
    /// Invalid fee amount or an arithmetic limit was reached.
    FeeRange,
    /// An earlier quote no longer matches either accepted window.
    FeeWindow,
    /// The quoted price cannot cover the next block.
    FeeCover,
    /// The current coin or its settled root does not match this proof.
    RecordMismatch,
    /// A marker or tag has a reserved value.
    ReservedField,
    /// The proof does not fit the fixed transaction field.
    ProofSize,
    /// A remainder could not be created or the prover refused the spend.
    Reveal(RevealError),
}

impl fmt::Display for CoinSpendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::WrongContext => "recover the coin on this network at the current tip",
            Self::Spent => "this coin is already spent",
            Self::Empty => "this coin has no value left",
            Self::Waiting => "this coin has no settled root",
            Self::WrongKey => "this key does not open the coin",
            Self::Rule => "an ordinary payment requires the empty rule",
            Self::Recipient => "a payment requires a nonzero recipient",
            Self::Amount => "a payment and any change must be positive after fees",
            Self::ClaimBackup => "the backup does not match the new key",
            Self::FeeLimit => "the fee exceeds the approved limit",
            Self::FeeHeader => "a checked header with valid fee fields is required",
            Self::FeeRange => "the fee is outside the supported range",
            Self::FeeWindow => "the fee does not match an accepted window",
            Self::FeeCover => "the fee cannot cover the next block",
            Self::RecordMismatch => "the proof and the recovered coin or settled root disagree",
            Self::ReservedField => "reserved coin reveal field",
            Self::ProofSize => "the proof exceeds the transaction field",
            Self::Reveal(error) => return error.fmt(f),
        })
    }
}

impl std::error::Error for CoinSpendError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Reveal(error) => Some(error),
            _ => None,
        }
    }
}

impl From<FeeError> for CoinSpendError {
    fn from(error: FeeError) -> Self {
        match error {
            FeeError::Amount | FeeError::Range => Self::FeeRange,
            FeeError::Header => Self::FeeHeader,
            FeeError::Window => Self::FeeWindow,
            FeeError::Cover => Self::FeeCover,
        }
    }
}

impl ProvenChain {
    /// The current window price for a new ordinary reveal after this tip.
    pub fn coin_reveal_fee(&self) -> Result<Amount, CoinSpendError> {
        FeeClass::Coin.quote(self, None).map_err(Into::into)
    }

    /// A completed reveal can also use the preceding window's fee if it
    /// still covers the next block and the reference header is available.
    pub fn check_coin_reveal_fee(&self, fee: Amount) -> Result<(), CoinSpendError> {
        FeeClass::Coin.quote(self, Some(fee.wei()))?;
        Ok(())
    }
}

/// An ordinary proof and the exact input it authorizes. No bearer key
/// is retained. The remainder and its future marker are private.
pub struct BuiltCoinReveal {
    params: ChainParams,
    network: Network,
    commitment: Commitment,
    tree: u32,
    position: u32,
    height: u64,
    fee: Amount,
    built: BuiltReveal,
}

impl RecoveredCoin {
    fn settled(&self, current: &ProvenChain, chain_id: u64) -> Result<HeaderRoot, CoinSpendError> {
        match self.status_at(current, chain_id) {
            Ok(CoinStatus::Settled(root)) => Ok(root),
            Ok(CoinStatus::Empty) => Err(CoinSpendError::Empty),
            Ok(CoinStatus::Waiting) => Err(CoinSpendError::Waiting),
            Ok(CoinStatus::Spent) => Err(CoinSpendError::Spent),
            Err(_) => Err(CoinSpendError::WrongContext),
        }
    }

    /// Prove the requested action at the current window fee, using fresh
    /// randomness. A full payment must leave a positive public payout.
    /// A claim has no public payout. Check inclusion before retrying.
    pub fn prove_coin_reveal<R: CryptoRng + ?Sized>(
        &self,
        current: &ProvenChain,
        key: &PhantomKey,
        terms: CoinSpendTerms<'_>,
        rng: &mut R,
    ) -> Result<BuiltCoinReveal, CoinSpendError> {
        let CoinSpendTerms {
            chain_id,
            max_fee,
            action,
        } = terms;
        let root = self.settled(current, chain_id)?;
        let coin = self.coin();
        let opening = key
            .coin_commit_with_salt(coin.number, coin.amount, coin.rule, coin.salt)
            .map_err(|_| CoinSpendError::Rule)?;
        if opening.commitment != coin.commitment || opening.marker != coin.marker {
            return Err(CoinSpendError::WrongKey);
        }
        if coin.marker.as_bytes() == &[0; 32] {
            return Err(CoinSpendError::ReservedField);
        }
        let fee = current.coin_reveal_fee()?;
        if fee > max_fee {
            return Err(CoinSpendError::FeeLimit);
        }
        if fee >= coin.amount {
            return Err(CoinSpendError::Amount);
        }
        let available = coin.amount.wei() - fee.wei();
        let recipient = match &action {
            CoinSpend::Partial { recipient, .. } | CoinSpend::Full { recipient } => {
                if *recipient == [0; 20] {
                    return Err(CoinSpendError::Recipient);
                }
                if let CoinSpend::Partial { amount, .. } = &action {
                    if !(1..available).contains(&amount.wei()) {
                        return Err(CoinSpendError::Amount);
                    }
                }
                if coin.next_number().is_none() {
                    return Err(CoinSpendError::Reveal(RevealError::NumbersExhausted));
                }
                *recipient
            }
            CoinSpend::Claim { new_key, backup } => {
                let next = new_key.key_bytes();
                if next.as_bytes() == key.key_bytes().as_bytes() {
                    return Err(CoinSpendError::Reveal(RevealError::ClaimToSameKey));
                }
                let saved = PhantomKey::parse(backup).map_err(|_| CoinSpendError::ClaimBackup)?;
                if next.as_bytes() != saved.key_bytes().as_bytes() {
                    return Err(CoinSpendError::ClaimBackup);
                }
                [0; 20]
            }
        };
        let (_, input) = self
            .owned_at(current, chain_id)
            .map_err(|_| CoinSpendError::WrongContext)?
            .ok_or(CoinSpendError::Waiting)?;
        let params = reveal_params(chain_id, current.expected_genesis_hash());
        let choices = RevealTerms {
            root: root.root,
            recipient,
            fee,
        };
        let mut randomness = [0; 32];
        rng.fill_bytes(&mut randomness);
        let result = match action {
            CoinSpend::Partial { amount, .. } => {
                partial_reveal(&params, key, &input, &choices, amount, rng, randomness)
            }
            CoinSpend::Full { .. } => full_reveal(&params, key, &input, &choices, rng, randomness),
            CoinSpend::Claim { new_key, .. } => claim_to_new_key(
                &params,
                key,
                &input,
                new_key,
                &choices,
                Amount::new(0).expect("zero amount"),
                rng,
                randomness,
            ),
        };
        wipe(&mut randomness);
        let built = result.map_err(CoinSpendError::Reveal)?;
        if built.reveal.remainder_tag == ZERO_TAG || built.remainder.marker.as_bytes() == &[0; 32] {
            return Err(CoinSpendError::ReservedField);
        }
        Ok(BuiltCoinReveal {
            params,
            network: current.network(),
            commitment: coin.commitment,
            tree: coin.tree_index,
            position: coin.position,
            height: root.height,
            fee,
            built,
        })
    }
}

impl BuiltCoinReveal {
    /// Chain identifier, version and genesis used in this proof.
    pub fn params(&self) -> &ChainParams {
        &self.params
    }

    /// The proposed public payment, including its fee and encrypted note.
    pub fn statement(&self) -> &CoinRevealV2 {
        &self.built.reveal
    }

    /// Keep this proof private until you are ready to authorize the spend.
    pub fn proof(&self) -> &Proof {
        &self.built.proof
    }

    /// Private details of the coin created if the payment is included.
    pub fn remainder(&self) -> &RemainderCoin {
        &self.built.remainder
    }

    /// Recheck the input and fee for the next block, then encode the
    /// complete ordinary transaction. Supply a fresh record from this
    /// exact tip, even if the chain advanced during proving.
    ///
    /// An older proof is usable if its root is still the selected settled
    /// root or a checked settled ancestor. If that header has left the
    /// checked tail and the selected root changed, make a fresh proof.
    /// These bytes authorize the transfer. Inclusion is not guaranteed.
    pub fn encode_for(
        &self,
        current: &ProvenChain,
        record: &RecoveredCoin,
    ) -> Result<Vec<u8>, CoinSpendError> {
        if current.network() != self.network {
            return Err(CoinSpendError::WrongContext);
        }
        let root = record.settled(current, u64::from_be_bytes(self.params.chain_id))?;
        let coin = record.coin();
        let tx = self.statement();
        if self.commitment != coin.commitment
            || self.tree != coin.tree_index
            || self.position != coin.position
            || &tx.marker != coin.marker.as_bytes()
            || tx.fee != self.fee.to_bytes()
        {
            return Err(CoinSpendError::RecordMismatch);
        }
        if root.root != tx.root {
            let settled = current.tip_height().checked_sub(SETTLE_DEPTH);
            if settled.is_none_or(|h| h < self.height)
                || current
                    .recovery_roots_at(self.height)
                    .is_none_or(|roots| roots.coin_tree_root != tx.root)
            {
                return Err(CoinSpendError::RecordMismatch);
            }
        }
        current.check_coin_reveal_fee(self.fee)?;
        let proof = self.proof().as_bytes();
        if proof.len() > PROOF_FIELD_BYTES {
            return Err(CoinSpendError::ProofSize);
        }
        let mut out = Vec::with_capacity(COIN_REVEAL_BYTES);
        out.push(REVEAL_TX_TYPE);
        out.extend_from_slice(&self.params.version);
        out.extend_from_slice(&self.params.chain_id);
        out.extend_from_slice(&tx.marker);
        out.extend_from_slice(&tx.root);
        out.extend_from_slice(&tx.remainder);
        out.extend_from_slice(&tx.recipient);
        out.extend_from_slice(&tx.out);
        out.extend_from_slice(&tx.fee);
        debug_assert_eq!(out.len(), PROOF_START);
        out.extend_from_slice(proof);
        out.resize(NOTE_START, 0);
        out.extend_from_slice(&tx.remainder_note);
        out.extend_from_slice(&tx.remainder_tag);
        debug_assert_eq!(out.len(), COIN_REVEAL_BYTES);
        Ok(out)
    }
}
