//! Preparing, holding and using a data commitment (spec 04).
//!
//! Keep the key from [`prepare_data_commit`] private. A separate payer can
//! set a maximum debit. On the holder's side, use [`PreparedDataCommit::checked_funding`]
//! to check the saved key, original content and any saved copy before
//! giving the payer the request. Check signed bytes with [`DataFunding::verify`]
//! before submission. The funding account is public. After settlement, recover
//! the record with [`ProvenChain::restore_data_from_receipts`] and the same
//! chain identifier. [`FoundData::prove_data_reveal`] takes the holder's key
//! and the checked record without asking the caller to handle an opening.
//!
//! For a file larger than memory, use [`prepare_data_commit_from_reader`]
//! and [`PreparedDataCommit::checked_funding_from_reader`] with separate
//! passes over the file. Check a recovered record with [`FoundData::matches_reader`].
//!
//! To keep a copy of the bytes use [`prepare_data_with_copy`] instead.
//! Store the encrypted copy separately. On recovery, [`FoundData::open_data_copy`]
//! checks both the copy and its correspondence to the commitment before
//! returning any content. The chain stores neither the file nor its location.
//!
//! A verifier calls [`ProvenChain::issue_data_hold`], keeps the issued
//! challenge and shares its public parameters and context. The holder uses
//! [`FoundData::prove_data_hold`] and returns just the proof. The verifier
//! calls [`IssuedDataHold::verify`] on its own challenge. This is off chain
//! and can be repeated with fresh challenges without spending.
//!
//! A reveal or revocation publishes the content fingerprint. Anyone with a candidate
//! file can compare it. Neither action sends the file or its decryption key.
//! Revocation consumes the commitment and cannot erase existing copies.
//!
//! For a new spend use [`ProvenChain::data_reveal_fee`]. Before sending,
//! call [`BuiltDataReveal::encode_for`] with the latest checked record.
//! The result is a complete native transaction. This library never sends it.

mod backup;
mod copy;
mod funding;
mod hold;
mod reader;
mod wire;
pub use backup::DataBackupError;
pub use copy::{DataCopyError, EncryptedDataCopy, prepare_data_with_copy};
pub use funding::{DATA_COMMIT_ENTRY, DataFunding, DataFundingError, DataFundingTerms};
pub use hold::{DataHoldTerms, IssuedDataHold};
pub use reader::prepare_data_commit_from_reader;
pub use wire::{DATA_REVEAL_BYTES, DATA_REVEAL_GAS, DATA_REVEAL_TX_TYPE};

use core::fmt;

use ghost_proofs::{
    ChainParams, DataReveal, DataRevealRequest, EMPTY_RULE, PROTOCOL_VERSION_1, Proof, ProofError,
    SaltedDataOpening, prove_salted_data_reveal,
};
use rand_core::CryptoRng;

use crate::lookup::{ZERO_TAG, lookup_tag};
use crate::wipe::wipe;
use crate::{
    Amount, Capsule, Commitment, Content, DATA_RESERVE_WEI, DATA_V2, DataMarkerStatus, DataPurpose, FoundData,
    NoteContents, PhantomKey, ProvenChain, Rule, SALTED_COMMIT_DATA_BYTES, Salt, encrypt_note,
    salted_commit_data,
};

/// Why a data commit, holding proof or authorization failed.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DataError {
    /// The reader ended early or supplied more bytes than declared.
    ContentLength,
    /// The source could not be read through the final end-of-file check.
    Read,
    /// A reserved all-zero commit fingerprint or lookup tag.
    ReservedField,
    /// The selected tip or its network rules changed after recovery.
    WrongTip,
    /// The commitment was already revealed or revoked at this tip.
    Spent,
    /// The supplied key does not open this commitment.
    WrongKey,
    /// The fee must be positive and fit the data reserve.
    Fee,
    /// A necessary checked fee header is missing or has invalid gas fields.
    FeeHeader,
    /// A fee calculation exceeded the client's numeric range.
    FeeRange,
    /// Neither the current nor the preceding window matches this fee.
    FeeWindow,
    /// The fee is below the next block's base fee times the data gas.
    FeeCover,
    /// This authorization belongs to a different data record or root.
    RecordMismatch,
    /// The requested data tree is missing or has not settled.
    NoSettledRoot,
    /// The selected network or roots no longer match the issued challenge.
    StaleChallenge,
    /// The proof does not fit the node's fixed proof field.
    ProofSize,
    /// The proof system refused this opening or request.
    Proof(ProofError),
}

impl fmt::Display for DataError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ContentLength => f.write_str("the file length differs from the declared length"),
            Self::Read => f.write_str("could not read the complete file"),
            Self::ReservedField => f.write_str("reserved data commit field"),
            Self::WrongTip => f.write_str("repeat data recovery against the selected tip"),
            Self::Spent => f.write_str("the data commitment has already been used"),
            Self::WrongKey => f.write_str("this key does not open the data commitment"),
            Self::Fee => f.write_str("the data fee must be positive and within the reserve"),
            Self::FeeHeader => f.write_str("a checked header with valid fee fields is required"),
            Self::FeeRange => f.write_str("the data fee exceeds the supported range"),
            Self::FeeWindow => f.write_str("the data fee does not match an accepted window"),
            Self::FeeCover => f.write_str("the data fee cannot cover the next block"),
            Self::RecordMismatch => f.write_str("the proof and the recovered data record do not match"),
            Self::NoSettledRoot => f.write_str("a checked settled data root is required"),
            Self::StaleChallenge => f.write_str("the checked chain no longer matches this challenge"),
            Self::ProofSize => f.write_str("the data proof exceeds the transaction field"),
            Self::Proof(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for DataError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Proof(error) => Some(error),
            _ => None,
        }
    }
}

/// The public side of a new data commitment. It carries no bearer key,
/// plaintext content, unencrypted content fingerprint or spend marker.
pub struct PreparedDataCommit {
    chain_id: u64,
    payload: [u8; SALTED_COMMIT_DATA_BYTES],
    leaf: Commitment,
}

impl PreparedDataCommit {
    /// The chain on which the encrypted note can be recovered.
    pub fn chain_id(&self) -> u64 {
        self.chain_id
    }

    /// The complete salted input to the data commit entry.
    pub fn payload(&self) -> &[u8; SALTED_COMMIT_DATA_BYTES] {
        &self.payload
    }

    /// Exact transaction value, excluding account gas.
    pub fn value(&self) -> Amount {
        Amount::new(DATA_RESERVE_WEI).expect("the data reserve fits an amount")
    }

    /// The leaf to expect in a successful commit receipt.
    pub fn leaf(&self) -> Commitment {
        self.leaf
    }
}

/// Prepare one commitment to any byte string with a new Phantom Key.
/// Back up the key privately before sending the commit. Give a new file
/// a new key. The random source must be cryptographically secure.
pub fn prepare_data_commit<R: CryptoRng + ?Sized>(
    chain_id: u64,
    content: &Content,
    rng: &mut R,
) -> Result<(PhantomKey, PreparedDataCommit), DataError> {
    prepare_fingerprint(chain_id, content.len() as u64, content.fingerprint(), rng)
}

// Both input paths generate the same note and payment from checked bytes.
fn prepare_fingerprint<R: CryptoRng + ?Sized>(
    chain_id: u64,
    content_length: u64,
    fingerprint: crate::ContentFingerprint,
    rng: &mut R,
) -> Result<(PhantomKey, PreparedDataCommit), DataError> {
    let key = PhantomKey::generate_default(rng);
    let commit = key.data_commit_from_fingerprint(fingerprint, Salt::random(rng));
    let note_key = key.note_key();
    let tag = lookup_tag(&note_key, 0);
    if commit.fingerprint.as_bytes() == &[0; 32] || tag == ZERO_TAG {
        return Err(DataError::ReservedField);
    }
    let contents = NoteContents {
        type_tag: DATA_V2,
        number: 0,
        amount: Amount::new(0).expect("zero fits an amount"),
        content_fingerprint: commit.content_fingerprint,
        content_length,
        rule: Rule::EMPTY,
        salt: commit.salt,
    };
    let note = encrypt_note(&note_key, chain_id, &commit.commitment, &contents, &Capsule::empty(), rng);
    let payload = salted_commit_data(&commit.fingerprint, &commit.salt, &note, &tag);
    Ok((key, PreparedDataCommit { chain_id, payload, leaf: commit.commitment }))
}

/// The holder's public choices. The commitment, root, chain identifier
/// and genesis domain come from checked recovery.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DataRevealTerms {
    /// Reveal or revoke. Either consumes the same marker.
    pub purpose: DataPurpose,
    /// Optional verifier or recipient address, zero for none. No payout.
    pub party: [u8; 20],
    /// The applicable window fee in wei. The remaining reserve is forfeited.
    pub fee: Amount,
}

/// A complete data authorization. Anyone with it can submit it.
pub struct BuiltDataReveal {
    params: ChainParams,
    network: crate::header_sample::Network,
    statement: DataReveal,
    proof: Proof,
}

impl BuiltDataReveal {
    /// Chain identifier, data protocol version and genesis domain.
    pub fn params(&self) -> &ChainParams {
        &self.params
    }

    /// Public inputs, including the content fingerprint and spend marker.
    pub fn statement(&self) -> &DataReveal {
        &self.statement
    }

    /// The proof to check with [`ghost_proofs::verify_salted_data_reveal`].
    pub fn proof(&self) -> &Proof {
        &self.proof
    }
}

struct Inputs {
    opening: SaltedDataOpening,
    randomness: [u8; 32],
}

impl Drop for Inputs {
    fn drop(&mut self) {
        let o = &mut self.opening;
        wipe(&mut o.s);
        wipe(&mut o.r);
        wipe(&mut o.b);
        wipe(&mut o.salt);
        wipe(&mut o.cf);
        for sibling in &mut o.path {
            wipe(sibling);
        }
        wipe(&mut self.randomness);
    }
}

impl ProvenChain {
    fn data_params(&self, chain_id: u64) -> ChainParams {
        ChainParams {
            chain_id: chain_id.to_be_bytes(),
            version: PROTOCOL_VERSION_1,
            domain: self.expected_genesis_hash(),
        }
    }
}

impl FoundData {
    fn matches_key(&self, key: &PhantomKey) -> bool {
        let commit = self.commit();
        key.data_commit_from_fingerprint(commit.content_fingerprint, commit.salt) == *commit
    }

    fn require_unspent(&self, current: &ProvenChain) -> Result<(), DataError> {
        self.absence_at(current).map(|_| ())
    }

    fn absence_at(&self, current: &ProvenChain) -> Result<&ghost_proofs::AbsenceWitness, DataError> {
        match self.status_at(current).map_err(|_| DataError::WrongTip)? {
            DataMarkerStatus::Unspent { witness } => Ok(witness),
            DataMarkerStatus::Spent { .. } => Err(DataError::Spent),
        }
    }

    /// Prove a single reveal or revocation locally. The supplied chain
    /// must still be the selected chain at the tip used for recovery.
    /// The original file is optional, including when revoking a lost file.
    /// Check [`Self::matches_content`] or [`Self::matches_reader`] before claiming a file matches.
    ///
    /// Supply [`ProvenChain::data_reveal_fee`] or a still valid previous
    /// window fee. Both the reserve and the cover rule are checked.
    /// Inclusion depends on the node's fee and chain checks at that time.
    /// Proving does not mark the commitment spent. Only inclusion does.
    pub fn prove_data_reveal<R: CryptoRng + ?Sized>(
        &self,
        current: &ProvenChain,
        key: &PhantomKey,
        terms: DataRevealTerms,
        rng: &mut R,
    ) -> Result<BuiltDataReveal, DataError> {
        self.require_unspent(current)?;
        if !(1..=DATA_RESERVE_WEI).contains(&terms.fee.wei()) {
            return Err(DataError::Fee);
        }
        if !self.matches_key(key) {
            return Err(DataError::WrongKey);
        }
        let commit = self.commit();
        current.check_data_reveal_fee(terms.fee)?;
        let params = current.data_params(self.chain_id());
        let mut party = [0; 32];
        party[12..].copy_from_slice(&terms.party);
        let request = DataRevealRequest {
            purpose: terms.purpose,
            root: self.root(),
            party,
            fee: terms.fee.to_bytes(),
            rule: EMPTY_RULE,
        };
        let bytes = key.key_bytes();
        let mut inputs = Inputs {
            opening: SaltedDataOpening {
                s: *bytes.secret().as_bytes(),
                r: *bytes.reveal_secret().as_bytes(),
                b: *bytes.blinding(0).as_bytes(),
                salt: *commit.salt.as_bytes(),
                cf: *commit.content_fingerprint.as_bytes(),
                position: self.position(),
                path: *self.path(),
            },
            randomness: [0; 32],
        };
        rng.fill_bytes(&mut inputs.randomness);
        let (statement, proof) =
            prove_salted_data_reveal(&params, &inputs.opening, &request, inputs.randomness)
                .map_err(DataError::Proof)?;
        Ok(BuiltDataReveal { params, network: current.network(), statement, proof })
    }
}
