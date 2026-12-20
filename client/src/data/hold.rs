//! Repeatable holding proofs for recovered data commitments (spec 04, section 5).

use ghost_proofs::{
    ChainParams, ChallengeBook, EMPTY_RULE, HoldContext, Proof, SaltedHoldOpening, prove_data_hold,
    verify_hold_with_book,
};
use rand_core::CryptoRng;

use super::DataError;
use crate::header_sample::Network;
use crate::wipe::wipe;
use crate::{ContentFingerprint, FoundData, PhantomKey, ProvenChain};

/// The verifier's choices, made independently of the proof.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DataHoldTerms {
    /// The chain identifier the verifier expects.
    pub chain_id: u64,
    /// A settled data tree in the checked tail.
    pub tree_height: u64,
    /// The verifier's own identity.
    pub verifier: [u8; 32],
    /// The content fingerprint the verifier wants to check.
    pub content_fingerprint: ContentFingerprint,
}

/// Keep this local to the verifier from issuance through acceptance.
/// Send only [`Self::params`] and [`Self::context`] to the holder. The
/// holder learns the requested fingerprint even if no proof is made.
pub struct IssuedDataHold {
    params: ChainParams,
    context: HoldContext,
    tree_height: u64,
    network: Network,
}

impl ProvenChain {
    /// Issue a fresh challenge against a settled data root and the tip's
    /// marker root. Use a chain the verifier trusts as current, a secure
    /// random source, a monotonic clock and one authoritative challenge
    /// book. Keep the same book and clock through [`IssuedDataHold::verify`].
    pub fn issue_data_hold<R: CryptoRng + ?Sized>(
        &self,
        terms: DataHoldTerms,
        book: &mut ChallengeBook,
        now: u64,
        rng: &mut R,
    ) -> Result<IssuedDataHold, DataError> {
        let mut challenge = [0; 32];
        rng.fill_bytes(&mut challenge);
        let context = self
            .data_hold_context(
                terms.tree_height,
                terms.verifier,
                challenge,
                *terms.content_fingerprint.as_bytes(),
            )
            .ok_or(DataError::NoSettledRoot)?;
        book.issue(challenge, now).map_err(DataError::Proof)?;
        Ok(IssuedDataHold {
            params: self.data_params(terms.chain_id),
            context,
            tree_height: terms.tree_height,
            network: self.network(),
        })
    }
}

impl IssuedDataHold {
    /// The public chain identifier, protocol version and genesis domain.
    pub fn params(&self) -> &ChainParams {
        &self.params
    }

    /// The public question, including the fingerprint and challenge.
    pub fn context(&self) -> &HoldContext {
        &self.context
    }

    /// Verify the answer once against the verifier's own current chain.
    /// A changed data root at the chosen height, changed tip marker root or
    /// different network requires a new challenge. Invalid proofs do not
    /// consume a challenge. Expiration is checked again after verification.
    ///
    /// Success means the prover controlled some unspent commitment to the
    /// requested content at this state. It establishes neither the identity
    /// of a particular commitment nor exclusive control or file availability.
    pub fn verify(
        &self,
        current: &ProvenChain,
        book: &mut ChallengeBook,
        proof: &Proof,
        now: impl FnMut() -> u64,
    ) -> Result<(), DataError> {
        if current.network() != self.network
            || current.settled_data_roots(self.tree_height)
                != Some((self.context.root, self.context.marker_set_root))
        {
            return Err(DataError::StaleChallenge);
        }
        verify_hold_with_book(&self.params, book, &self.context, proof, now).map_err(DataError::Proof)
    }
}

struct Inputs {
    opening: SaltedHoldOpening,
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
        let a = &mut o.absence;
        wipe(&mut a.low_value);
        wipe(&mut a.low_next_value);
        wipe(&mut a.low_next_index);
        for sibling in &mut a.siblings {
            wipe(sibling);
        }
        wipe(&mut self.randomness);
    }
}

impl FoundData {
    /// Answer a request for this content without revealing the marker,
    /// opening or position. Check the verifier's identity before agreeing
    /// to answer. Anyone who knows the content can compare its fingerprint.
    /// Return only the proof to the verifier. No file or on-chain spend
    /// is needed. Supply a secure random source for each proof.
    pub fn prove_data_hold<R: CryptoRng + ?Sized>(
        &self,
        current: &ProvenChain,
        key: &PhantomKey,
        params: &ChainParams,
        context: &HoldContext,
        rng: &mut R,
    ) -> Result<Proof, DataError> {
        let absence = self.absence_at(current)?;
        let commit = self.commit();
        context.check().map_err(DataError::Proof)?;
        if *params != current.data_params(self.chain_id())
            || context.root != self.root()
            || context.cf != *commit.content_fingerprint.as_bytes()
            || absence.root() != Some(context.marker_set_root)
        {
            return Err(DataError::RecordMismatch);
        }
        if !self.matches_key(key) {
            return Err(DataError::WrongKey);
        }
        let bytes = key.key_bytes();
        let mut inputs = Inputs {
            opening: SaltedHoldOpening {
                s: *bytes.secret().as_bytes(),
                r: *bytes.reveal_secret().as_bytes(),
                b: *bytes.blinding(0).as_bytes(),
                salt: *commit.salt.as_bytes(),
                cf: *commit.content_fingerprint.as_bytes(),
                rule: EMPTY_RULE,
                position: self.position(),
                path: *self.path(),
                absence: *absence,
            },
            randomness: [0; 32],
        };
        rng.fill_bytes(&mut inputs.randomness);
        prove_data_hold(params, &inputs.opening, context, inputs.randomness).map_err(DataError::Proof)
    }
}
