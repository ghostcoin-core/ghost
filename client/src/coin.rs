//! Prepare an ordinary coin and check its backup before requesting payment.
//!
//! The bearer and the payer can be different people. Keep the words or
//! digits on the holder's side. Pass only the public transaction to the
//! account signer. The payer's account and the amount will be public.
//!
//! Each new payment needs a new coin. Submitting the same commitment
//! twice can pay twice for just one spendable marker. If submission was
//! uncertain, check inclusion before considering another payment.
//!
//! ```
//! use ghost_client::{Amount, CoinDraft, CommitFunding, CommitFundingTerms};
//!
//! // On the holder's device, after backing up the key from prepare_coin_commit.
//! fn payment(
//!     draft: &CoinDraft, reentered: &str, expected: Amount, terms: CommitFundingTerms,
//! ) -> Result<CommitFunding, Box<dyn std::error::Error>> {
//!     let coin = draft.check_backup(reentered, terms.chain_id, expected)?;
//!     Ok(coin.funding(terms)?)
//! }
//! ```

use core::fmt;

use rand_core::CryptoRng;

use crate::lookup::{ZERO_TAG, lookup_tag};
use crate::{
    Amount, Capsule, CommitFunding, CommitFundingError, CommitFundingTerms, Commitment, NOTE_BYTES,
    NoteContents, PhantomKey, Rule, SALT_BYTES, SALTED_COMMIT_DATA_BYTES, SALTED_COMMIT_FORMAT_VERSION, Salt,
    decrypt_note_with_capsule, encrypt_note, salted_commit_data,
};

/// Top-level ordinary coin entry of the node pinned in webapp/test/e2e/NODE_COMMIT.
pub const COIN_COMMIT_ENTRY: [u8; 20] = [
    0x67, 0x68, 0x6f, 0x73, 0x74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5,
];

/// Why a new coin could not be prepared or confirmed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum CoinCommitError {
    /// A public commit must carry at least one wei.
    Empty,
    /// The fingerprint or lookup tag is reserved by the node.
    ReservedField,
    /// The intended network or value changed.
    Intent,
    /// The re-entered text did not recover the exact payment.
    Backup,
}

impl fmt::Display for CoinCommitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Empty => "a new coin must hold at least one wei",
            Self::ReservedField => "reserved coin commitment field",
            Self::Intent => "the coin has a different chain identifier or amount",
            Self::Backup => "the backup did not recover this coin",
        })
    }
}

impl std::error::Error for CoinCommitError {}

/// An unfunded coin pending a local backup check. No private key is retained.
pub struct CoinDraft {
    coin: PreparedCoinCommit,
}

/// The public side of a coin after [`CoinDraft::check_backup`]. It contains
/// neither a bearer key nor a spend marker.
pub struct PreparedCoinCommit {
    chain_id: u64,
    amount: Amount,
    payload: [u8; SALTED_COMMIT_DATA_BYTES],
    leaf: Commitment,
}

/// Make a new bearer key and a salted coin of number zero with the empty
/// rule. Use a secure random source. Save the key privately before paying.
/// [`Amount::new`] checks the protocol maximum. A very small coin may cost
/// more to spend than it holds, so check fees before choosing the amount.
pub fn prepare_coin_commit<R: CryptoRng + ?Sized>(
    chain_id: u64,
    amount: Amount,
    rng: &mut R,
) -> Result<(PhantomKey, CoinDraft), CoinCommitError> {
    if amount.wei() == 0 {
        return Err(CoinCommitError::Empty);
    }
    let key = PhantomKey::generate_default(rng);
    let commit = key.coin_commit_with_rule(0, amount, Rule::EMPTY, Salt::random(rng));
    let note_key = key.note_key();
    let tag = lookup_tag(&note_key, 0);
    if commit.fingerprint.as_bytes() == &[0; 32] || tag == ZERO_TAG {
        return Err(CoinCommitError::ReservedField);
    }
    let contents = NoteContents::salted_coin(0, amount, Rule::EMPTY, commit.salt);
    let note = encrypt_note(
        &note_key,
        chain_id,
        &commit.commitment,
        &contents,
        &Capsule::empty(),
        rng,
    );
    let coin = PreparedCoinCommit {
        chain_id,
        amount,
        payload: salted_commit_data(&commit.fingerprint, &commit.salt, &note, &tag),
        leaf: commit.commitment,
    };
    Ok((key, CoinDraft { coin }))
}

impl CoinDraft {
    /// Read the saved words or digits again. Authenticate the exact note
    /// carried by the payment and reconstruct the fingerprint, salt, tag
    /// and leaf for the expected chain and amount. This checks that the
    /// text works. It cannot tell whether a durable backup was made.
    ///
    /// Keep the input private. Errors never include the re-entered text.
    /// A failed attempt leaves the draft available for another check.
    pub fn check_backup(
        &self,
        reentered: &str,
        chain_id: u64,
        amount: Amount,
    ) -> Result<&PreparedCoinCommit, CoinCommitError> {
        let coin = &self.coin;
        if chain_id != coin.chain_id || amount != coin.amount {
            return Err(CoinCommitError::Intent);
        }
        let key = PhantomKey::parse(reentered).map_err(|_| CoinCommitError::Backup)?;
        let note_key = key.note_key();
        // Read the note from the actual bytes to be funded. The clear
        // fields are checked by comparing the entire reconstructed payload.
        const START: usize = SALTED_COMMIT_FORMAT_VERSION.len() + 32 + SALT_BYTES;
        let note: &[u8; NOTE_BYTES] = coin.payload[START..START + NOTE_BYTES]
            .try_into()
            .expect("fixed note width");
        let (contents, capsule) = decrypt_note_with_capsule(&note_key, chain_id, &coin.leaf, note)
            .map_err(|_| CoinCommitError::Backup)?;
        if contents != NoteContents::salted_coin(0, amount, Rule::EMPTY, contents.salt)
            || capsule != Capsule::empty()
        {
            return Err(CoinCommitError::Backup);
        }
        let commit = key.coin_commit_with_rule(0, amount, Rule::EMPTY, contents.salt);
        let tag = lookup_tag(&note_key, 0);
        if commit.commitment != coin.leaf
            || salted_commit_data(&commit.fingerprint, &commit.salt, note, &tag) != coin.payload
        {
            return Err(CoinCommitError::Backup);
        }
        Ok(coin)
    }
}

impl PreparedCoinCommit {
    /// Chain identifier used to protect the note.
    pub fn chain_id(&self) -> u64 {
        self.chain_id
    }

    /// The exact transaction value before account fees.
    pub fn value(&self) -> Amount {
        self.amount
    }

    /// Complete salted input to the ordinary coin entry.
    pub fn payload(&self) -> &[u8; SALTED_COMMIT_DATA_BYTES] {
        &self.payload
    }

    /// Leaf expected in a successful coin commitment receipt.
    pub fn leaf(&self) -> Commitment {
        self.leaf
    }

    /// Set a maximum debit and prepare the exact transaction for approval.
    /// Use the payer's trusted network settings and current account nonce.
    /// The caller still checks funds, fee conditions and whether the network
    /// accepts the chosen scheme. The signer can submit as soon as it signs.
    /// Check the returned bytes with [`CommitFunding::verify`].
    pub fn funding(&self, terms: CommitFundingTerms) -> Result<CommitFunding, CommitFundingError> {
        CommitFunding::new(
            self.chain_id,
            COIN_COMMIT_ENTRY,
            self.amount,
            &self.payload,
            terms,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn backup_check_reads_the_complete_payment() {
        let mut rng = StdRng::seed_from_u64(4112);
        let amount = Amount::new(10).unwrap();
        let (key, mut draft) = prepare_coin_commit(7, amount, &mut rng).unwrap();
        let saved = key.format_groups();
        for i in 0..SALTED_COMMIT_DATA_BYTES {
            draft.coin.payload[i] ^= 1;
            assert_eq!(
                draft.check_backup(saved.as_str(), 7, amount).err(),
                Some(CoinCommitError::Backup),
                "byte {i}"
            );
            draft.coin.payload[i] ^= 1;
        }
        let leaf = draft.check_backup(saved.as_str(), 7, amount).unwrap().leaf();
        draft.coin.leaf = Commitment::from_bytes([0; 32]);
        assert_eq!(
            draft.check_backup(saved.as_str(), 7, amount).err(),
            Some(CoinCommitError::Backup)
        );
        draft.coin.leaf = leaf;

        // Even a note authenticated by this key must describe the same
        // initial coin as the fingerprint and public debit.
        let salt = Salt::from_bytes(draft.coin.payload[34..50].try_into().unwrap());
        let note_key = key.note_key();
        for contents in [
            NoteContents::salted_coin(1, amount, Rule::EMPTY, salt),
            NoteContents::salted_coin(0, Amount::new(11).unwrap(), Rule::EMPTY, salt),
            NoteContents::salted_coin(0, amount, Rule::EMPTY, Salt::random(&mut rng)),
        ] {
            let note = encrypt_note(&note_key, 7, &leaf, &contents, &Capsule::empty(), &mut rng);
            draft.coin.payload[50..430].copy_from_slice(&note);
            assert_eq!(
                draft.check_backup(saved.as_str(), 7, amount).err(),
                Some(CoinCommitError::Backup)
            );
        }
    }
}
