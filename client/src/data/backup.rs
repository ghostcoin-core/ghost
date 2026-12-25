//! Check a saved key and an optional stored copy before paying for data.

use core::fmt;

use super::copy::SavedCopy;
use super::{DataCopyError, DataFunding, DataFundingError, DataFundingTerms, PreparedDataCommit};
use crate::commit::salted_commit_note;
use crate::lookup::{ZERO_TAG, lookup_tag};
use crate::{Content, DATA_V2, NoteContents, PhantomKey, decrypt_note_with_capsule, salted_commit_data};

/// A failed local backup check or payment request. No private inputs
/// appear in these errors.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum DataBackupError {
    /// The saved key could not reconstruct the exact public commitment.
    Backup,
    /// The intended plaintext differs in length or fingerprint.
    Content,
    /// The source could not be read through the final end-of-file check.
    Read,
    /// The provided encrypted copy is unusable for this file.
    Copy(DataCopyError),
    /// The payer's network or account terms do not authorize the request.
    Funding(DataFundingError),
}

impl fmt::Display for DataBackupError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Backup => f.write_str("the saved key did not recover this data commitment"),
            Self::Content => f.write_str("the file does not match the data commitment"),
            Self::Read => f.write_str("could not read the complete file"),
            Self::Copy(error) => error.fmt(f),
            Self::Funding(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for DataBackupError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Copy(error) => Some(error),
            Self::Funding(error) => Some(error),
            _ => None,
        }
    }
}

impl PreparedDataCommit {
    // Open the note in the actual public payload and rebuild every byte
    // of the request. Checking the stored leaf alone would miss a change
    // to the lookup tag or the public salt.
    fn open_backup(&self, reentered: &str) -> Result<(PhantomKey, NoteContents), DataBackupError> {
        let key = PhantomKey::parse(reentered).map_err(|_| DataBackupError::Backup)?;
        let note_key = key.note_key();
        let note = salted_commit_note(&self.payload);
        let (contents, capsule) = decrypt_note_with_capsule(&note_key, self.chain_id, &self.leaf, note)
            .map_err(|_| DataBackupError::Backup)?;
        if contents.type_tag != DATA_V2
            || contents.number != 0
            || contents.amount.wei() != 0
            || !contents.rule.is_empty()
            || !capsule.is_empty()
        {
            return Err(DataBackupError::Backup);
        }
        let commit = key.data_commit_from_fingerprint(contents.content_fingerprint, contents.salt);
        let tag = lookup_tag(&note_key, 0);
        if commit.commitment != self.leaf
            || commit.fingerprint.as_bytes() == &[0; 32]
            || tag == ZERO_TAG
            || salted_commit_data(&commit.fingerprint, &commit.salt, note, &tag) != self.payload
        {
            return Err(DataBackupError::Backup);
        }
        Ok((key, contents))
    }

    /// Check the saved key and an independent reading of the complete
    /// original against the authenticated note before giving a request
    /// to the payer. Open the file again from the beginning. Its expected
    /// length comes from the note. The reader must signal EOF at that length.
    ///
    /// This path is for holders keeping no encrypted copy. Use
    /// [`Self::checked_funding`] to verify a stored copy as well.
    pub fn checked_funding_from_reader(
        &self,
        reentered: &str,
        reader: impl std::io::Read,
        terms: DataFundingTerms,
    ) -> Result<DataFunding, DataBackupError> {
        let payment = self.funding(terms).map_err(DataBackupError::Funding)?;
        let (_, note) = self.open_backup(reentered)?;
        let fingerprint = super::reader::fingerprint(note.content_length, reader)
            .map_err(|_| DataBackupError::Read)?;
        if fingerprint != Some(note.content_fingerprint) {
            return Err(DataBackupError::Content);
        }
        Ok(payment)
    }

    /// On the holder's device, re-enter the saved words or digits, read
    /// the intended file again and supply the encrypted copy read back
    /// from storage. Pass `None` if no encrypted copy is being kept.
    /// Even a correctly encrypted copy must open to the exact file.
    ///
    /// Give only the resulting public request to a separate payer. The
    /// payer should check the network, fees and limit and use
    /// [`DataFunding::verify`] before submitting. The returned request
    /// retains no key, file, plaintext fingerprint or encrypted file copy.
    /// A successful check cannot guarantee future storage or inclusion.
    ///
    /// ```
    /// use ghost_client::{
    ///     Content, DataBackupError, DataFunding, DataFundingTerms, PreparedDataCommit,
    /// };
    ///
    /// fn payment(
    ///     prepared: &PreparedDataCommit, digits: &str, original: &Content,
    ///     saved: &[u8], terms: DataFundingTerms,
    /// ) -> Result<DataFunding, DataBackupError> {
    ///     prepared.checked_funding(digits, original, Some(saved), terms)
    /// }
    /// ```
    pub fn checked_funding(
        &self,
        reentered: &str,
        content: &Content,
        saved_copy: Option<&[u8]>,
        terms: DataFundingTerms,
    ) -> Result<DataFunding, DataBackupError> {
        let payment = self.funding(terms).map_err(DataBackupError::Funding)?;
        let (key, note) = self.open_backup(reentered)?;
        if note.content_length != content.len() as u64 {
            return Err(DataBackupError::Content);
        }
        // A truncated or oversized copy can be refused before reading
        // the entire original or allocating a second plaintext buffer.
        let saved = saved_copy
            .map(|bytes| SavedCopy::read(bytes, note.content_length))
            .transpose()
            .map_err(DataBackupError::Copy)?;
        if note.content_fingerprint != content.fingerprint() {
            return Err(DataBackupError::Content);
        }
        if let Some(saved) = saved {
            saved
                .open(&key, self.chain_id, |file| file.as_bytes() == content.as_bytes())
                .map_err(DataBackupError::Copy)?;
        }
        Ok(payment)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Amount, COIN_V2, Capsule, Commitment, ContentFingerprint, Salt, encrypt_note, prepare_data_commit,
    };
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn every_funding_byte_and_the_leaf_must_agree_with_the_backup() {
        let mut rng = StdRng::seed_from_u64(352);
        let file = Content::new(vec![3, 1, 0, 2]);
        let (key, mut prepared) = prepare_data_commit(9, &file, &mut rng).unwrap();
        let backup = key.format_groups();
        let digits = backup.as_str();
        let (_, initial) = prepared.open_backup(digits).unwrap();
        for index in 0..prepared.payload.len() {
            prepared.payload[index] ^= 1;
            assert_eq!(
                prepared.open_backup(digits).err(),
                Some(DataBackupError::Backup),
                "byte {index}"
            );
            prepared.payload[index] ^= 1;
        }
        let leaf = prepared.leaf;
        prepared.leaf = Commitment::from_bytes([0; 32]);
        assert_eq!(prepared.open_backup(digits).err(), Some(DataBackupError::Backup));
        prepared.leaf = leaf;

        // An authentic note can still be for the wrong type, number,
        // reserve, rule or file. Use a fresh nonce for each test note.
        let guard = Capsule::policy([7; 20], [9; 32], &[], [0; 32], [0; 32], [0; 32]).unwrap();
        for note in [
            NoteContents {
                type_tag: COIN_V2,
                ..initial
            },
            NoteContents { number: 1, ..initial },
            NoteContents {
                amount: Amount::new(1).unwrap(),
                ..initial
            },
            NoteContents {
                rule: guard.rule(),
                ..initial
            },
            NoteContents {
                salt: Salt::random(&mut rng),
                ..initial
            },
            NoteContents {
                content_fingerprint: ContentFingerprint::from_bytes([1; 32]),
                ..initial
            },
        ] {
            let capsule = if note.rule.is_empty() {
                Capsule::empty()
            } else {
                guard
            };
            let encrypted = encrypt_note(&key.note_key(), 9, &leaf, &note, &capsule, &mut rng);
            prepared.payload[50..430].copy_from_slice(&encrypted);
            assert_eq!(prepared.open_backup(digits).err(), Some(DataBackupError::Backup));
        }
        let longer = NoteContents {
            content_length: u64::MAX,
            ..initial
        };
        let encrypted = encrypt_note(&key.note_key(), 9, &leaf, &longer, &Capsule::empty(), &mut rng);
        prepared.payload[50..430].copy_from_slice(&encrypted);
        let terms = DataFundingTerms {
            chain_id: 9,
            genesis_hash: [11; 32],
            sender: [3; 20],
            scheme: crate::account::SCHEME_ML_DSA_44,
            nonce: 0,
            max_priority_fee_per_gas: 1,
            max_fee_per_gas: 2,
            debit_limit: u128::MAX,
        };
        assert_eq!(
            prepared.checked_funding(digits, &file, Some(&[]), terms).err(),
            Some(DataBackupError::Content)
        );
    }
}
