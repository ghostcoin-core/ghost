//! Local off-chain storage for spec 04, sections 4 and 8.

use core::fmt;

use chacha20poly1305::{AeadInOut, KeyInit, Tag, XChaCha20Poly1305, XNonce, aead::inout::InOutBuf};
use ghost_proofs::PROTOCOL_VERSION_1;
use rand_core::CryptoRng;

use super::{DataError, PreparedDataCommit, prepare_data_commit};
use crate::{Content, DATA_V2, FoundData, PhantomKey};

const NONCE: usize = 24;
const TAG: usize = 16;
const DOMAIN: &[u8] = b"ghost/data-copy/v1";

fn associated_data(chain_id: u64) -> [u8; DOMAIN.len() + 12] {
    let mut out = [0; DOMAIN.len() + 12];
    let (label, fields) = out.split_at_mut(DOMAIN.len());
    label.copy_from_slice(DOMAIN);
    fields[..8].copy_from_slice(&chain_id.to_be_bytes());
    fields[8..10].copy_from_slice(&PROTOCOL_VERSION_1);
    fields[10..].copy_from_slice(&DATA_V2);
    out
}

/// A failure preparing or opening an off-chain copy. No error includes
/// content, keys, fingerprints or ciphertext.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DataCopyError {
    /// Preparing the underlying commitment failed.
    Commit(DataError),
    /// The file cannot fit in a single message or in available memory.
    TooLarge,
    /// The key does not open the recovered commitment.
    WrongKey,
    /// The copy failed its length, authentication or content check.
    InvalidCopy,
}

impl fmt::Display for DataCopyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Commit(error) => error.fmt(f),
            Self::TooLarge => f.write_str("the data copy is too large to process"),
            Self::WrongKey => f.write_str("this key does not open the data commitment"),
            Self::InvalidCopy => f.write_str("the data copy does not match the commitment"),
        }
    }
}

impl std::error::Error for DataCopyError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Commit(error) => Some(error),
            _ => None,
        }
    }
}

/// A local XChaCha20-Poly1305 copy under the separate data key. The bytes
/// are a random 24-byte nonce, ciphertext and a 16-byte tag. Associated
/// data is the ASCII string `ghost/data-copy/v1` followed by the big-endian
/// 8-byte chain identifier, protocol version 1 and the data type (two bytes
/// each). This is a client file format, independent of the chain format.
///
/// A storage provider can see the exact length and recognize the same copy
/// again. Never send the provider the digits or the data key.
pub struct EncryptedDataCopy(Vec<u8>);

impl EncryptedDataCopy {
    /// The complete off-chain copy, including the nonce and tag.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// Take the off-chain bytes without allocating a second copy.
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}

// Match the library's single-message block limit before allocating.
fn copy_size(len: usize) -> Result<usize, DataCopyError> {
    if len / 64 >= u32::MAX as usize {
        return Err(DataCopyError::TooLarge);
    }
    len.checked_add(NONCE + TAG).ok_or(DataCopyError::TooLarge)
}

fn buffer(len: usize) -> Result<Vec<u8>, DataCopyError> {
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(len).map_err(|_| DataCopyError::TooLarge)?;
    bytes.resize(len, 0);
    Ok(bytes)
}

#[cfg(test)]
#[test]
fn sizes_are_checked_before_allocation() {
    assert_eq!(copy_size(0), Ok(40));
    assert_eq!(copy_size(usize::MAX), Err(DataCopyError::TooLarge));
    assert_eq!(buffer(usize::MAX), Err(DataCopyError::TooLarge));
    if let Some(limit) = (u32::MAX as usize).checked_mul(64) {
        assert_eq!(copy_size(limit - 1), Ok(limit + 39));
        assert_eq!(copy_size(limit), Err(DataCopyError::TooLarge));
    }
}

/// Prepare one commitment and one encrypted copy together. Each call
/// generates a fresh bearer key and nonce from the caller's secure random
/// source. Keep the digits private and back them up separately from the
/// encrypted copy. Send only the public commit payload and reserve on chain.
///
/// With the digits and checked receipts the holder can still exercise the
/// commitment if the file disappears. Recovering the bytes themselves
/// requires a surviving copy.
pub fn prepare_data_with_copy<R: CryptoRng + ?Sized>(
    chain_id: u64,
    content: &Content,
    rng: &mut R,
) -> Result<(PhantomKey, PreparedDataCommit, EncryptedDataCopy), DataCopyError> {
    let mut out = buffer(copy_size(content.len())?)?;
    let (key, prepared) = prepare_data_commit(chain_id, content, rng).map_err(DataCopyError::Commit)?;
    let (nonce, tail) = out.split_at_mut(NONCE);
    let (body, tag) = tail.split_at_mut(content.len());
    rng.fill_bytes(nonce);
    let cipher = XChaCha20Poly1305::new(key.data_key().as_bytes().into());
    let nonce = XNonce::try_from(&*nonce).expect("fixed nonce size");
    let io = InOutBuf::new(content.as_bytes(), body).expect("equal lengths");
    let mac = cipher
        .encrypt_inout_detached(&nonce, &associated_data(chain_id), io)
        .map_err(|_| DataCopyError::TooLarge)?;
    tag.copy_from_slice(&mac);
    Ok((key, prepared, EncryptedDataCopy(out)))
}

// Both the prepayment check and later recovery must authenticate the
// actual saved bytes. Validate the length before allocating plaintext.
pub(super) struct SavedCopy<'a> {
    nonce: &'a [u8],
    body: &'a [u8],
    tag: &'a [u8],
}

impl<'a> SavedCopy<'a> {
    pub(super) fn read(copy: &'a [u8], length: u64) -> Result<Self, DataCopyError> {
        let len = usize::try_from(length).map_err(|_| DataCopyError::TooLarge)?;
        if copy.len() != copy_size(len)? {
            return Err(DataCopyError::InvalidCopy);
        }
        let (nonce, tail) = copy.split_at(NONCE);
        let (body, tag) = tail.split_at(len);
        Ok(Self { nonce, body, tag })
    }

    // Authentication alone does not tie a file to a commitment. Check
    // the caller's expected bytes or committed fingerprint as well.
    pub(super) fn open(
        self,
        key: &PhantomKey,
        chain_id: u64,
        matches: impl FnOnce(&Content) -> bool,
    ) -> Result<Content, DataCopyError> {
        let cipher = XChaCha20Poly1305::new(key.data_key().as_bytes().into());
        let nonce = XNonce::try_from(self.nonce).expect("checked nonce size");
        let tag = Tag::try_from(self.tag).expect("checked tag size");
        let mut bytes = buffer(self.body.len())?;
        let io = InOutBuf::new(self.body, &mut bytes).expect("equal lengths");
        let result = cipher.decrypt_inout_detached(&nonce, &associated_data(chain_id), io, &tag);
        // Content wipes the allocation on drop, including both error paths.
        let content = Content::new(bytes);
        if result.is_err() || !matches(&content) {
            return Err(DataCopyError::InvalidCopy);
        }
        Ok(content)
    }
}

impl FoundData {
    /// Open a surviving copy locally. Only return content that authenticates
    /// for this key and chain and matches the committed fingerprint and
    /// length. Even a valid encryption of a different file is refused.
    ///
    /// This checks file identity only. A reveal or revocation cannot erase
    /// a copy. For current spend status use [`Self::status_at`] separately.
    pub fn open_data_copy(&self, key: &PhantomKey, copy: &[u8]) -> Result<Content, DataCopyError> {
        let saved = SavedCopy::read(copy, self.content_length())?;
        if !self.matches_key(key) {
            return Err(DataCopyError::WrongKey);
        }
        saved.open(key, self.chain_id(), |file| self.matches_content(file))
    }
}

#[cfg(test)]
#[test]
fn an_authentic_copy_of_a_different_file_cannot_release_payment() {
    use super::{DataBackupError, DataFundingTerms};
    use rand::{SeedableRng, rngs::StdRng};

    let mut rng = StdRng::seed_from_u64(621);
    let file = Content::new(vec![1, 2, 3]);
    let (key, prepared) = prepare_data_commit(9, &file, &mut rng).unwrap();
    let cipher = XChaCha20Poly1305::new(key.data_key().as_bytes().into());
    let mut bad = [0u8; NONCE + 3 + TAG];
    let (nonce, tail) = bad.split_at_mut(NONCE);
    rand_core::Rng::fill_bytes(&mut rng, nonce);
    let (body, tag) = tail.split_at_mut(3);
    let io = InOutBuf::new(&[1, 2, 4], body).unwrap();
    let sealed = cipher
        .encrypt_inout_detached(&XNonce::try_from(&*nonce).unwrap(), &associated_data(9), io)
        .unwrap();
    tag.copy_from_slice(&sealed);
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
    let digits = key.format_groups();
    let check = prepared.checked_funding(digits.as_str(), &file, Some(&bad), terms);
    assert_eq!(check.err(), Some(DataBackupError::Copy(DataCopyError::InvalidCopy)));
}
