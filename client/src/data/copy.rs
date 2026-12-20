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

impl FoundData {
    /// Open a surviving copy locally. Only return content that authenticates
    /// for this key and chain and matches the committed fingerprint and
    /// length. Even a valid encryption of a different file is refused.
    ///
    /// This checks file identity only. A reveal or revocation cannot erase
    /// a copy. For current spend status use [`Self::status_at`] separately.
    pub fn open_data_copy(&self, key: &PhantomKey, copy: &[u8]) -> Result<Content, DataCopyError> {
        let len = usize::try_from(self.content_length()).map_err(|_| DataCopyError::TooLarge)?;
        if copy.len() != copy_size(len)? {
            return Err(DataCopyError::InvalidCopy);
        }
        if !self.matches_key(key) {
            return Err(DataCopyError::WrongKey);
        }
        let (nonce, tail) = copy.split_at(NONCE);
        let (body, tag) = tail.split_at(len);
        let cipher = XChaCha20Poly1305::new(key.data_key().as_bytes().into());
        let nonce = XNonce::try_from(nonce).expect("checked nonce size");
        let tag = Tag::try_from(tag).expect("checked tag size");
        let mut bytes = buffer(len)?;
        let io = InOutBuf::new(body, &mut bytes).expect("equal lengths");
        let result = cipher.decrypt_inout_detached(&nonce, &associated_data(self.chain_id()), io, &tag);
        // Content wipes the allocation on drop, including both error paths.
        let content = Content::new(bytes);
        if result.is_err() || !self.matches_content(&content) {
            return Err(DataCopyError::InvalidCopy);
        }
        Ok(content)
    }
}
