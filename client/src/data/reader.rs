//! Spec 04 content fingerprints over a finite sequential input.

use std::io::{ErrorKind, Read};

use rand_core::CryptoRng;
use tiny_keccak::{Hasher, Keccak};

use super::{DataError, PreparedDataCommit, prepare_fingerprint};
use crate::hash::{TAG_CONTENT_FINGERPRINT, update_tagged};
use crate::wipe::wipe;
use crate::{ContentFingerprint, FoundData, PhantomKey};

const CHUNK: usize = 8192;

struct Scratch([u8; CHUNK]);

impl Drop for Scratch {
    fn drop(&mut self) {
        wipe(&mut self.0);
    }
}

// Feed exactly the tagged, length-prefixed bytes used by Content::fingerprint.
// After consuming the declared length, read one more byte to require EOF.
// Only a length mismatch returns false. Discard caller-provided error text.
fn read_content(
    length: u64,
    mut reader: impl Read,
    hasher: &mut impl Hasher,
) -> Result<bool, ErrorKind> {
    update_tagged(hasher, TAG_CONTENT_FINGERPRINT, &[&length.to_be_bytes()]);
    let mut scratch = Scratch([0; CHUNK]);
    let mut remaining = length;
    loop {
        let requested = remaining.clamp(1, CHUNK as u64) as usize;
        let n = match reader.read(&mut scratch.0[..requested]) {
            Ok(n) if n <= requested => n,
            Ok(_) => return Err(ErrorKind::InvalidData),
            Err(err) if err.kind() == ErrorKind::Interrupted => continue,
            Err(err) => return Err(err.kind()),
        };
        if n == 0 {
            return Ok(remaining == 0);
        }
        if remaining == 0 {
            return Ok(false);
        }
        hasher.update(&scratch.0[..n]);
        remaining -= n as u64;
    }
}

pub(super) fn fingerprint(
    length: u64,
    reader: impl Read,
) -> Result<Option<ContentFingerprint>, ErrorKind> {
    let mut hasher = Keccak::v256();
    if !read_content(length, reader, &mut hasher)? {
        return Ok(None);
    }
    let mut out = [0; 32];
    hasher.finalize(&mut out);
    Ok(Some(ContentFingerprint::from_bytes(out)))
}

/// Prepare the same commitment as [`super::prepare_data_commit`] from a
/// finite reader. Supply the exact length in bytes and a cryptographically
/// secure random source. Back up the new key privately. Reopen the file
/// for [`PreparedDataCommit::checked_funding_from_reader`] before payment.
///
/// The source must return EOF immediately after `length` bytes. A longer
/// source consumes one extra byte and is refused. Interrupted reads retry.
/// The client wipes its 8 KiB scratch buffer on drop. Caller buffers and
/// internal hash state remain outside this guarantee. No copy is kept.
pub fn prepare_data_commit_from_reader<R: CryptoRng + ?Sized>(
    chain_id: u64,
    length: u64,
    reader: impl Read,
    rng: &mut R,
) -> Result<(PhantomKey, PreparedDataCommit), DataError> {
    let content = fingerprint(length, reader)
        .map_err(|_| DataError::Read)?
        .ok_or(DataError::ContentLength)?;
    prepare_fingerprint(chain_id, length, content, rng)
}

impl FoundData {
    /// Compare a finite reader with the recovered note. A different
    /// length or fingerprint returns `Ok(false)`. A failed read, including
    /// the final EOF check, returns [`DataError::Read`].
    pub fn matches_reader(&self, reader: impl Read) -> Result<bool, DataError> {
        let content = fingerprint(self.content_length(), reader).map_err(|_| DataError::Read)?;
        Ok(content == Some(self.commit().content_fingerprint))
    }
}
