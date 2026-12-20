//! Local recovery of data commitments (spec 04, section 8).

use core::fmt;
use std::collections::BTreeMap;

use ghost_proofs::{Tree, empty_leaf, tree_node};

use super::{MAX_TREE_LEAVES, TREE_DEPTH, TreeLeaf};
use crate::header_sample::CheckedTip;
use crate::{
    CheckedDataMarkers, Content, DATA_V2, DataCommit, DataMarkerError, DataMarkerStatus, NoteError, PhantomKey,
    ProvenChain, decrypt_note,
};

/// Why the data tree or a note belonging to the key could not be checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataRestoreError {
    /// The checked tail lacks a settled data root at the requested height.
    NoSettledRoot,
    /// The supplied leaves cannot be the filled positions of this tree.
    InvalidTree,
    /// No supplied note authenticated for this key and chain. Inconclusive
    /// if the original notes have not been independently checked.
    NoMatch,
    /// A data commit must publish its salt beside its note.
    MissingSalt,
    /// A note authenticated but could not be decoded.
    Malformed(NoteError),
    /// An authenticated note did not describe a data commitment.
    InvalidData,
    /// The recovered commitment or salt did not agree with the record.
    LeafMismatch,
    /// Different records of this key would use the same marker.
    ConflictingMarker,
    /// The local status could not be established for the selected tip.
    Markers(DataMarkerError),
}

impl fmt::Display for DataRestoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoSettledRoot => f.write_str("missing settled data root in the checked chain"),
            Self::InvalidTree => f.write_str("data leaves do not match the settled tree"),
            Self::NoMatch => f.write_str("no data note authenticated for this key and chain"),
            Self::MissingSalt => f.write_str("missing data commit salt"),
            Self::Malformed(error) => error.fmt(f),
            Self::InvalidData => f.write_str("invalid data note fields"),
            Self::LeafMismatch => f.write_str("data note does not open its record"),
            Self::ConflictingMarker => f.write_str("different data records share a marker"),
            Self::Markers(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for DataRestoreError {}

/// A recovered commitment and its private membership and spend evidence.
/// Keep this with the holder. It contains neither the file nor the key.
pub struct FoundData {
    commit: DataCommit,
    content_length: u64,
    position: u32,
    path: [[u8; 32]; TREE_DEPTH],
    root: [u8; 32],
    tip: CheckedTip,
    status: DataMarkerStatus,
}

impl FoundData {
    /// The original commitment, including its content fingerprint and salt.
    pub fn commit(&self) -> &DataCommit {
        &self.commit
    }

    /// The length reported by the authenticated note. Check any actual
    /// plaintext with [`Self::matches_content`] before using it.
    pub fn content_length(&self) -> u64 {
        self.content_length
    }

    /// Whether these exact bytes match both the length and the fingerprint.
    pub fn matches_content(&self, content: &Content) -> bool {
        self.content_length == content.len() as u64 && self.commit.content_fingerprint == content.fingerprint()
    }

    /// The position of the recovered leaf in the settled data tree.
    pub fn position(&self) -> u32 {
        self.position
    }

    /// The private path from this position to [`Self::root`], leaf first.
    pub fn path(&self) -> &[[u8; 32]; TREE_DEPTH] {
        &self.path
    }

    /// The settled data root against which membership was checked.
    pub fn root(&self) -> [u8; 32] {
        self.root
    }

    /// Whether the commitment had been revealed or revoked by this tip.
    /// A different tip requires a fresh marker check.
    pub fn status_at(&self, current: &ProvenChain) -> Result<&DataMarkerStatus, DataMarkerError> {
        if current.checked_tip() != self.tip {
            return Err(DataMarkerError::WrongTip);
        }
        Ok(&self.status)
    }
}

impl ProvenChain {
    /// Recover data commitments locally from the digits, even if the file
    /// has been lost. Supply all filled positions of the selected tree in
    /// order at `tree_height` and all data spends through the tip, checked
    /// by [`Self::check_data_markers`]. Fetch both in bulk for every key.
    /// As for [`Self::data_hold_context`], select a current chain first.
    ///
    /// The settled root binds the commitments. It does not authenticate the
    /// availability of their notes. A missing match can also mean the wrong
    /// key or chain identifier, or an altered note. Establish completeness
    /// separately from checked records of the original commits. Unsettled
    /// commitments and other trees are outside this result.
    ///
    /// Each match opens its leaf under this key. An identical copy gives
    /// the same authority and is reported once, at the first match. A
    /// conflicting authenticated record fails the whole restore.
    pub fn restore_data(
        &self,
        key: &PhantomKey,
        chain_id: u64,
        tree_height: u64,
        leaves: &[TreeLeaf],
        markers: &CheckedDataMarkers<'_>,
    ) -> Result<Vec<FoundData>, DataRestoreError> {
        let (root, _) = self.settled_data_roots(tree_height).ok_or(DataRestoreError::NoSettledRoot)?;
        markers.ensure_tip(self).map_err(DataRestoreError::Markers)?;
        if leaves.len() as u64 > MAX_TREE_LEAVES {
            return Err(DataRestoreError::InvalidTree);
        }

        let mut found: Vec<FoundData> = Vec::new();
        let mut seen = BTreeMap::new();
        let note_key = key.note_key();
        let empty = empty_leaf();
        for (i, leaf) in leaves.iter().enumerate() {
            if leaf.commitment.as_bytes() == &empty {
                return Err(DataRestoreError::InvalidTree);
            }
            let salt = leaf.salt.ok_or(DataRestoreError::MissingSalt)?;
            let note = match decrypt_note(&note_key, chain_id, &leaf.commitment, &leaf.note) {
                Ok(note) => note,
                Err(NoteError::Unauthentic) => continue,
                Err(error) => return Err(DataRestoreError::Malformed(error)),
            };
            if note.type_tag != DATA_V2 || note.number != 0 || note.amount.wei() != 0 || !note.rule.is_empty() {
                return Err(DataRestoreError::InvalidData);
            }
            let commit = key.data_commit_from_fingerprint(note.content_fingerprint, salt);
            if salt != note.salt || commit.commitment != leaf.commitment {
                return Err(DataRestoreError::LeafMismatch);
            }
            let record = (commit.commitment, note.content_length);
            if let Some(prior) = seen.insert(*commit.marker.as_bytes(), record) {
                if prior != record {
                    return Err(DataRestoreError::ConflictingMarker);
                }
                continue;
            }
            found.push(FoundData {
                status: markers.status_at(self, &commit.marker).map_err(DataRestoreError::Markers)?,
                commit,
                content_length: note.content_length,
                position: i as u32,
                path: [[0; 32]; TREE_DEPTH],
                root,
                tip: self.checked_tip(),
            });
        }

        let mut zeros = [empty; TREE_DEPTH + 1];
        for level in 0..TREE_DEPTH {
            zeros[level + 1] = tree_node(Tree::Data, level as u8, &zeros[level], &zeros[level]);
        }
        if subtree(TREE_DEPTH, leaves, &mut found, &zeros) != root {
            return Err(DataRestoreError::InvalidTree);
        }
        if found.is_empty() {
            return Err(DataRestoreError::NoMatch);
        }
        Ok(found)
    }
}

// Visit each populated subtree once. Keep one sibling per level per match
// and a stack of depth 32, without copying the whole list of leaf hashes.
fn subtree(
    height: usize,
    leaves: &[TreeLeaf],
    matches: &mut [FoundData],
    zeros: &[[u8; 32]; TREE_DEPTH + 1],
) -> [u8; 32] {
    if leaves.is_empty() {
        return zeros[height];
    }
    if height == 0 {
        return *leaves[0].commitment.as_bytes();
    }
    let level = height - 1;
    let (left, right) = leaves.split_at(leaves.len().min(1 << level));
    // Within a subtree, all lower positions precede all upper positions.
    let split = matches.partition_point(|item| item.position & (1 << level) == 0);
    let (low, high) = matches.split_at_mut(split);
    let a = subtree(level, left, low, zeros);
    let b = subtree(level, right, high, zeros);
    for item in low {
        item.path[level] = b;
    }
    for item in high {
        item.path[level] = a;
    }
    tree_node(Tree::Data, level as u8, &a, &b)
}
