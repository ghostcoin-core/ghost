//! Local recovery of data commitments (spec 04, section 8).

mod history;
pub use history::DataHistoryError;

use core::fmt;
use std::collections::BTreeMap;

use ghost_proofs::{DataPurpose, Tree, empty_leaf, tree_node};

use super::{MAX_TREE_LEAVES, TREE_DEPTH, TreeLeaf};
use crate::header_sample::CheckedTip;
use crate::{
    CheckedDataMarkers, Commitment, Content, DATA_V2, DataCommit, DataMarkerError, DataMarkerStatus, NoteError,
    NoteKey, PhantomKey, ProvenChain, decrypt_note,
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
    chain_id: u64,
    content_length: u64,
    position: u32,
    path: Box<[[u8; 32]; TREE_DEPTH]>,
    root: [u8; 32],
    tip: CheckedTip,
    status: DataMarkerStatus,
    purpose: Option<DataPurpose>,
}

impl FoundData {
    /// The original commitment, including its content fingerprint and salt.
    pub fn commit(&self) -> &DataCommit {
        &self.commit
    }

    /// The chain identifier used to authenticate the note.
    pub fn chain_id(&self) -> u64 {
        self.chain_id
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

    /// The purpose of the spend when recovered from checked receipts.
    /// A marker list alone cannot distinguish a reveal from a revocation.
    /// Use [`Self::status_at`] for spend status. `None` here can mean
    /// either an unspent commitment or a spent one without receipts.
    pub fn spent_purpose_at(&self, current: &ProvenChain) -> Result<Option<DataPurpose>, DataMarkerError> {
        self.status_at(current)?;
        Ok(self.purpose)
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
    /// with [`Self::restore_data_from_receipts`]. Unsettled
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
        let (root, _) = self
            .settled_data_roots(tree_height)
            .ok_or(DataRestoreError::NoSettledRoot)?;
        markers.ensure_tip(self).map_err(DataRestoreError::Markers)?;
        if leaves.len() as u64 > MAX_TREE_LEAVES {
            return Err(DataRestoreError::InvalidTree);
        }

        let mut scan = DataScan::new(key, chain_id);
        for leaf in leaves {
            scan.push(leaf)?;
        }
        scan.finish(self, root, markers, None)
    }
}

// A note opening is provisional until both membership and status are
// checked. Keep only the matches and the right edge of the current tree.
struct Opening {
    commit: DataCommit,
    content_length: u64,
    position: u32,
    path: Box<[[u8; 32]; TREE_DEPTH]>,
}

#[derive(Clone, Copy, Default)]
struct Subtree {
    hash: [u8; 32],
    // Index of the first opening in this subtree, or the end if empty.
    first: usize,
}

impl Subtree {
    // The two subtrees are adjacent and together end at the latest leaf.
    // At the level where they meet, each is the other's missing sibling.
    fn join(self, right: Self, level: usize, openings: &mut [Opening]) -> Self {
        for item in &mut openings[self.first..right.first] {
            item.path[level] = right.hash;
        }
        for item in &mut openings[right.first..] {
            item.path[level] = self.hash;
        }
        Self {
            hash: tree_node(Tree::Data, level as u8, &self.hash, &right.hash),
            first: self.first,
        }
    }
}

struct DataScan<'a> {
    key: &'a PhantomKey,
    chain_id: u64,
    note_key: NoteKey,
    empty: [u8; 32],
    count: u64,
    // One completed subtree for each set bit in count. The last slot
    // holds the full root when all 2^32 positions have been filled.
    left: [Subtree; TREE_DEPTH + 1],
    openings: Vec<Opening>,
    seen: BTreeMap<[u8; 32], (Commitment, u64)>,
}

impl<'a> DataScan<'a> {
    fn new(key: &'a PhantomKey, chain_id: u64) -> Self {
        Self {
            key,
            chain_id,
            note_key: key.note_key(),
            empty: empty_leaf(),
            count: 0,
            left: [Subtree::default(); TREE_DEPTH + 1],
            openings: Vec::new(),
            seen: BTreeMap::new(),
        }
    }

    fn push(&mut self, leaf: &TreeLeaf) -> Result<(), DataRestoreError> {
        let hash = *leaf.commitment.as_bytes();
        if self.count == MAX_TREE_LEAVES || hash == self.empty {
            return Err(DataRestoreError::InvalidTree);
        }
        let mut node = Subtree {
            hash,
            first: self.openings.len(),
        };
        self.try_note(leaf)?;
        let height = self.count.trailing_ones() as usize;
        for level in 0..height {
            node = self.left[level].join(node, level, &mut self.openings);
        }
        self.left[height] = node;
        self.count += 1;
        Ok(())
    }

    fn try_note(&mut self, leaf: &TreeLeaf) -> Result<(), DataRestoreError> {
        let salt = leaf.salt.ok_or(DataRestoreError::MissingSalt)?;
        let note = match decrypt_note(&self.note_key, self.chain_id, &leaf.commitment, &leaf.note) {
            Ok(note) => note,
            Err(NoteError::Unauthentic) => return Ok(()),
            Err(error) => return Err(DataRestoreError::Malformed(error)),
        };
        if note.type_tag != DATA_V2 || note.number != 0 || note.amount.wei() != 0 || !note.rule.is_empty() {
            return Err(DataRestoreError::InvalidData);
        }
        let commit = self.key.data_commit_from_fingerprint(note.content_fingerprint, salt);
        if salt != note.salt || commit.commitment != leaf.commitment {
            return Err(DataRestoreError::LeafMismatch);
        }
        let record = (commit.commitment, note.content_length);
        if let Some(prior) = self.seen.insert(*commit.marker.as_bytes(), record) {
            if prior != record {
                return Err(DataRestoreError::ConflictingMarker);
            }
            return Ok(());
        }
        self.openings.push(Opening {
            commit,
            content_length: note.content_length,
            position: self.count as u32,
            path: Box::new([[0; 32]; TREE_DEPTH]),
        });
        Ok(())
    }

    fn complete_paths(&mut self) -> [u8; 32] {
        if self.count == MAX_TREE_LEAVES {
            return self.left[TREE_DEPTH].hash;
        }
        let mut zero = Subtree {
            hash: self.empty,
            first: self.openings.len(),
        };
        let mut node = zero;
        for level in 0..TREE_DEPTH {
            node = if self.count >> level & 1 == 1 {
                self.left[level].join(node, level, &mut self.openings)
            } else {
                node.join(zero, level, &mut self.openings)
            };
            zero.hash = tree_node(Tree::Data, level as u8, &zero.hash, &zero.hash);
        }
        node.hash
    }

    fn finish(
        mut self,
        chain: &ProvenChain,
        root: [u8; 32],
        markers: &CheckedDataMarkers<'_>,
        purposes: Option<&[DataPurpose]>,
    ) -> Result<Vec<FoundData>, DataRestoreError> {
        if self.complete_paths() != root {
            return Err(DataRestoreError::InvalidTree);
        }
        if self.openings.is_empty() {
            return Err(DataRestoreError::NoMatch);
        }
        let mut found = Vec::with_capacity(self.openings.len());
        for item in self.openings {
            let status = markers
                .status_at(chain, &item.commit.marker)
                .map_err(DataRestoreError::Markers)?;
            let purpose = match (&status, purposes) {
                // Positions in the checked set start at one, after the sentinel.
                (DataMarkerStatus::Spent { position }, Some(list)) => Some(list[*position as usize - 1]),
                _ => None,
            };
            found.push(FoundData {
                commit: item.commit,
                chain_id: self.chain_id,
                content_length: item.content_length,
                position: item.position,
                path: item.path,
                root,
                tip: chain.checked_tip(),
                status,
                purpose,
            });
        }
        Ok(found)
    }
}
