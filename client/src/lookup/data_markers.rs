//! Local data marker lookup (spec 05, section 6). The leaves are in spend
//! order. Their links are in value order. Data leaves have no appended coin
//! position and use their own leaf and node tags.

use std::fmt;

use ghost_proofs::{AbsenceWitness, marker_set_leaf};

use super::{InsertError, MerkleCache, NO_POSITION, TREE_DEPTH, be5};
use crate::hash::TAG_DATA_MARKER_SET_NODE;
use crate::header_sample::CheckedTip;
use crate::{Marker, ProvenChain};

/// Why the client could not establish data marker status.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataMarkerError {
    /// Missing or malformed tip header.
    Header,
    /// An invalid marker or too many spends.
    Invalid(InsertError),
    /// The supplied history does not give the tip's data marker root.
    Root,
    /// The history was checked for another tip.
    WrongTip,
}

impl fmt::Display for DataMarkerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Header => f.write_str("missing data marker root in the checked tip"),
            Self::Invalid(error) => error.fmt(f),
            Self::Root => f.write_str("data marker history does not match the checked tip"),
            Self::WrongTip => f.write_str("data marker history belongs to another tip"),
        }
    }
}

impl std::error::Error for DataMarkerError {}

/// The status of one locally derived data marker at the checked tip.
/// The absence path is a private input to the proof of holding.
pub enum DataMarkerStatus {
    /// Used by a reveal or revocation. A marker alone does not say which.
    Spent {
        /// Position in the data marker set, with the sentinel at zero.
        position: u64,
    },
    /// Absent at this tip. This alone says nothing about data membership.
    Unspent {
        /// Keep this witness local to the holder.
        witness: Box<AbsenceWitness>,
    },
}

/// An immutable, borrowed history verified by [`ProvenChain::check_data_markers`].
/// A holder can check many commitments against it without revealing a marker
/// or a position to a node. Recheck the history when the selected tip changes.
pub struct CheckedDataMarkers<'a> {
    tip: CheckedTip,
    markers: &'a [[u8; 32]],
    // Both use one-based spend positions. Zero is the sentinel.
    order: Vec<usize>,
    next: Vec<usize>,
    cache: MerkleCache,
}

impl ProvenChain {
    /// Check all data spends through this tip in block and transaction order.
    /// Fetch the list in bulk. No holder secret is required to check it.
    /// The caller selects the current chain, as for [`Self::data_hold_context`].
    pub fn check_data_markers<'a>(
        &self,
        markers: &'a [[u8; 32]],
    ) -> Result<CheckedDataMarkers<'a>, DataMarkerError> {
        let root = self
            .header_at(self.tip_height())
            .and_then(crate::seal::data_marker_root)
            .ok_or(DataMarkerError::Header)?;
        CheckedDataMarkers::check(self.checked_tip(), markers, root)
    }
}

impl<'a> CheckedDataMarkers<'a> {
    fn check(tip: CheckedTip, markers: &'a [[u8; 32]], root: [u8; 32]) -> Result<Self, DataMarkerError> {
        if markers.len() as u64 > NO_POSITION {
            return Err(DataMarkerError::Invalid(InsertError::Full));
        }
        if markers.contains(&[0; 32]) {
            return Err(DataMarkerError::Invalid(InsertError::ZeroKey));
        }

        // Sorting just the positions gives the same final links as inserting
        // each spend after its predecessor. Leaf hashes still use spend order.
        let mut order: Vec<_> = (0..=markers.len()).collect();
        order[1..].sort_unstable_by_key(|&i| &markers[i - 1]);
        let mut next = vec![0; order.len()];
        for pair in order.windows(2) {
            let (low, high) = (pair[0], pair[1]);
            if low != 0 && markers[low - 1] == markers[high - 1] {
                return Err(DataMarkerError::Invalid(InsertError::Duplicate));
            }
            next[low] = high;
        }

        let mut cache = MerkleCache::new(TAG_DATA_MARKER_SET_NODE);
        cache.changed(0, markers.len());
        let set = Self {
            tip,
            markers,
            order,
            next,
            cache,
        };
        if set.cache.subtree(TREE_DEPTH, 0, &|i| set.leaf(i)) != root {
            return Err(DataMarkerError::Root);
        }
        Ok(set)
    }

    fn value(&self, i: usize) -> &[u8; 32] {
        if i == 0 { &[0; 32] } else { &self.markers[i - 1] }
    }

    fn leaf(&self, i: usize) -> Option<[u8; 32]> {
        let next = *self.next.get(i)?;
        Some(marker_set_leaf(self.value(i), self.value(next), &be5(next as u64)))
    }

    pub(crate) fn ensure_tip(&self, current: &ProvenChain) -> Result<(), DataMarkerError> {
        if self.tip != current.checked_tip() {
            return Err(DataMarkerError::WrongTip);
        }
        Ok(())
    }

    /// Check a marker at `current`. Even a branch at the same height or a
    /// new tip with the same marker root requires a fresh check.
    pub fn status_at(&self, current: &ProvenChain, marker: &Marker) -> Result<DataMarkerStatus, DataMarkerError> {
        self.ensure_tip(current)?;
        let value = marker.as_bytes();
        if value == &[0; 32] {
            return Err(DataMarkerError::Invalid(InsertError::ZeroKey));
        }
        match self.order.binary_search_by(|&i| self.value(i).cmp(value)) {
            Ok(at) => Ok(DataMarkerStatus::Spent {
                position: self.order[at] as u64,
            }),
            Err(at) => {
                // The zero sentinel sorts before every valid marker.
                let low = self.order[at - 1];
                let next = self.next[low];
                Ok(DataMarkerStatus::Unspent {
                    witness: Box::new(AbsenceWitness {
                        low_value: *self.value(low),
                        low_next_value: *self.value(next),
                        low_next_index: be5(next as u64),
                        position: low as u64,
                        siblings: self.cache.siblings(low, |i| self.leaf(i)),
                    }),
                })
            }
        }
    }
}
