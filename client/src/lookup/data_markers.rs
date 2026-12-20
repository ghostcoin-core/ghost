//! Local data marker lookup (spec 05, section 6). The leaves are in spend
//! order. Their links are in value order. Data leaves have no appended coin
//! position and use their own leaf and node tags.

use std::{collections::BTreeMap, fmt};

use ghost_proofs::{AbsenceWitness, DataPurpose, marker_set_leaf};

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
        if set.links().root() != root {
            return Err(DataMarkerError::Root);
        }
        Ok(set)
    }

    fn links(&self) -> Links<'_> {
        Links { markers: self.markers, next: &self.next, cache: &self.cache }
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
        let links = self.links();
        match self.order.binary_search_by(|&i| links.value(i).cmp(value)) {
            Ok(at) => Ok(DataMarkerStatus::Spent { position: self.order[at] as u64 }),
            // The zero sentinel sorts before every valid marker.
            Err(at) => Ok(links.absent(self.order[at - 1])),
        }
    }
}

// Both the borrowed list and the incremental index have the same leaf
// positions and successor links. Only the search for the low leaf differs.
struct Links<'a> {
    markers: &'a [[u8; 32]],
    next: &'a [usize],
    cache: &'a MerkleCache,
}

impl Links<'_> {
    fn value(&self, i: usize) -> &[u8; 32] {
        if i == 0 { &[0; 32] } else { &self.markers[i - 1] }
    }

    fn leaf(&self, i: usize) -> Option<[u8; 32]> {
        let next = *self.next.get(i)?;
        Some(marker_set_leaf(self.value(i), self.value(next), &be5(next as u64)))
    }

    fn root(&self) -> [u8; 32] {
        self.cache.subtree(TREE_DEPTH, 0, &|i| self.leaf(i))
    }

    fn absent(&self, low: usize) -> DataMarkerStatus {
        let next = self.next[low];
        DataMarkerStatus::Unspent {
            witness: Box::new(AbsenceWitness {
                low_value: *self.value(low),
                low_next_value: *self.value(next),
                low_next_index: be5(next as u64),
                position: low as u64,
                siblings: self.cache.siblings(low, |i| self.leaf(i)),
            }),
        }
    }
}

// Mutable only inside a receipt replay. This set has no checked tip of
// its own. The caller must finish verifying the suffix before returning
// any result. Positions and links start at one, with zero for the sentinel.
pub(crate) struct DataSpends {
    markers: Vec<[u8; 32]>,
    purposes: Vec<DataPurpose>,
    positions: BTreeMap<[u8; 32], usize>,
    next: Vec<usize>,
    cache: MerkleCache,
}

impl DataSpends {
    pub(crate) fn new() -> Self {
        Self {
            markers: Vec::new(),
            purposes: Vec::new(),
            positions: BTreeMap::from([([0; 32], 0)]),
            next: vec![0],
            cache: MerkleCache::new(TAG_DATA_MARKER_SET_NODE),
        }
    }

    fn links(&self) -> Links<'_> {
        Links { markers: &self.markers, next: &self.next, cache: &self.cache }
    }

    pub(crate) fn purposes(&self) -> &[DataPurpose] {
        &self.purposes
    }

    pub(crate) fn root(&self) -> [u8; 32] {
        self.links().root()
    }

    fn low(&self, marker: &[u8; 32]) -> usize {
        *self.positions.range(..*marker).next_back().expect("the sentinel sorts first").1
    }

    pub(crate) fn insert(&mut self, marker: [u8; 32], purpose: DataPurpose) -> Result<(), DataMarkerError> {
        if marker == [0; 32] {
            return Err(DataMarkerError::Invalid(InsertError::ZeroKey));
        }
        if self.positions.contains_key(&marker) {
            return Err(DataMarkerError::Invalid(InsertError::Duplicate));
        }
        let last = self.next.len();
        if last as u64 > NO_POSITION {
            return Err(DataMarkerError::Invalid(InsertError::Full));
        }
        let low = self.low(&marker);
        self.markers.push(marker);
        self.purposes.push(purpose);
        self.positions.insert(marker, last);
        self.next.push(self.next[low]);
        self.next[low] = last;
        self.cache.changed(low, last);
        Ok(())
    }

    pub(crate) fn rewind(&mut self, keep: usize) {
        while self.markers.len() > keep {
            let marker = self.markers.pop().unwrap();
            self.purposes.pop();
            self.positions.remove(&marker);
            let low = self.low(&marker);
            self.next[low] = self.next.pop().unwrap();
            self.cache.changed(low, self.markers.len());
        }
    }

    pub(crate) fn status(&self, marker: &Marker) -> Result<DataMarkerStatus, DataMarkerError> {
        let value = marker.as_bytes();
        if value == &[0; 32] {
            return Err(DataMarkerError::Invalid(InsertError::ZeroKey));
        }
        Ok(match self.positions.get(value) {
            Some(&at) => DataMarkerStatus::Spent { position: at as u64 },
            None => self.links().absent(self.low(value)),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::root_and_path;
    use super::*;

    fn check(set: &DataSpends, entries: &[([u8; 32], DataPurpose)]) {
        assert_eq!(set.purposes(), entries.iter().map(|pair| pair.1).collect::<Vec<_>>());
        let mut sorted = vec![([0; 32], 0usize)];
        for (i, &(m, _)) in entries.iter().enumerate() {
            sorted.push((m, i + 1));
            assert!(matches!(
                set.status(&Marker::from_bytes(m)),
                Ok(DataMarkerStatus::Spent { position }) if position == i as u64 + 1
            ));
        }
        sorted.sort_unstable();
        let mut leaves = vec![[0; 32]; sorted.len()];
        for (i, &(value, position)) in sorted.iter().enumerate() {
            let (next, index) = sorted[(i + 1) % sorted.len()];
            leaves[position] = marker_set_leaf(&value, &next, &be5(index as u64));
        }
        for query in [[1; 32], [127; 32], [255; 32]] {
            let i = sorted.partition_point(|&(value, _)| value < query) - 1;
            let (value, low) = sorted[i];
            let (next, index) = sorted[(i + 1) % sorted.len()];
            let (root, path) = root_and_path(TAG_DATA_MARKER_SET_NODE, leaves.clone(), Some(low));
            assert_eq!(set.root(), root);
            let DataMarkerStatus::Unspent { witness } = set.status(&Marker::from_bytes(query)).unwrap() else {
                panic!("query was not inserted")
            };
            assert_eq!(witness.position, low as u64);
            assert_eq!(witness.low_value, value);
            assert_eq!(witness.low_next_value, next);
            assert_eq!(witness.low_next_index, be5(index as u64));
            assert_eq!(witness.siblings, path);
        }
    }

    #[test]
    fn insertion_and_rewind_keep_positions_links_paths_and_purposes_together() {
        let mut set = DataSpends::new();
        let mut entries = Vec::new();
        assert_eq!(set.insert([0; 32], DataPurpose::Revoke), Err(DataMarkerError::Invalid(InsertError::ZeroKey)));
        check(&set, &entries);
        for branch in [1, 2] {
            for i in entries.len()..257 {
                let mut value = [branch; 32];
                value[0] = (i * 113) as u8;
                value[1..3].copy_from_slice(&(i as u16).to_be_bytes());
                let purpose = if i % 3 == 0 { DataPurpose::Reveal } else { DataPurpose::Revoke };
                set.insert(value, purpose).unwrap();
                entries.push((value, purpose));
                if i.is_power_of_two() || (i + 1).is_power_of_two() {
                    check(&set, &entries);
                }
            }
            assert_eq!(
                set.insert(entries[4].0, DataPurpose::Reveal),
                Err(DataMarkerError::Invalid(InsertError::Duplicate))
            );
            for keep in [256, 255, 129, 64, 7] {
                set.rewind(keep);
                entries.truncate(keep);
                check(&set, &entries);
            }
        }
        set.rewind(0);
        check(&set, &[]);
    }
}
