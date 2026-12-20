//! Data recovery from complete blocks of receipts (spec 05, section 8).

use core::fmt;

use super::{DataRestoreError, DataScan, FoundData};
use crate::receipts::{ReceiptError, read_data_block};
use crate::{PhantomKey, ProvenChain, TreeLeaf};

/// Why the receipt history could not establish a data recovery result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataHistoryError {
    /// A missing, extra, reordered or disconnected block, or another branch.
    Chain { height: u64 },
    /// An invalid header, receipt root, encoding, log or leaf sequence.
    Block { height: u64, source: ReceiptError },
    /// A membership, note or marker check failed, or there were no matches.
    Restore(DataRestoreError),
}

impl fmt::Display for DataHistoryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Chain { height } => write!(f, "receipt history disagrees with the chain at block {height}"),
            Self::Block { height, source } => write!(f, "invalid receipts at block {height} ({source})"),
            Self::Restore(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for DataHistoryError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Chain { .. } => None,
            Self::Block { source, .. } => Some(source),
            Self::Restore(error) => Some(error),
        }
    }
}

impl From<DataRestoreError> for DataHistoryError {
    fn from(error: DataRestoreError) -> Self {
        Self::Restore(error)
    }
}

// Positions start at zero at genesis. The block that fills the last
// position of a tree must publish its final root before rollover.
struct Sequence {
    next: Option<(u32, u32)>,
    last_height: u64,
}

impl Sequence {
    fn check(&mut self, height: u64, tree_index: u32, position: u32) -> Result<(), ReceiptError> {
        if self.next != Some((tree_index, position)) || (position == 0 && height == self.last_height) {
            return Err(ReceiptError::RecordSequence { tree_index, position });
        }
        self.next = match position.checked_add(1) {
            Some(next) => Some((tree_index, next)),
            None => tree_index.checked_add(1).map(|tree| (tree, 0)),
        };
        self.last_height = height;
        Ok(())
    }
}

impl ProvenChain {
    /// Recover the key's commitments in the data tree current at the
    /// settled `tree_height`. As for [`Self::restore_data`], choose a
    /// current chain and the intended chain identifier first.
    ///
    /// Supply every block after genesis through this tip, in order.
    /// Each item pairs a canonical header with all its raw consensus
    /// receipts in transaction order, including an empty list for blocks
    /// without transactions. Fetch whole ranges independently of the key.
    /// No separate leaf, note, marker or lookup request is necessary.
    ///
    /// Only settled commitments through the selected height are opened.
    /// Reveal and revocation receipts count all the way through the tip.
    /// A new tip requires a new check. No result, including a missing
    /// match, is returned from a partial history. This checks inclusion
    /// on the selected chain, without re-executing its transactions.
    ///
    /// Blocks can be dropped as they are read. Live storage grows with
    /// the number of spends and distinct matches, plus one block and a
    /// fixed-depth tree frontier. No file or account key is required.
    pub fn restore_data_from_receipts<H, B, R>(
        &self,
        key: &PhantomKey,
        chain_id: u64,
        tree_height: u64,
        blocks: impl IntoIterator<Item = (H, B)>,
    ) -> Result<Vec<FoundData>, DataHistoryError>
    where
        H: AsRef<[u8]>,
        B: AsRef<[R]>,
        R: AsRef<[u8]>,
    {
        let (root, _) = self
            .settled_data_roots(tree_height)
            .ok_or(DataRestoreError::NoSettledRoot)?;
        let mut scan = DataScan::new(key, chain_id);
        let mut note_error = None;
        let mut markers = Vec::new();
        let mut purposes = Vec::new();
        let mut sequence = Sequence {
            next: Some((0, 0)),
            last_height: 0,
        };
        let mut parent = self.expected_genesis_hash();
        let mut height = 0u64;
        for (header, receipts) in blocks {
            height = height.checked_add(1).ok_or(DataHistoryError::Chain { height })?;
            let bad = |source| DataHistoryError::Block { height, source };
            let (link, receipts_root) =
                crate::seal::receipt_header(header.as_ref()).map_err(|error| bad(ReceiptError::Header(error)))?;
            if height > self.tip_height()
                || height != link.number
                || link.parent_hash != parent
                || self.hash_at(height).is_some_and(|hash| hash != link.hash)
            {
                return Err(DataHistoryError::Chain { height });
            }
            parent = link.hash;
            read_data_block(
                receipts.as_ref(),
                &receipts_root,
                |record| {
                    sequence.check(height, record.tree_index, record.position)?;
                    if height <= tree_height {
                        if record.position == 0 && record.tree_index != 0 {
                            // The selected root belongs to the later tree.
                            scan = DataScan::new(key, chain_id);
                            note_error = None;
                        }
                        // Do not stop consuming a bulk stream because of
                        // anything learned from the private note key.
                        if note_error.is_none() {
                            note_error = scan
                                .push(&TreeLeaf {
                                    commitment: record.leaf,
                                    note: record.note,
                                    salt: record.salt,
                                })
                                .err();
                        }
                    }
                    Ok(())
                },
                |marker, purpose| {
                    markers.push(marker);
                    purposes.push(purpose);
                },
            )
            .map_err(bad)?;
        }
        if height != self.tip_height() || parent != self.tip_hash() {
            return Err(DataHistoryError::Chain {
                height: height.saturating_add(1),
            });
        }
        let checked = self.check_data_markers(&markers).map_err(DataRestoreError::Markers)?;
        if let Some(error) = note_error {
            return Err(error.into());
        }
        Ok(scan.finish(self, root, &checked, Some(&purposes))?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_final_position_requires_a_later_block_for_the_next_tree() {
        let mut sequence = Sequence {
            next: Some((2, u32::MAX)),
            last_height: 9,
        };
        sequence.check(10, 2, u32::MAX).unwrap();
        assert!(sequence.check(10, 3, 0).is_err());
        assert!(sequence.check(11, 3, 1).is_err());
        sequence.check(11, 3, 0).unwrap();
        sequence.check(11, 3, 1).unwrap();
    }
}
