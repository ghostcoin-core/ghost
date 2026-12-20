//! Reuse the checked part of a data receipt history.

use super::super::history::{Boundary, Sequence, visit_blocks};
use super::{DataHistoryError, DataRestoreError, DataScan, FoundData};
use crate::header_sample::Network;
use crate::lookup::DataSpends;
use crate::receipts::{AppendedLeaf, ReceiptError, read_data_block};
use crate::{DataMarkerError, NoteKey, PhantomKey, ProvenChain, TreeLeaf};

impl ProvenChain {
    /// Check a complete history as in [`Self::restore_data_from_receipts`]
    /// and retain a private in-memory prefix through `tree_height`. Each
    /// block must also carry the correct data and spent-marker roots.
    ///
    /// A successful empty list means no match in the selected settled
    /// tree. Unlike the one-shot call, this keeps the session available
    /// when a new commitment has yet to settle. A different key or chain
    /// identifier can also give an empty list. Choose the network, chain
    /// identifier and current chain independently.
    ///
    /// ```
    /// use ghost_client::{DataHistoryError, FoundData, PhantomKey, ProvenChain, SETTLE_DEPTH};
    ///
    /// type Block = (Vec<u8>, Vec<Vec<u8>>);
    /// fn refresh(
    ///     key: &PhantomKey, id: u64, first: &ProvenChain, later: &ProvenChain,
    ///     read: impl Fn(u64, u64) -> Vec<Block>,
    /// ) -> Result<Vec<FoundData>, DataHistoryError> {
    ///     let settled = first.tip_height().saturating_sub(SETTLE_DEPTH);
    ///     let (mut session, _) = first.begin_data_recovery(key, id, settled, read(1, first.tip_height()))?;
    ///     let blocks = read(session.first_height(), later.tip_height());
    ///     session.refresh(later, later.tip_height().saturating_sub(SETTLE_DEPTH), blocks)
    /// }
    /// ```
    pub fn begin_data_recovery<'k, H, B, R>(
        &self,
        key: &'k PhantomKey,
        chain_id: u64,
        tree_height: u64,
        blocks: impl IntoIterator<Item = (H, B)>,
    ) -> Result<(DataRecovery<'k>, Vec<FoundData>), DataHistoryError>
    where
        H: AsRef<[u8]>,
        B: AsRef<[R]>,
        R: AsRef<[u8]>,
    {
        let mut session = DataRecovery {
            network: self.network(),
            from: Boundary::genesis(self),
            sequence: Sequence::new(),
            prefix: DataScan::new(key, chain_id),
            spends: DataSpends::new(),
        };
        let found = session.refresh(self, tree_height, blocks)?;
        Ok((session, found))
    }
}

/// A checked prefix for a borrowed key and one chain identifier. Keep this
/// private. It retains the public spent set, the selected tree's frontier,
/// and local matches, without retaining past receipts or the file.
pub struct DataRecovery<'k> {
    network: Network,
    from: Boundary,
    sequence: Sequence,
    prefix: DataScan<'k>,
    spends: DataSpends,
}

impl DataRecovery<'_> {
    /// Fetch complete blocks from this height through the selected tip.
    /// Selecting the newest settled height each time means fetching the
    /// last [`crate::SETTLE_DEPTH`] blocks again, plus any new ones.
    pub fn first_height(&self) -> u64 {
        self.from.height + 1
    }

    /// Return the matches in the tree at `tree_height`, with spent status
    /// and purpose checked through the selected tip, including any recent
    /// replacement blocks. The chosen height must be settled in the checked
    /// tail and at or above the previous selection. Use the same public
    /// range for every key. A changed prefix requires replay from genesis.
    ///
    /// A failure leaves the last good prefix available for retry. It says
    /// nothing about present control. Only use a successful result with the
    /// exact tip at which it was checked.
    pub fn refresh<H, B, R>(
        &mut self,
        chain: &ProvenChain,
        tree_height: u64,
        blocks: impl IntoIterator<Item = (H, B)>,
    ) -> Result<Vec<FoundData>, DataHistoryError>
    where
        H: AsRef<[u8]>,
        B: AsRef<[R]>,
        R: AsRef<[u8]>,
    {
        if chain.network() != self.network || tree_height < self.from.height {
            return Err(DataHistoryError::Chain {
                height: self.from.height,
            });
        }
        let (root, marker_root) = chain
            .settled_data_roots(tree_height)
            .ok_or(DataRestoreError::NoSettledRoot)?;
        let mut trial = Trial {
            keep: self.spends.purposes().len(),
            spends: &mut self.spends,
        };
        let mut sequence = self.sequence.clone();
        let mut scan = self.prefix.clone();
        let note_key = scan.key.note_key();
        let mut note_error = None;
        let mut next = None;
        let mut frozen = (tree_height == self.from.height).then(|| scan.paths.take_paths());
        visit_blocks(
            chain,
            self.from,
            blocks,
            |height| DataHistoryError::Chain { height },
            |height, source| DataHistoryError::Block { height, source },
            |at, header, receipts_root, receipts| {
                let height = at.height;
                let mut spend_error = None;
                read_data_block(
                    receipts,
                    receipts_root,
                    |record| {
                        sequence.check(height, record.tree_index, record.position)?;
                        scan.append_checked(
                            record,
                            height <= tree_height,
                            &note_key,
                            &mut note_error,
                        )
                    },
                    |marker, purpose| {
                        if spend_error.is_none() {
                            spend_error = trial.spends.insert(marker, purpose).err();
                        }
                    },
                )
                .map_err(|source| DataHistoryError::Block { height, source })?;
                if let Some(e) = spend_error {
                    return Err(DataRestoreError::Markers(e).into());
                }
                let (expected, spent) = crate::seal::data_hold_roots(header, header)
                    .ok_or(DataHistoryError::Chain { height })?;
                if scan.paths.root() != expected {
                    return Err(DataRestoreError::InvalidTree.into());
                }
                if trial.spends.root() != spent {
                    return Err(DataRestoreError::Markers(DataMarkerError::Root).into());
                }
                if height == tree_height {
                    // Keep the unfinished paths for the next time. Freeze
                    // only this result at the selected tree, even if a new
                    // tree starts in the remaining blocks.
                    next = Some((
                        at,
                        sequence.clone(),
                        scan.clone(),
                        trial.spends.purposes().len(),
                    ));
                    frozen = Some(scan.paths.take_paths());
                }
                Ok(())
            },
        )?;
        let (computed, openings) = frozen.ok_or(DataRestoreError::NoSettledRoot)?;
        if computed != root {
            return Err(DataRestoreError::InvalidTree.into());
        }
        if trial.spends.root() != marker_root {
            return Err(DataRestoreError::Markers(DataMarkerError::Root).into());
        }
        if let Some(error) = note_error {
            return Err(error.into());
        }
        let found = scan.records(
            chain,
            root,
            openings,
            |marker| trial.spends.status(marker),
            Some(trial.spends.purposes()),
        )?;
        if let Some((at, sequence, prefix, count)) = next {
            self.from = at;
            self.sequence = sequence;
            self.prefix = prefix;
            trial.keep = count;
        }
        Ok(found)
    }
}

impl DataScan<'_> {
    // Always continue the public tree checks, even if a private note
    // fails or the selected tree is already frozen. Only the tree at the
    // selected height contributes matches and note errors to this result.
    fn append_checked(
        &mut self,
        record: AppendedLeaf,
        through_selection: bool,
        note_key: &NoteKey,
        note_error: &mut Option<DataRestoreError>,
    ) -> Result<(), ReceiptError> {
        if record.position == 0 && record.tree_index != 0 {
            *self = Self::new(self.key, self.chain_id);
            if through_selection {
                *note_error = None;
            }
        }
        let hash = *record.leaf.as_bytes();
        if self.paths.next_position(&hash) != Some(record.position) {
            return Err(ReceiptError::LeafMismatch {
                position: record.position,
            });
        }
        let mut opened = None;
        if through_selection && note_error.is_none() {
            let leaf = TreeLeaf {
                commitment: record.leaf,
                note: record.note,
                salt: record.salt,
            };
            match self.try_note(&leaf, record.position, note_key) {
                Ok(item) => opened = item,
                Err(e) => *note_error = Some(e),
            }
        }
        self.paths.push(hash, opened);
        Ok(())
    }
}

// Rewind the spent set to the old boundary on any error or interruption,
// or to the new boundary on success. Never copy it to check a later tip.
struct Trial<'a> {
    keep: usize,
    spends: &'a mut DataSpends,
}

impl Drop for Trial<'_> {
    fn drop(&mut self) {
        self.spends.rewind(self.keep);
    }
}
