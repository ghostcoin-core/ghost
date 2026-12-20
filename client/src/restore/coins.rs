//! Coin recovery against the receipt, coin and spent-marker roots of a
//! complete linked history. A newer spend takes precedence over settlement.

use core::fmt;
use std::collections::BTreeMap;

use ghost_proofs::Tree;

use super::history::{Sequence, visit_blocks};
use super::paths::{Opening, Paths};
use super::{
    DiscardReason, DiscardedNote, FoundCoin, MAX_TREE_LEAVES, TREE_DEPTH, TreeLeaf, TreeRoot,
    open_coin_note,
};
use crate::header_sample::CheckedTip;
use crate::lookup::{CoinMarkerSet, InsertError, global_position};
use crate::receipts::{CoinRecord, ReceiptError, check_block_receipts};
use crate::{
    HeaderRoot, NoteKey, OwnedCoin, PhantomKey, ProvenChain, SETTLE_DEPTH, TreeStateChoice,
    choose_tree_state,
};

/// Why the supplied history could not establish the key's coins.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoinHistoryError {
    /// Missing, extra, out of order or on a different branch.
    Chain { height: u64 },
    /// Invalid header, receipt root, encoding, log or sequence.
    Block { height: u64, source: ReceiptError },
    /// An empty leaf or a position outside the coin tree's address space.
    Leaf { height: u64 },
    /// An invalid or repeated spend.
    Marker { height: u64, source: InsertError },
    /// The leaves or spends do not give this header's root.
    Root { height: u64, tree: TreeRoot },
    /// Two authenticated commitments would use the same marker.
    ConflictingMarker,
    /// The caller selected a different chain identifier, network or tip.
    WrongContext,
}

impl fmt::Display for CoinHistoryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Chain { height } => write!(
                f,
                "receipt history disagrees with the chain at block {height}"
            ),
            Self::Block { height, source } => {
                write!(f, "invalid receipts at block {height} ({source})")
            }
            Self::Leaf { height } => write!(f, "invalid coin leaf at block {height}"),
            Self::Marker { height, source } => {
                write!(f, "invalid coin spend at block {height} ({source})")
            }
            Self::Root { height, tree } => write!(f, "wrong {tree:?} root at block {height}"),
            Self::ConflictingMarker => {
                f.write_str("different coins of the key have the same marker")
            }
            Self::WrongContext => f.write_str("check the coin again on the current chain"),
        }
    }
}

impl std::error::Error for CoinHistoryError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Block { source, .. } => Some(source),
            Self::Marker { source, .. } => Some(source),
            _ => None,
        }
    }
}

/// State of an authenticated coin on the selected chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoinStatus {
    /// Its marker was spent by the tip, even if the spend is recent.
    Spent,
    /// An unspent remainder with no value left.
    Empty,
    /// No settled tree state yet.
    Waiting,
    /// Included in this settled root and unspent at the tip. The fee,
    /// rule and other transaction conditions must still be satisfied.
    Settled(HeaderRoot),
}

/// A coin the key opened in a checked history. The note, position and
/// private siblings are sensitive, so this type has no debug output.
pub struct RecoveredCoin {
    coin: FoundCoin,
    block: HeaderRoot,
    chain_id: u64,
    tip: CheckedTip,
    status: CoinStatus,
    path: Option<Box<[[u8; 32]; TREE_DEPTH]>>,
}

impl RecoveredCoin {
    /// What the note and the receipt agree on. This alone says nothing
    /// about current spendability.
    pub fn coin(&self) -> &FoundCoin {
        &self.coin
    }

    /// The first block in which this authority was recovered.
    pub fn block(&self) -> HeaderRoot {
        self.block
    }

    /// Check the network, selected chain identifier and exact tip again.
    pub fn status_at(
        &self,
        current: &ProvenChain,
        chain_id: u64,
    ) -> Result<CoinStatus, CoinHistoryError> {
        if current.checked_tip() != self.tip || chain_id != self.chain_id {
            return Err(CoinHistoryError::WrongContext);
        }
        Ok(self.status)
    }

    /// The root and input for a reveal, only while settled, nonzero and
    /// unspent at this exact tip. A different tip requires a fresh scan.
    /// Use the returned root in [`crate::RevealTerms`]. A copied input
    /// cannot track later blocks, so check again before submitting.
    pub fn owned_at(
        &self,
        current: &ProvenChain,
        chain_id: u64,
    ) -> Result<Option<(HeaderRoot, OwnedCoin)>, CoinHistoryError> {
        Ok(match (self.status_at(current, chain_id)?, &self.path) {
            (CoinStatus::Settled(root), Some(path)) => Some((root, self.coin.owned(**path))),
            _ => None,
        })
    }
}

/// The result of reading all the blocks, even when the key opened no notes.
pub struct CoinHistory {
    coins: Vec<RecoveredCoin>,
    discarded: Vec<(u32, DiscardedNote)>,
}

impl CoinHistory {
    /// The key's distinct authorities in append order, spent ones included.
    /// Identical copies of one commitment can only spend one marker.
    pub fn coins(&self) -> &[RecoveredCoin] {
        &self.coins
    }

    /// Authenticated notes that failed a check, each with its tree index.
    /// Unrelated notes do not appear here.
    pub fn discarded(&self) -> &[(u32, DiscardedNote)] {
        &self.discarded
    }
}

impl ProvenChain {
    /// Recover coin history from the digits, a chosen chain identifier and
    /// every block after genesis through this tip. Supply the canonical
    /// header and all raw consensus receipts in transaction order, including
    /// empty blocks. Fetch the same bulk ranges for every key.
    ///
    /// The caller chooses the intended network, identifier and current
    /// chain. The identifier is used to open notes and is not a header
    /// field. This checks inclusion on that chain, without re-executing
    /// transactions or strengthening the selected header check.
    ///
    /// Each receipt root and each coin and spent-marker root must agree.
    /// The path is frozen at the newest settled height or the final root
    /// of an earlier tree. Spends are checked through the tip. No additional
    /// request names a particular coin, marker or position.
    ///
    /// Storage grows with one block, the spent set and the key's matches
    /// and discarded notes. The caller can release each block as it is read.
    /// Treat an error as an unknown balance. A different identifier can
    /// open no notes even with the right key, so pin it to your network.
    ///
    /// ```
    /// use ghost_client::{CoinHistoryError, CoinStatus, PhantomKey, ProvenChain};
    ///
    /// fn settled_count(
    ///     key: &PhantomKey, chain: &ProvenChain, chain_id: u64,
    ///     blocks: impl Iterator<Item = (Vec<u8>, Vec<Vec<u8>>)>,
    /// ) -> Result<usize, CoinHistoryError> {
    ///     let history = chain.restore_coins_from_receipts(key, chain_id, blocks)?;
    ///     let mut count = 0;
    ///     for entry in history.coins() {
    ///         if let CoinStatus::Settled(_) = entry.status_at(chain, chain_id)? {
    ///             count += 1;
    ///         }
    ///     }
    ///     Ok(count)
    /// }
    /// ```
    pub fn restore_coins_from_receipts<H, B, R>(
        &self,
        key: &PhantomKey,
        chain_id: u64,
        blocks: impl IntoIterator<Item = (H, B)>,
    ) -> Result<CoinHistory, CoinHistoryError>
    where
        H: AsRef<[u8]>,
        B: AsRef<[R]>,
        R: AsRef<[u8]>,
    {
        let mut scan = Scan::new(self, key, chain_id);
        if self.tip_height() == 0 {
            let roots = self
                .recovery_roots_at(0)
                .ok_or(CoinHistoryError::Chain { height: 0 })?;
            scan.check_block(
                HeaderRoot {
                    height: 0,
                    root: roots.coin_tree_root,
                },
                roots.coin_marker_root,
            )?;
        }
        visit_blocks(
            self,
            blocks,
            |height| CoinHistoryError::Chain { height },
            |height, source| CoinHistoryError::Block { height, source },
            |height, header, root, receipts| {
                let bad = |source| CoinHistoryError::Block { height, source };
                let roots = crate::seal::recovery_roots(header)
                    .map_err(|e| bad(ReceiptError::Header(e)))?;
                let checked = check_block_receipts(receipts, root).map_err(bad)?;
                let block = HeaderRoot {
                    height,
                    root: roots.coin_tree_root,
                };
                for record in checked.records() {
                    scan.append(block, record)?;
                }
                scan.check_block(block, roots.coin_marker_root)
            },
        )?;
        scan.finish()
    }
}

struct Scan<'a> {
    key: &'a PhantomKey,
    note_key: NoteKey,
    chain_id: u64,
    tip: CheckedTip,
    tip_height: u64,
    sequence: Sequence,
    paths: Paths<usize>,
    markers: CoinMarkerSet,
    // The first block that filled each earlier tree. The last tree is
    // current until the first append to the following one.
    earlier: Vec<HeaderRoot>,
    full: Option<HeaderRoot>,
    settled: Option<HeaderRoot>,
    seen: BTreeMap<[u8; 32], usize>,
    conflict: bool,
    result: CoinHistory,
}

impl<'a> Scan<'a> {
    fn new(chain: &ProvenChain, key: &'a PhantomKey, chain_id: u64) -> Self {
        Self {
            key,
            note_key: key.note_key(),
            chain_id,
            tip: chain.checked_tip(),
            tip_height: chain.tip_height(),
            sequence: Sequence::new(),
            paths: Paths::new(Tree::Coin),
            markers: CoinMarkerSet::new(),
            earlier: Vec::new(),
            full: None,
            settled: None,
            seen: BTreeMap::new(),
            conflict: false,
            result: CoinHistory {
                coins: Vec::new(),
                discarded: Vec::new(),
            },
        }
    }

    fn append(&mut self, block: HeaderRoot, record: &CoinRecord) -> Result<(), CoinHistoryError> {
        let height = block.height;
        let leaf = record.appended();
        self.sequence
            .check(height, leaf.tree_index, leaf.position)
            .map_err(|source| CoinHistoryError::Block { height, source })?;
        let bad = CoinHistoryError::Leaf { height };
        let global = global_position(u64::from(leaf.tree_index), leaf.position).ok_or(bad)?;
        if leaf.position == 0 && leaf.tree_index != 0 {
            self.earlier.push(self.full.take().ok_or(bad)?);
            self.paths = Paths::new(Tree::Coin);
        }
        let hash = *leaf.leaf.as_bytes();
        if self.paths.next_position(&hash) != Some(leaf.position) {
            return Err(bad);
        }
        if let Some(marker) = record.marker() {
            self.markers
                .insert(*marker.as_bytes(), Some(global))
                .map_err(|source| CoinHistoryError::Marker { height, source })?;
        }
        let opened = self.open(block, record);
        self.paths.push(hash, opened);
        Ok(())
    }

    // All work depending on the private note key is local. In particular,
    // never stop consuming the public stream on a match or a bad note.
    fn open(&mut self, block: HeaderRoot, record: &CoinRecord) -> Option<usize> {
        let leaf = record.appended();
        let tree = leaf.tree_index;
        let opened = open_coin_note(
            self.key,
            &self.note_key,
            self.chain_id,
            tree,
            leaf.position,
            &TreeLeaf {
                commitment: leaf.leaf,
                note: leaf.note,
                salt: leaf.salt,
            },
        )?;
        let coin = match opened {
            Ok(coin) => coin,
            Err(discarded) => {
                self.result.discarded.push((tree, discarded));
                return None;
            }
        };
        if let CoinRecord::Commit { v, .. } = record {
            if *v != coin.amount.to_bytes() {
                let discarded = DiscardedNote {
                    position: leaf.position,
                    reason: DiscardReason::LeafMismatch,
                };
                self.result.discarded.push((tree, discarded));
                return None;
            }
        }
        let marker = *coin.marker.as_bytes();
        let coins = &mut self.result.coins;
        if let Some(&index) = self.seen.get(&marker) {
            self.conflict |= coins[index].coin.commitment != coin.commitment;
            return None;
        }
        let index = coins.len();
        self.seen.insert(marker, index);
        coins.push(RecoveredCoin {
            coin,
            block,
            tip: self.tip,
            chain_id: self.chain_id,
            status: CoinStatus::Waiting,
            path: None,
        });
        // Only a settled, nonzero coin could need a path. Recheck every
        // marker after processing the remaining blocks.
        (block.height <= self.tip_height.saturating_sub(SETTLE_DEPTH) && coin.amount.wei() != 0)
            .then_some(index)
    }

    fn check_block(
        &mut self,
        block: HeaderRoot,
        marker_root: [u8; 32],
    ) -> Result<(), CoinHistoryError> {
        let height = block.height;
        let filled = self.paths.count() == MAX_TREE_LEAVES && self.full.is_none();
        if filled {
            self.full = Some(block);
        }
        let settled = self.tip_height.saturating_sub(SETTLE_DEPTH);
        if height == settled {
            self.settled = Some(block);
        }
        let root = if height == settled || (filled && height < settled) {
            let (root, found) = self.paths.take_paths();
            for Opening { item, path } in found {
                self.result.coins[item].path = Some(path);
            }
            root
        } else {
            self.paths.root()
        };
        if root != block.root {
            return Err(CoinHistoryError::Root {
                height,
                tree: TreeRoot::CoinTree,
            });
        }
        if self.markers.root() != marker_root {
            return Err(CoinHistoryError::Root {
                height,
                tree: TreeRoot::CoinMarker,
            });
        }
        Ok(())
    }

    fn finish(mut self) -> Result<CoinHistory, CoinHistoryError> {
        if self.conflict {
            return Err(CoinHistoryError::ConflictingMarker);
        }
        for entry in &mut self.result.coins {
            let coin = &entry.coin;
            let earlier = self.earlier.get(coin.tree_index as usize);
            entry.status = if self.markers.contains(coin.marker.as_bytes()) {
                CoinStatus::Spent
            } else if coin.amount.wei() == 0 {
                CoinStatus::Empty
            } else {
                match choose_tree_state(
                    self.settled.as_slice(),
                    self.tip_height,
                    &entry.block,
                    earlier,
                ) {
                    TreeStateChoice::Settled(root) | TreeStateChoice::FinalRoot(root) => {
                        CoinStatus::Settled(root)
                    }
                    TreeStateChoice::Wait => CoinStatus::Waiting,
                }
            };
            if !matches!(entry.status, CoinStatus::Settled(_)) {
                entry.path = None;
            }
        }
        Ok(self.result)
    }
}
