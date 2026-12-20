//! The selected parent authenticates the starting frontier via its
//! execution state and its coin root. The selected child binds the ordered
//! effects and the root that must result from applying them.

use super::{CoinFrontier, TREE_DEPTH, TREE_POSITIONS};
use crate::lookup::{CoinMarkerSet, LookupTree, NO_POSITION, global_position};
use crate::receipts::{COIN_TREE_ACCOUNT, check_block_receipts_against_header, state};
use crate::{AppendedLeaf, CoinAction, ConfirmationError, HeaderChain, seal};

/// EIP-1186 evidence for the public reserved coin tree account. Each proof
/// is a root-to-leaf list of RLP nodes. Slots are in numeric order, 0..=35.
/// Even absent slots have a proof, which can be empty for an empty trie.
/// Bound the transport before collecting the response. Each of the 37
/// lists has at most 65 nodes, each at most 532 bytes.
#[derive(Debug)]
pub struct CoinStateProof<'a> {
    pub account: &'a [&'a [u8]],
    pub slots: &'a [Vec<&'a [u8]>],
}

fn number(word: &[u8; 32]) -> Option<u64> {
    if word[..24] != [0; 24] {
        return None;
    }
    Some(u64::from_be_bytes(word[24..].try_into().ok()?))
}

fn pristine(roots: &crate::HeaderRoots) -> bool {
    roots.coin_tree_root == super::coin_zeros()[TREE_DEPTH]
        && roots.coin_lookup_root == LookupTree::Coin.genesis_root()
        && roots.coin_marker_root == CoinMarkerSet::genesis_root()
}

impl HeaderChain {
    /// Do all three cumulative coin roots at this selected header equal
    /// their initial values? On an append-only chain this permits starting
    /// coin history here, even if earlier execution state has been pruned.
    pub fn pristine_coins(&self, height: u64, hash: [u8; 32]) -> Result<bool, ConfirmationError> {
        if self.best_hash_at(height) != Some(hash) {
            return Err(ConfirmationError::Block);
        }
        let header = self.header(&hash).ok_or(ConfirmationError::Block)?;
        Ok(pristine(
            &seal::recovery_roots(header).map_err(|_| ConfirmationError::Block)?,
        ))
    }
}

impl CoinStateProof<'_> {
    fn frontier(&self, header: &[u8], height: u64) -> Option<CoinFrontier> {
        let state = seal::state_root(header).ok()?;
        let roots = seal::recovery_roots(header).ok()?;
        let storage = state::storage_root(state, &COIN_TREE_ACCOUNT, self.account).ok()?;
        let mut words = [[0; 32]; 4 + TREE_DEPTH];
        if self.slots.len() != words.len() {
            return None;
        }
        for (index, (path, word)) in self.slots.iter().zip(&mut words).enumerate() {
            *word = state::slot(storage, index as u8, path).ok()?;
        }
        let tree_index = number(&words[0])?;
        let count = number(&words[1])?;
        let last_filled = number(&words[2])?;
        let full_root = (words[3] != [0; 32]).then_some(words[3]);
        if global_position(tree_index, 0)?.checked_add(count)? > NO_POSITION
            || count > TREE_POSITIONS
            || (count == TREE_POSITIONS) != full_root.is_some()
            || last_filled > height
            || (count == 0 && tree_index != 0)
        {
            return None;
        }
        let mut frontier = CoinFrontier {
            tree_index,
            count,
            full_root,
            ..CoinFrontier::new()
        };
        frontier.left.copy_from_slice(&words[4..]);
        for (level, left) in frontier.left.iter().enumerate() {
            if count >> level & 1 != 0 && *left == [0; 32] {
                return None;
            }
        }
        if frontier.root() != roots.coin_tree_root {
            return None;
        }
        // Only accept an empty history when all cumulative coin
        // commitments also agree that no coin or spend has been recorded.
        if count == 0 && !pristine(&roots) {
            return None;
        }
        Some(frontier)
    }

    /// Return the checked current tree index and leaf count at this block.
    /// (0, 0) proves a pristine coin tree and empty lookup and marker sets
    /// relative to the selected header. This says nothing about later blocks.
    pub fn check(
        &self,
        current: &HeaderChain,
        height: u64,
        hash: [u8; 32],
    ) -> Result<(u64, u64), ConfirmationError> {
        if current.best_hash_at(height) != Some(hash) {
            return Err(ConfirmationError::Block);
        }
        let header = current.header(&hash).ok_or(ConfirmationError::Block)?;
        let edge = self.frontier(header, height).ok_or(ConfirmationError::CoinTree)?;
        Ok((edge.tree_index, edge.count))
    }
}

impl CoinAction {
    /// Perform [CoinAction::confirm], then check every coin append in that
    /// block from the authenticated parent frontier up to the child's coin
    /// root. Both headers must still be on this selected branch. The cost
    /// depends on the block and bounded state paths, never on the number of
    /// preceding blocks or leaves. This does not establish current spendability.
    pub fn confirm_with_state<T: AsRef<[u8]>>(
        &self,
        current: &HeaderChain,
        height: u64,
        block_hash: [u8; 32],
        transactions: &[T],
        receipts: &[&[u8]],
        parent_state: &CoinStateProof<'_>,
    ) -> Result<AppendedLeaf, ConfirmationError> {
        use ConfirmationError::{Block, CoinTree};
        let expected = self.confirm(current, height, block_hash, transactions, receipts)?;
        let parent_hash = current.best_hash_at(height - 1).ok_or(Block)?;
        let parent = current.header(&parent_hash).ok_or(Block)?;
        let child = current.header(&block_hash).ok_or(Block)?;
        let mut edge = parent_state.frontier(parent, height - 1).ok_or(CoinTree)?;
        let block =
            check_block_receipts_against_header(child, receipts).map_err(ConfirmationError::Receipt)?;
        let mut matched = false;
        for record in block.records() {
            let item = record.appended();
            // A block can start a new tree only if the parent filled the
            // previous one. It cannot append across two different trees.
            if item.tree_index != expected.tree_index
                || global_position(u64::from(item.tree_index), item.position) != Some(edge.next_position())
                || item.leaf.as_bytes() == &[0; 32]
            {
                return Err(CoinTree);
            }
            matched |= item == &expected;
            edge.append(item.leaf.as_bytes());
        }
        let roots = seal::recovery_roots(child).map_err(|_| Block)?;
        if !matched || edge.root() != roots.coin_tree_root {
            return Err(CoinTree);
        }
        Ok(expected)
    }
}
