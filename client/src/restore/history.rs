//! Shared block and leaf ordering for full receipt scans.

use crate::{ProvenChain, ReceiptError};

// Positions start at zero at genesis. The block that fills the last
// position of a tree must publish its final root before rollover.
#[derive(Clone)]
pub(super) struct Sequence {
    next: Option<(u32, u32)>,
    last_height: u64,
}

impl Sequence {
    pub(super) fn new() -> Self {
        Self {
            next: Some((0, 0)),
            last_height: 0,
        }
    }

    pub(super) fn check(
        &mut self,
        height: u64,
        tree_index: u32,
        position: u32,
    ) -> Result<(), ReceiptError> {
        if self.next != Some((tree_index, position))
            || (position == 0 && height == self.last_height)
        {
            return Err(ReceiptError::RecordSequence {
                tree_index,
                position,
            });
        }
        self.next = match position.checked_add(1) {
            Some(next) => Some((tree_index, next)),
            None => tree_index.checked_add(1).map(|tree| (tree, 0)),
        };
        self.last_height = height;
        Ok(())
    }
}

// The last block of a checked prefix. Only advance this after reaching
// the selected tip and verifying all of the receipt and tree evidence.
#[derive(Clone, Copy)]
pub(super) struct Boundary {
    pub(super) height: u64,
    hash: [u8; 32],
}

impl Boundary {
    pub(super) fn genesis(chain: &ProvenChain) -> Self {
        Self {
            height: 0,
            hash: chain.expected_genesis_hash(),
        }
    }
}

// Receipts may start earlier than the checked tail. Link every supplied
// header back to the saved prefix and forward to the exact checked tip.
// Read each header once, including through adapters with interior state.
pub(super) fn visit_blocks<H, B, R, E>(
    chain: &ProvenChain,
    from: Boundary,
    blocks: impl IntoIterator<Item = (H, B)>,
    bad_chain: fn(u64) -> E,
    bad_block: fn(u64, ReceiptError) -> E,
    mut visit: impl FnMut(Boundary, &[u8], &[u8; 32], &[R]) -> Result<(), E>,
) -> Result<(), E>
where
    H: AsRef<[u8]>,
    B: AsRef<[R]>,
    R: AsRef<[u8]>,
{
    let mut parent = from.hash;
    let mut height = from.height;
    if height > chain.tip_height() || chain.hash_at(height).is_some_and(|hash| hash != parent) {
        return Err(bad_chain(height));
    }
    for (header, receipts) in blocks {
        height = height.checked_add(1).ok_or_else(|| bad_chain(height))?;
        let bytes = header.as_ref();
        let (link, receipts_root) = crate::seal::receipt_header(bytes)
            .map_err(|e| bad_block(height, ReceiptError::Header(e)))?;
        if height > chain.tip_height()
            || height != link.number
            || link.parent_hash != parent
            || chain.hash_at(height).is_some_and(|hash| hash != link.hash)
        {
            return Err(bad_chain(height));
        }
        parent = link.hash;
        visit(
            Boundary {
                height,
                hash: parent,
            },
            bytes,
            &receipts_root,
            receipts.as_ref(),
        )?;
    }
    if height != chain.tip_height() || parent != chain.tip_hash() {
        return Err(bad_chain(height.saturating_add(1)));
    }
    Ok(())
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
