//! Right edge of a recovery tree. Remember sibling hashes only for leaves
//! the holder opened. A completed subtree needs one hash and a range of
//! matches, regardless of how many leaves it covers.

use ghost_proofs::{Tree, empty_leaf, merkle_root, tree_node};

use super::{MAX_TREE_LEAVES, TREE_DEPTH};

type Hash = [u8; 32];

#[derive(Clone)]
pub(super) struct Opening<T> {
    pub(super) item: T,
    pub(super) path: Box<[Hash; TREE_DEPTH]>,
}

#[derive(Clone, Copy, Default)]
struct Subtree {
    hash: Hash,
    // Index of the first opening in this subtree, or the end if empty.
    first: usize,
}

impl Subtree {
    // These adjacent subtrees end at the latest leaf. At the level where
    // they meet, each is the other's missing sibling. An empty output
    // slice computes just a root, leaving all unfinished paths untouched.
    fn join<T>(self, right: Self, tree: Tree, level: usize, openings: &mut [Opening<T>]) -> Self {
        if !openings.is_empty() {
            for item in &mut openings[self.first..right.first] {
                item.path[level] = right.hash;
            }
            for item in &mut openings[right.first..] {
                item.path[level] = self.hash;
            }
        }
        Self {
            hash: tree_node(tree, level as u8, &self.hash, &right.hash),
            first: self.first,
        }
    }
}

#[derive(Clone)]
pub(super) struct Paths<T> {
    tree: Tree,
    zeros: [Hash; TREE_DEPTH],
    count: u64,
    cached_root: Option<Hash>,
    // One completed subtree for each set bit in count. The last slot
    // holds the full root when all 2^32 positions have been filled.
    left: [Subtree; TREE_DEPTH + 1],
    openings: Vec<Opening<T>>,
}

impl<T> Paths<T> {
    pub(super) fn new(tree: Tree) -> Self {
        let mut zeros = [empty_leaf(); TREE_DEPTH];
        for level in 1..TREE_DEPTH {
            let prev = &zeros[level - 1];
            zeros[level] = tree_node(tree, (level - 1) as u8, prev, prev);
        }
        Self {
            tree,
            zeros,
            count: 0,
            cached_root: None,
            left: [Subtree::default(); TREE_DEPTH + 1],
            openings: Vec::new(),
        }
    }

    pub(super) fn count(&self) -> u64 {
        self.count
    }

    pub(super) fn next_position(&self, leaf: &Hash) -> Option<u32> {
        (self.count < MAX_TREE_LEAVES && *leaf != self.zeros[0]).then_some(self.count as u32)
    }

    pub(super) fn push(&mut self, hash: Hash, item: Option<T>) {
        debug_assert!(self.next_position(&hash).is_some());
        let mut node = Subtree {
            hash,
            first: self.openings.len(),
        };
        if let Some(item) = item {
            self.openings.push(Opening {
                item,
                path: Box::new([[0; 32]; TREE_DEPTH]),
            });
        }
        let height = self.count.trailing_ones() as usize;
        for level in 0..height {
            node = self.left[level].join(node, self.tree, level, &mut self.openings);
        }
        self.left[height] = node;
        self.count += 1;
        self.cached_root = None;
    }

    fn fold(&self, openings: &mut [Opening<T>]) -> Hash {
        if self.count == MAX_TREE_LEAVES {
            return self.left[TREE_DEPTH].hash;
        }
        let first = openings.len();
        let empty = |hash| Subtree { hash, first };
        let mut node = empty(self.zeros[0]);
        for (level, &zero) in self.zeros.iter().enumerate() {
            node = if self.count >> level & 1 == 1 {
                self.left[level].join(node, self.tree, level, openings)
            } else {
                node.join(empty(zero), self.tree, level, openings)
            };
        }
        node.hash
    }

    // Quiet blocks still compare their header root, without recomputing
    // the same 32 parents when there are no more appends.
    pub(super) fn root(&mut self) -> Hash {
        if let Some(root) = self.cached_root {
            return root;
        }
        let root = self.fold(&mut []);
        self.cached_root = Some(root);
        root
    }

    // Freeze these paths at this exact count. Further appends can still be
    // checked against later roots, without changing a single saved sibling.
    pub(super) fn take_paths(&mut self) -> (Hash, Vec<Opening<T>>) {
        let mut found = core::mem::take(&mut self.openings);
        let root = self.fold(&mut found);
        self.cached_root = Some(root);
        for slot in &mut self.left {
            slot.first = 0;
        }
        (root, found)
    }
}

/// A coin tree frontier with at most one path, for the latest selected leaf.
/// The caller checks the receipt order, block roots and tree index before
/// using a path, and starts a new frontier at each verified rollover.
#[derive(Clone)]
pub struct CoinStreamTree(Paths<u32>);

impl CoinStreamTree {
    /// Start before the first leaf of an empty coin tree.
    pub fn new() -> Self {
        Self(Paths::new(Tree::Coin))
    }

    /// The number of leaves, including the full count of 2^32.
    pub fn count(&self) -> u64 {
        self.0.count()
    }

    /// The current root, leaving the selected path open for later appends.
    pub fn root(&mut self) -> Hash {
        self.0.root()
    }

    /// Reopen one saved path on an unselected frontier at the exact prefix
    /// where it was frozen. Membership alone says nothing about spent status.
    pub fn resume_path(
        &mut self,
        position: u32,
        leaf: Hash,
        path: [Hash; TREE_DEPTH],
    ) -> Result<(), &'static str> {
        let edge = &mut self.0;
        if !edge.openings.is_empty() {
            return Err("the coin tree already tracks a path");
        }
        if u64::from(position) >= edge.count {
            return Err("the coin position is outside this prefix");
        }
        if leaf == edge.zeros[0] {
            return Err("cannot resume the empty coin leaf");
        }
        let root = edge.cached_root.unwrap_or_else(|| edge.fold(&mut []));
        if merkle_root(Tree::Coin, &leaf, position, &path) != root {
            return Err("the coin path does not match this prefix");
        }

        // Occupied slots in increasing height cover the prefix from right
        // to left. The one opening precedes exactly the subtrees strictly
        // to its right. Keep the full count and the last slot's width in u64.
        let mut start = edge.count;
        for (level, slot) in edge.left.iter_mut().enumerate() {
            let width = 1u64 << level;
            if edge.count & width != 0 {
                start -= width;
                slot.first = usize::from(u64::from(position) < start);
            }
        }
        edge.openings.push(Opening {
            item: position,
            path: Box::new(path),
        });
        edge.cached_root = Some(root);
        Ok(())
    }

    /// Append the next leaf. A gap, duplicate position, empty leaf or
    /// append to a full tree leaves both the frontier and paths unchanged.
    pub fn push(&mut self, position: u32, leaf: Hash, track: bool) -> Result<(), &'static str> {
        if self.count() >= MAX_TREE_LEAVES {
            return Err("the coin tree is full");
        }
        let next = self.0.next_position(&leaf).ok_or("cannot append the empty coin leaf")?;
        if position != next {
            return Err("the coin leaf is out of sequence");
        }
        // The page selects the last unspent coin in append order. The
        // next match replaces its predecessor, even across batches.
        // Reset only opening offsets, preserving every subtree hash.
        if track && !self.0.openings.is_empty() {
            self.0.openings.clear();
            for slot in &mut self.0.left {
                slot.first = 0;
            }
        }
        self.0.push(leaf, track.then_some(position));
        Ok(())
    }

    /// Freeze the selected path at this exact root. Later appends
    /// extend the same tree without changing the returned path.
    pub fn take_path(&mut self) -> Option<(u32, Box<[Hash; TREE_DEPTH]>)> {
        let (_, mut openings) = self.0.take_paths();
        debug_assert!(openings.len() <= 1);
        openings.pop().map(|o| (o.item, o.path))
    }
}

impl Default for CoinStreamTree {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::restore::CoinPrefixes;

    fn before_last_leaf() -> (Paths<u32>, [Hash; TREE_DEPTH]) {
        // A prefix of 2^32 - 1 copies of the same nonempty leaf has one
        // complete left subtree of each height. Build that edge directly.
        let mut paths = Paths::new(Tree::Coin);
        paths.count = MAX_TREE_LEAVES - 1;
        let mut hash = [11; 32];
        let mut siblings = [[0; 32]; TREE_DEPTH];
        for (level, sibling) in siblings.iter_mut().enumerate() {
            *sibling = hash;
            paths.left[level] = Subtree { hash, first: 0 };
            hash = tree_node(Tree::Coin, level as u8, &hash, &hash);
        }
        (paths, siblings)
    }

    #[test]
    fn the_last_leaf_uses_all_32_siblings_and_finishes_this_tree() {
        let (mut paths, siblings) = before_last_leaf();
        let last = [12; 32];
        let before = paths.root();
        assert_eq!(paths.next_position(&last), Some(u32::MAX));
        paths.push(last, Some(7));
        assert_eq!(paths.count(), MAX_TREE_LEAVES);
        assert_eq!(paths.next_position(&last), None);
        let expected = merkle_root(Tree::Coin, &last, u32::MAX, &siblings);
        assert_ne!(expected, before);
        assert_eq!(paths.root(), expected);
        let (root, openings) = paths.take_paths();
        assert_eq!(root, expected);
        assert_eq!(openings.len(), 1);
        assert_eq!(openings[0].item, 7);
        assert_eq!(*openings[0].path, siblings);
        assert_eq!(paths.root(), root);
        assert!(paths.take_paths().1.is_empty());
    }

    #[test]
    fn coin_stream_fills_the_last_position_once_and_never_wraps() {
        let (edge, siblings) = before_last_leaf();
        let mut stream = CoinStreamTree(edge);
        let last = [37; 32];
        let before = merkle_root(Tree::Coin, &empty_leaf(), u32::MAX, &siblings);
        assert_eq!(stream.root(), before);
        assert!(stream.push(0, last, true).is_err());
        assert!(stream.push(u32::MAX, empty_leaf(), true).is_err());
        assert_eq!(stream.count(), u64::from(u32::MAX));
        assert_eq!(stream.root(), before);

        stream.push(u32::MAX, last, true).unwrap();
        let full = merkle_root(Tree::Coin, &last, u32::MAX, &siblings);
        assert_eq!(stream.count(), 1u64 << 32);
        assert_eq!(stream.root(), full);
        for position in [0, 1, u32::MAX] {
            assert!(stream.push(position, last, true).is_err());
        }
        assert_eq!(stream.take_path(), Some((u32::MAX, Box::new(siblings))));
        assert!(stream.push(0, last, false).is_err());
        assert_eq!(stream.count(), 1u64 << 32);
        assert_eq!(stream.root(), full);
        assert!(stream.take_path().is_none());
    }

    #[test]
    fn resumed_paths_match_uninterrupted_openings_across_prefixes() {
        let leaves: Vec<Hash> = (1..=131).map(|n| [n; 32]).collect();
        let mut roots = CoinPrefixes::new(&leaves);
        let mut public = CoinStreamTree::new();
        let mut reference = Paths::new(Tree::Coin);
        for (i, &leaf) in leaves.iter().enumerate() {
            reference.push(leaf, Some(i as u32));
        }
        let (final_root, final_paths) = reference.take_paths();
        let mut prefix = Paths::new(Tree::Coin);
        for count in [1, 2, 3, 5, 8, 13, 21, 31, 32, 47, 64, 93, 127, 128, 129] {
            let start = public.count() as usize;
            for (i, &leaf) in leaves[..count].iter().enumerate().skip(start) {
                prefix.push(leaf, Some(i as u32));
                public.push(i as u32, leaf, false).unwrap();
            }
            let expected = roots.root_at(count).unwrap();
            assert_eq!(public.root(), expected);
            for saved in prefix.clone().take_paths().1 {
                let mut stream = public.clone();
                let at = saved.item as usize;
                stream
                    .resume_path(saved.item, leaves[at], *saved.path)
                    .unwrap();
                assert_eq!(stream.clone().take_path(), Some((saved.item, saved.path)));
                for (i, &leaf) in leaves.iter().enumerate().skip(count) {
                    stream.push(i as u32, leaf, false).unwrap();
                }
                assert_eq!(stream.root(), final_root);
                let (position, path) = stream.take_path().unwrap();
                assert_eq!(position, saved.item);
                assert_eq!(path, final_paths[at].path);
                assert_eq!(
                    merkle_root(Tree::Coin, &leaves[at], position, &path),
                    final_root
                );
            }
            assert!(public.0.openings.is_empty());
        }
        assert_eq!(roots.root_at(leaves.len()), Some(final_root));
    }

    #[test]
    fn resume_refusals_leave_the_frontier_and_selection_unchanged() {
        let mut stream = CoinStreamTree::new();
        let first = [8; 32];
        let path = stream.0.zeros;
        assert!(stream.resume_path(0, first, path).is_err());
        stream.push(0, first, false).unwrap();
        let mut wrong = path;
        wrong[TREE_DEPTH - 1][0] ^= 1;
        assert!(stream.resume_path(0, first, wrong).is_err());
        assert!(stream.resume_path(0, [9; 32], path).is_err());
        assert!(stream.resume_path(0, empty_leaf(), path).is_err());
        assert!(stream.resume_path(1, first, path).is_err());
        assert!(stream.resume_path(u32::MAX, first, path).is_err());
        assert!(stream.0.cached_root.is_none());
        assert!(stream.0.openings.is_empty());
        assert!(stream.0.left.iter().all(|slot| slot.first == 0));
        stream.resume_path(0, first, path).unwrap();
        stream.push(1, [9; 32], false).unwrap();
        stream.push(2, [10; 32], false).unwrap();
        let (position, current) = stream.take_path().unwrap();
        assert!(stream.resume_path(position, first, path).is_err());
        assert!(stream.resume_path(1, first, *current).is_err());
        stream.resume_path(position, first, *current).unwrap();
        let mut other = *current;
        other[0] = first;
        assert!(stream.resume_path(1, [9; 32], other).is_err());
        assert_eq!(stream.clone().take_path(), Some((0, current)));

        // Replacing position 0 while merging both occupied slots must
        // discard the old selection and its offsets before the joins.
        stream.push(3, [11; 32], true).unwrap();
        stream.push(4, [12; 32], false).unwrap();
        let (position, newest) = stream.take_path().unwrap();
        assert_eq!(position, 3);
        assert_eq!(
            merkle_root(Tree::Coin, &[11; 32], position, &newest),
            stream.root()
        );
        assert!(stream.take_path().is_none());
    }

    #[test]
    fn resume_across_the_last_append_and_at_the_full_count() {
        let (edge, siblings) = before_last_leaf();
        let mut stream = CoinStreamTree(edge);
        // The first leaf's top sibling covers the one remaining vacancy.
        // Filling it with another copy makes every subtree uniform.
        let mut first = stream.clone();
        let mut leftmost = siblings;
        let mut right = empty_leaf();
        for (level, left) in siblings[..TREE_DEPTH - 1].iter().enumerate() {
            right = tree_node(Tree::Coin, level as u8, left, &right);
        }
        leftmost[TREE_DEPTH - 1] = right;
        first.resume_path(0, [11; 32], leftmost).unwrap();
        first.push(u32::MAX, [11; 32], false).unwrap();
        assert_eq!(first.take_path(), Some((0, Box::new(siblings))));

        let mut previous = siblings;
        previous[0] = empty_leaf();
        let at = u32::MAX - 1;
        stream.resume_path(at, [11; 32], previous).unwrap();
        let last = [37; 32];
        stream.push(u32::MAX, last, false).unwrap();
        previous[0] = last;
        assert_eq!(stream.take_path(), Some((at, Box::new(previous))));
        assert_eq!(stream.count(), MAX_TREE_LEAVES);
        assert_eq!(
            stream.root(),
            merkle_root(Tree::Coin, &last, u32::MAX, &siblings)
        );
        stream.resume_path(u32::MAX, last, siblings).unwrap();
        assert!(stream.push(0, last, true).is_err());
        assert_eq!(stream.take_path(), Some((u32::MAX, Box::new(siblings))));
    }

    #[test]
    fn coin_stream_tracks_only_the_last_selection_across_batches_and_freezes_its_path() {
        let leaves: Vec<Hash> = (0..385u32)
            .map(|i| {
                let mut leaf = [0; 32];
                leaf[..4].copy_from_slice(&i.to_be_bytes());
                leaf
            })
            .collect();
        let mut reference = CoinPrefixes::new(&leaves);
        let mut stream = CoinStreamTree::new();
        let tracked = [0, 2, 7, 16, 31, 32, 93, 127, 241];
        for end in [0, 3, 8, 31, 32, 65, 129, 257] {
            for position in u32::try_from(stream.count()).unwrap()..end {
                stream
                    .push(position, leaves[position as usize], tracked.contains(&position))
                    .unwrap();
            }
            let expected = reference.root_at(end as usize).unwrap();
            let last = tracked.iter().copied().filter(|&i| i < end).next_back();
            assert_eq!(stream.0.openings.len(), usize::from(last.is_some()));
            let mut probe = CoinStreamTree(stream.0.clone());
            let saved = probe.take_path();
            assert_eq!(saved.as_ref().map(|p| p.0), last);
            if let Some((position, path)) = saved {
                assert_eq!(merkle_root(Tree::Coin, &leaves[position as usize], position, &path), expected);
            }
            assert_eq!(stream.root(), expected);
            assert!(stream.push(end + 1, [1; 32], true).is_err());
            if end > 0 {
                assert!(stream.push(end - 1, [1; 32], true).is_err());
            }
            assert!(stream.push(end, empty_leaf(), true).is_err());
            assert_eq!(stream.count(), u64::from(end));
            assert_eq!(stream.root(), expected);
        }
        let frozen = stream.root();
        let (position, path) = stream.take_path().unwrap();
        assert_eq!(position, 241);
        for position in 257..384 {
            stream.push(position, leaves[position as usize], false).unwrap();
        }
        assert_eq!(Some(stream.root()), reference.root_at(384));
        assert!(stream.take_path().is_none());
        assert_eq!(merkle_root(Tree::Coin, &leaves[position as usize], position, &path), frozen);
        stream.push(384, leaves[384], true).unwrap();
        let current = reference.root_at(385).unwrap();
        assert_eq!(stream.root(), current);
        let next = stream.take_path().unwrap();
        assert_eq!(next.0, 384);
        assert_eq!(merkle_root(Tree::Coin, &leaves[384], 384, &next.1), current);
    }

    #[test]
    fn later_appends_keep_the_frozen_path_and_get_fresh_siblings() {
        let mut paths = Paths::new(Tree::Coin);
        for n in 1..=65 {
            let leaf = [n; 32];
            paths.push(leaf, Some(n));
            let expected = paths.root();
            assert_eq!(paths.root(), expected);
            let (root, openings) = paths.take_paths();
            assert_eq!(openings.len(), 1);
            let opening = &openings[0];
            assert_eq!(opening.item, n);
            assert_eq!(root, expected);
            assert_eq!(
                merkle_root(Tree::Coin, &leaf, u32::from(n - 1), &opening.path),
                root
            );
        }
    }
}
