//! Right edge of a recovery tree. Remember sibling hashes only for leaves
//! the holder opened. A completed subtree needs one hash and a range of
//! matches, regardless of how many leaves it covers.

use ghost_proofs::{Tree, empty_leaf, tree_node};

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

#[cfg(test)]
mod tests {
    use super::*;
    use ghost_proofs::merkle_root;

    #[test]
    fn the_last_leaf_uses_all_32_siblings_and_finishes_this_tree() {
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
