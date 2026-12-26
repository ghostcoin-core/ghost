use super::*;
use crate::hash::TAG_DATA_MARKER_SET_NODE;
use std::sync::Barrier;

type Hash = [u8; 32];

// The original traversal invalidates both paths all the way to the root.
fn sweep(cache: &mut MerkleCache, mut low: usize, mut last: usize) {
    for row in &mut cache.levels {
        low /= 2;
        last /= 2;
        row.resize_with(last + 1, OnceLock::new);
        row[low].take();
        row[last].take();
    }
}

fn invariant(cache: &MerkleCache, mut last: usize) {
    assert_eq!(cache.levels.len(), TREE_DEPTH);
    for (level, row) in cache.levels.iter().enumerate() {
        last /= 2;
        assert_eq!(row.len(), last + 1);
        if let Some(parent) = cache.levels.get(level + 1) {
            for (i, child) in row.iter().enumerate() {
                if child.get().is_none() {
                    assert!(
                        parent[i / 2].get().is_none(),
                        "cached parent above empty slot {level}/{i}"
                    );
                }
            }
        }
    }
}

fn compare(cache: &MerkleCache, full: &MerkleCache, leaves: &[Hash], sample: usize, root: bool) {
    let leaf = |i: usize| leaves.get(i).copied();
    invariant(cache, leaves.len() - 1);
    assert_eq!(cache.levels, full.levels);
    // A witness alone populates a sparse subset of the rows.
    let siblings = cache.siblings(sample, leaf);
    assert_eq!(siblings, full.siblings(sample, leaf));
    if root {
        let expected = root_and_path(cache.tag, leaves.to_vec(), Some(sample));
        assert_eq!(siblings, expected.1);
        assert_eq!(cache.subtree(TREE_DEPTH, 0, &leaf), expected.0);
        assert_eq!(full.subtree(TREE_DEPTH, 0, &leaf), expected.0);
    }
    invariant(cache, leaves.len() - 1);
    assert_eq!(cache.levels, full.levels);
}

#[test]
fn sparse_reads_appends_and_rewinds_match_full_invalidation() {
    for tag in [
        TAG_COIN_LOOKUP_NODE,
        TAG_DATA_LOOKUP_NODE,
        TAG_COIN_MARKER_SET_NODE,
        TAG_DATA_MARKER_SET_NODE,
    ] {
        let mut cache = MerkleCache::new(tag);
        let mut full = cache.clone();
        let mut leaves = vec![[1; 32]];
        for (round, end) in [65, 63, 33, 127, 129, 1, 0, 64, 128, 3].into_iter().enumerate() {
            while leaves.len() != end + 1 {
                let old = leaves.len() - 1;
                let growing = old < end;
                let last = if growing { old + 1 } else { old - 1 };
                let low = (last * 17 + round) % (old.min(last) + 1);
                leaves[low][round] ^= 1;
                if growing {
                    leaves.push([last as u8; 32]);
                } else {
                    leaves.pop();
                }
                cache.changed(low, last);
                sweep(&mut full, low, last);
                if last % 11 == 3 || last.is_power_of_two() {
                    compare(&cache, &full, &leaves, low, last % 3 == 1);
                }
            }
            compare(&cache, &full, &leaves, end, true);
            // Change the predecessor without changing the width of any row.
            leaves[0][round] ^= 2;
            cache.changed(0, end);
            sweep(&mut full, 0, end);
            compare(&cache, &full, &leaves, 0, false);
            cache = cache.clone();
        }
    }
}

#[test]
fn clone_during_partial_publication_can_be_extended_independently() {
    let mut cache = MerkleCache::new(TAG_COIN_LOOKUP_NODE);
    cache.changed(0, 128); // One bulk allocation from a cold sentinel.
    let mut leaves: Vec<Hash> = (0..=128).map(|i| [i; 32]).collect();
    let pause = Barrier::new(2);
    let mut fork = std::thread::scope(|s| {
        let worker = s.spawn(|| {
            cache.subtree(TREE_DEPTH, 0, &|i| {
                if i == 128 {
                    // The left subtree is present, the right edge is still being filled.
                    pause.wait();
                    pause.wait();
                }
                leaves.get(i).copied()
            })
        });
        pause.wait();
        let snapshot = cache.clone();
        pause.wait();
        assert_eq!(worker.join().unwrap(), root_and_path(cache.tag, leaves.clone(), None).0);
        snapshot
    });
    invariant(&fork, 128);
    assert!(fork.levels[6][0].get().is_some());
    assert!(fork.levels[6][1].get().is_none());
    let original = cache.subtree(TREE_DEPTH, 0, &|i| leaves.get(i).copied());
    leaves[23][3] ^= 1;
    leaves.push([129; 32]);
    let mut full = fork.clone();
    sweep(&mut full, 23, 129);
    fork.changed(23, 129);
    compare(&fork, &full, &leaves, 23, true);
    assert_eq!(cache.subtree(TREE_DEPTH, 0, &|_| unreachable!()), original);
}
