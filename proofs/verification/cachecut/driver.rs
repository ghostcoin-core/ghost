//! The production cache, with one counter in its update loop. Nodes have opaque
//! labels. The real root and proof bytes are tested under client/src/lookup.
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::OnceLock;

type Label = [u8; 32];
type Nodes = BTreeMap<(usize, Label, Label), Label>;
thread_local! {
    static VISITS: Cell<usize> = const { Cell::new(0) };
    static LABELS: RefCell<Nodes> = RefCell::default();
}

fn empty_subtrees(_: &str) -> [Label; TREE_DEPTH + 1] {
    std::array::from_fn(|i| [i as u8; 32])
}

fn node(_: &str, level: usize, left: &Label, right: &Label) -> Label {
    LABELS.with_borrow_mut(|table| {
        let mut new = [255; 32];
        new[..8].copy_from_slice(&(table.len() as u64).to_be_bytes());
        *table.entry((level, *left, *right)).or_insert(new)
    })
}

include!("instrumented.rs");

fn view(cache: &MerkleCache) -> Vec<Vec<bool>> {
    cache
        .levels
        .iter()
        .map(|row| row.iter().map(|slot| slot.get().is_some()).collect())
        .collect()
}

fn reference(cache: &mut MerkleCache, mut low: usize, mut last: usize) {
    for row in &mut cache.levels {
        low /= 2;
        last /= 2;
        row.resize_with(last + 1, OnceLock::new);
        row[low].take();
        row[last].take();
    }
}

enum Read {
    None,
    Root,
    Subtree(usize, usize),
    Witness(usize),
}

fn probe(old: usize, low: usize, last: usize, read: Read) {
    let mut start = MerkleCache::new("fixture");
    start.changed(0, old);
    let leaf = |i: usize| (i <= old).then_some([(64 + i) as u8; 32]);
    match read {
        Read::None => {}
        Read::Root => {
            start.subtree(TREE_DEPTH, 0, &leaf);
        }
        Read::Subtree(height, index) => {
            start.subtree(height, index, &leaf);
        }
        Read::Witness(at) => {
            start.siblings(at, leaf);
        }
    }
    let mut actual = start.clone();
    let mut full = start.clone();
    reference(&mut full, low, last);
    VISITS.set(0);
    actual.changed(low, last);
    let visits = VISITS.get();
    let equal = actual.levels == full.levels;
    println!(
        "  ⟨{low},{last},{:?},{visits},{:?},{equal}⟩,",
        view(&start),
        view(&actual)
    );
}

fn main() {
    use Read::*;
    println!("import CacheReplay\n\nnamespace Ghost.CacheCut\n\ndef probes : List Probe := [");
    for (old, last) in [(0, 1), (1, 2), (7, 8), (8, 7), (0, 17)] {
        probe(old, 0, last, None)
    }
    probe(6, 4, 7, Root);
    probe(7, 0, 6, Root);
    probe(8, 8, 9, Root);
    probe(7, 0, 7, Subtree(1, 0));
    probe(7, 0, 7, Subtree(1, 3));
    probe(7, 0, 7, Subtree(2, 0));
    probe(7, 5, 8, Witness(4));
    probe(10, 3, 9, Witness(1));
    probe(15, 8, 16, Witness(9));
    println!("]\n\nend Ghost.CacheCut");
}
