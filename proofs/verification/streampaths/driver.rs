// Use only public synthetic labels. No network, wallet or proof library.
extern crate self as ghost_proofs;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
include!("limits.rs");

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Tree {
    Coin,
    Data,
}

type Label = [u8; 32];
type Path = [Label; TREE_DEPTH];
type Nodes = BTreeMap<(u8, Label, Label), Label>;
thread_local! {
    static NODES: RefCell<Nodes> = const { RefCell::new(BTreeMap::new()) };
    static CALLS: Cell<usize> = const { Cell::new(0) };
}

fn empty_leaf() -> Label {
    [20; 32]
}

fn tree_node(tree: Tree, level: u8, left: &Label, right: &Label) -> Label {
    CALLS.set(CALLS.get() + 1);
    if tree == Tree::Data {
        return [level + 1; 32];
    }
    // Give each ordinary ordered parent observation a distinct token.
    NODES.with_borrow_mut(|seen| {
        let id = seen.len() as u64;
        *seen.entry((level, *left, *right)).or_insert_with(|| {
            let mut tag = [0xfe; 32];
            tag[..8].copy_from_slice(&id.to_le_bytes());
            tag
        })
    })
}

fn merkle_root(tree: Tree, leaf: &Label, position: u32, path: &Path) -> Label {
    let mut value = *leaf;
    for (level, peer) in path.iter().enumerate() {
        value = if position >> level & 1 == 1 {
            tree_node(tree, level as u8, peer, &value)
        } else {
            tree_node(tree, level as u8, &value, peer)
        };
    }
    value
}

fn leaf(i: usize) -> Label {
    let mut tag = [0xfd; 32];
    tag[8..16].copy_from_slice(&(i as u64).to_le_bytes());
    tag
}

// Materialize each occupied layer from left to right, independently of
// any frontier representation. Pad the missing neighbor at its level.
fn layers(count: usize) -> (Label, Vec<Path>) {
    let mut rows = vec![[[0; 32]; TREE_DEPTH]; count];
    let mut nodes: Vec<_> = (0..count).map(leaf).collect();
    let mut empty = empty_leaf();
    for level in 0..TREE_DEPTH {
        for (p, row) in rows.iter_mut().enumerate() {
            row[level] = nodes.get((p >> level) ^ 1).copied().unwrap_or(empty);
        }
        nodes = nodes
            .chunks(2)
            .map(|pair| tree_node(Tree::Coin, level as u8, &pair[0], pair.get(1).unwrap_or(&empty)))
            .collect();
        empty = tree_node(Tree::Coin, level as u8, &empty, &empty);
    }
    (nodes.first().copied().unwrap_or(empty), rows)
}

mod native {
    include!("native.rs");
    use super::{CALLS, Path, layers, leaf};

    fn state(
        edge: &Paths<u32>,
    ) -> (
        Tree,
        Path,
        u64,
        Option<Hash>,
        [(Hash, usize); TREE_DEPTH + 1],
        Vec<(u32, Path)>,
    ) {
        (
            edge.tree,
            edge.zeros,
            edge.count,
            edge.cached_root,
            edge.left.map(|s| (s.hash, s.first)),
            edge.openings.iter().map(|o| (o.item, *o.path)).collect(),
        )
    }

    fn batches() {
        for mode in 0..3 {
            let mut edge = Paths::new(Tree::Coin);
            let mut selected = vec![];
            for count in 0..=129 {
                if count > 0 {
                    let p = count - 1;
                    let keep = mode == 0 || (mode == 1 && (p % 11 == 4 || p % 7 == 2));
                    let item = 960 - (p as u32) * 3;
                    if keep {
                        selected.push((p, item));
                    }
                    let fresh = leaf(p);
                    assert_eq!(edge.next_position(&fresh), Some(p as u32));
                    CALLS.set(0);
                    edge.push(fresh, keep.then_some(item));
                    assert_eq!(CALLS.get(), p.trailing_ones() as usize);
                    assert_eq!(edge.cached_root, None);
                }
                assert_eq!(edge.count(), count as u64);
                let (root, rows) = layers(count);
                let mut expected = state(&edge);
                expected.3 = Some(root);
                CALLS.set(0);
                assert_eq!(edge.root(), root);
                assert_eq!(CALLS.get(), TREE_DEPTH);
                assert_eq!(edge.root(), root);
                assert_eq!(CALLS.get(), TREE_DEPTH);
                assert_eq!(state(&edge), expected);
                let mut copy = edge.clone();
                let (frozen, out) = copy.take_paths();
                assert_eq!(frozen, root);
                assert!(copy.openings.is_empty() && copy.left.iter().all(|slot| slot.first == 0));
                assert_eq!(out.len(), selected.len());
                for (entry, &(p, item)) in out.iter().zip(&selected) {
                    assert_eq!(entry.item, item);
                    assert_eq!(*entry.path, rows[p]);
                }
                if [3, 9, 32, 61, 96].contains(&count) {
                    edge = copy;
                    selected.clear();
                }
            }
        }
    }

    fn picked(edge: &CoinStreamTree, position: usize) {
        let mut frozen = edge.clone();
        let (root, paths) = layers(frozen.count() as usize);
        assert_eq!(frozen.root(), root);
        let (pos, saved) = frozen.take_path().unwrap();
        assert_eq!(pos, position as u32);
        assert_eq!(*saved, paths[position]);
        assert!(frozen.take_path().is_none());
    }

    fn replay(n: usize, p: usize, cold: bool) -> Vec<usize> {
        let mut direct = CoinStreamTree::default();
        let mut reopened = CoinStreamTree::new();
        for i in 0..n {
            direct.push(i as u32, leaf(i), i == p).unwrap();
            reopened.push(i as u32, leaf(i), false).unwrap();
        }
        let (position, path) = direct.clone().take_path().unwrap();
        if !cold {
            reopened = direct.clone();
            reopened.take_path().unwrap();
        }
        assert_eq!(reopened.0.cached_root.is_none(), cold);
        reopened.resume_path(position, leaf(p), *path).unwrap();
        let markers = reopened.0.left.map(|s| s.first);
        let mut latest = p;
        for i in n..n + 6 {
            assert_eq!(direct.root(), reopened.root());
            for edge in [&mut direct, &mut reopened] {
                let before = state(&edge.0);
                assert!(edge.push((i + 1) as u32, leaf(i), true).is_err());
                assert_eq!(state(&edge.0), before);
                edge.push(i as u32, leaf(i), i == n + 3).unwrap();
            }
            if i == n + 3 {
                latest = i;
            }
            assert_eq!(direct.clone().take_path(), reopened.clone().take_path());
            picked(&reopened, latest);
        }
        markers.to_vec()
    }

    fn code(result: Result<(), &'static str>) -> u8 {
        match result {
            Ok(()) => 0,
            Err("the coin tree already tracks a path" | "the coin tree is full") => 1,
            Err("the coin position is outside this prefix" | "cannot append the empty coin leaf") => 2,
            Err("cannot resume the empty coin leaf" | "the coin leaf is out of sequence") => 3,
            Err("the coin path does not match this prefix") => 4,
            other => panic!("unexpected result {other:?}"),
        }
    }

    fn gates() {
        let mut base = CoinStreamTree::default();
        base.push(0, leaf(0), true).unwrap();
        for (name, busy, p, empty, matches) in [
            ("Busy", true, 1, true, false),
            ("Outside", false, 1, true, false),
            ("Empty", false, 0, true, false),
            ("Root", false, 0, false, false),
            ("Pass", false, 0, false, true),
        ] {
            let mut edge = base.clone();
            let (_, mut path) = edge.take_path().unwrap();
            if busy {
                edge = base.clone();
            }
            if !matches {
                path[1] = leaf(987);
            }
            edge.0.cached_root = None;
            let before = state(&edge.0);
            let c = code(edge.resume_path(p, if empty { empty_leaf() } else { leaf(0) }, *path));
            if c != 0 {
                assert_eq!(state(&edge.0), before);
            }
            emit(
                &format!("Resume{name}"),
                &format!("resumeGate {busy} {p} 1 {empty} {matches} = {c}"),
            );
        }
        for (name, p, empty) in [
            ("Empty", 0, true),
            ("Duplicate", 0, false),
            ("Gap", 2, false),
            ("Pass", 1, false),
        ] {
            let mut edge = base.clone();
            let before = state(&edge.0);
            let c = code(edge.push(p, if empty { empty_leaf() } else { leaf(1) }, true));
            if c != 0 {
                assert_eq!(state(&edge.0), before);
            }
            emit(&format!("Push{name}"), &format!("pushGate 1 {p} {empty} = {c}"));
        }
    }

    // A compressed last frontier with one known subtree per set bit.
    fn end_edge() -> CoinStreamTree {
        let mut edge = CoinStreamTree::new();
        edge.0.count = MAX_TREE_LEAVES - 1;
        for l in 0..TREE_DEPTH {
            edge.0.left[l].hash = [70 + l as u8; 32];
        }
        edge
    }

    fn boundary() {
        let mut edge = end_edge();
        let last = u32::MAX;
        let fresh = [201; 32];
        CALLS.set(0);
        edge.push(last, fresh, true).unwrap();
        assert_eq!(CALLS.get(), TREE_DEPTH);
        assert_eq!(edge.count(), MAX_TREE_LEAVES);
        let root = edge.root();
        let (p, path) = edge.take_path().unwrap();
        assert_eq!(CALLS.get(), TREE_DEPTH);
        assert_eq!(p, last);
        assert_eq!(root, merkle_root(Tree::Coin, &fresh, p, &path));
        let digits: Vec<_> = path.iter().map(uniform).collect();
        emit("LastPath", &format!("lastSiblings = {digits:?}"));
        edge.resume_path(p, fresh, *path).unwrap();
        let before = state(&edge.0);
        let c = code(edge.push(0, empty_leaf(), true));
        assert_eq!(state(&edge.0), before);
        emit("PushFull", &format!("pushGate {} 0 true = {c}", edge.count()));
        emit(
            "ScanFull",
            &format!("scan {} {p} = {:?}", edge.count(), edge.0.left.map(|s| s.first)),
        );
        assert_eq!(edge.take_path(), Some((p, path)));

        let mut prior = end_edge();
        let mut peers: Path = std::array::from_fn(|l| prior.0.left[l].hash);
        let value = peers[0];
        peers[0] = empty_leaf();
        prior.resume_path(last - 1, value, peers).unwrap();
        emit(
            "ScanBefore",
            &format!(
                "scan {} {} = {:?}",
                prior.count(),
                last - 1,
                prior.0.left.map(|s| s.first)
            ),
        );
        prior.push(last, fresh, false).unwrap();
        peers[0] = fresh;
        assert_eq!(prior.root(), root);
        assert_eq!(prior.take_path(), Some((last - 1, Box::new(peers))));
    }

    pub(super) fn join_case() {
        let left = Subtree {
            hash: [8; 32],
            first: 1,
        };
        let right = Subtree {
            hash: [9; 32],
            first: 3,
        };
        let mut rows = vec![
            Opening {
                item: (),
                path: Box::new([[7; 32]; TREE_DEPTH])
            };
            5
        ];
        let parent = left.join(right, Tree::Coin, 2, &mut rows);
        let labels: Vec<_> = rows.iter().map(|r| uniform(&r.path[2])).collect();
        emit(
            "Join",
            &format!(
                "(keepStart 1 3, [0,1,2,3,4].map fun i => sibling 8 9 7 i 1 3) = ({},{labels:?})",
                parent.first
            ),
        );
    }

    fn emit(name: &str, term: &str) {
        println!(
            "theorem native{name} : {term} := by decide\n#print axioms Ghost.StreamPaths.native{name}\n"
        );
    }

    fn uniform(hash: &Hash) -> u8 {
        assert_eq!(hash, &[hash[0]; 32]);
        hash[0]
    }

    fn snapshots() {
        for (n, mask) in [(0, 0u32), (1, 1), (5, 21), (7, 0), (8, 255), (13, 4196)] {
            let mut inputs = vec![];
            let mut edge = Paths::new(Tree::Data);
            for p in 0..n {
                let keep = mask >> p & 1 == 1;
                let v = 201 + p as u8;
                inputs.push((v, keep));
                edge.push([v; 32], keep.then_some(p));
            }
            let got = edge.root();
            let (root, out) = edge.take_paths();
            assert_eq!(root, got);
            let rows: Vec<_> = out
                .iter()
                .map(|r| (r.item, r.path.iter().map(uniform).collect::<Vec<_>>()))
                .collect();
            emit(
                &format!("Snapshot{n}"),
                &format!("snapshot {inputs:?} = ({},{rows:?})", uniform(&root)),
            );
        }
    }

    pub(super) fn check() {
        println!("import StreamCases\n\nnamespace Ghost.StreamPaths\n");
        join_case();
        batches();
        snapshots();
        gates();
        for n in [
            1, 2, 3, 4, 5, 7, 8, 9, 13, 15, 16, 17, 31, 32, 33, 63, 64, 65, 129,
        ] {
            for p in 0..n {
                let markers = replay(n, p, p % 2 == 0);
                if matches!(
                    (n, p),
                    (1, 0) | (5, 3) | (5, 4) | (13, 7) | (13, 8) | (13, 12) | (32, 31) | (129, 17)
                ) {
                    emit(&format!("Scan{n}at{p}"), &format!("scan {n} {p} = {markers:?}"));
                }
            }
        }
        boundary();
        println!("end Ghost.StreamPaths");
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("join") {
        native::join_case();
    } else {
        native::check();
    }
}
