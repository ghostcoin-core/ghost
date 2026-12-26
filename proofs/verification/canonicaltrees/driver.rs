//! Synthetic public branch histories. Reuse the native journal, lookup,
//! marker and frontier implementations. No live chain or mining.
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, VecDeque, vec_deque},
    fmt,
    sync::OnceLock,
};

type Hash = [u8; 32];
type ChainParams = u8;
type HeaderError = &'static str;
const TAG_EMPTY_LEAF: &str = "empty";
const TAG_COIN_LOOKUP_LEAF: &str = "coin-lookup-leaf";
const TAG_COIN_LOOKUP_NODE: &str = "coin-lookup-node";
const TAG_DATA_LOOKUP_LEAF: &str = "data-lookup-leaf";
const TAG_DATA_LOOKUP_NODE: &str = "data-lookup-node";
const TAG_COIN_MARKER_SET_LEAF: &str = "coin-marker-leaf";
const TAG_COIN_MARKER_SET_NODE: &str = "coin-marker-node";
const TAG_BLOCK_LOOKUP_DIGEST: &str = "lookup-list";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment(Hash);
pub type Marker = Commitment;
impl Commitment {
    fn as_bytes(&self) -> &Hash {
        &self.0
    }
}
fn word(id: u8) -> Hash {
    [id; 32]
}

thread_local! {
    static CALLS: Cell<u64> = const { Cell::new(0) };
}
mod hash {
    use super::*;
    thread_local! {
        static LABELS:RefCell<BTreeMap<Vec<u8>, Hash>>=const {RefCell::new(BTreeMap::new())};
    }
    pub(super) fn k(tag: &str, fields: &[&[u8]]) -> Hash {
        let mut input = tag.as_bytes().to_vec();
        for bytes in fields {
            input.extend((bytes.len() as u64).to_be_bytes());
            input.extend(*bytes);
        }
        LABELS.with_borrow_mut(|map| {
            let mut result = word(250);
            result[..8].copy_from_slice(&(map.len() as u64).to_be_bytes());
            *map.entry(input).or_insert(result)
        })
    }
}
#[derive(Clone, Copy)]
enum Tree {
    Coin,
}
fn empty_leaf() -> Hash {
    hash::k("coin-empty", &[])
}
fn tree_node(_: Tree, level: u8, a: &Hash, b: &Hash) -> Hash {
    CALLS.set(CALLS.get() + 1);
    hash::k("coin-node", &[&[level], a, b])
}
pub mod lookup {
    use super::*;
    include!("index.rs");
}
use lookup::{
    BlockLookupList, CoinMarkerSet, CoinMarkerWitness, InsertError, LookupIndex, LookupTree, TREE_POSITIONS,
    WitnessError, verify_marker_absence, verify_marker_membership,
};

#[derive(Clone)]
struct Tail {
    network: Network,
    tip_height: u64,
    tip_hash: Hash,
    parent_hash: Option<Hash>,
    leaf_count: u64,
    headers: Vec<Vec<u8>>,
    hashes: Vec<Hash>,
    works: Vec<u128>,
}
#[derive(Clone)]
pub struct ProvenChain {
    tail: Tail,
}
include!("headers.rs");
mod seal {
    use super::*;
    pub(super) fn recovery_roots(header: &[u8]) -> Result<HeaderRoots, HeaderError> {
        if header.len() != 128 {
            return Err("missing roots");
        }
        let field = |n: usize| header[32 * n..32 * n + 32].try_into().unwrap();
        Ok(HeaderRoots {
            coin_tree_root: field(0),
            coin_lookup_root: field(1),
            coin_marker_root: field(2),
            lookup_digest: field(3),
        })
    }
}
include!("canonical.rs");

fn encode(roots: &HeaderRoots) -> Vec<u8> {
    [
        roots.coin_tree_root,
        roots.coin_lookup_root,
        roots.coin_marker_root,
        roots.lookup_digest,
    ]
    .concat()
}

fn padded_root(leaves: &[Hash]) -> Hash {
    let mut zero = empty_leaf();
    let mut row = leaves.to_vec();
    for level in 0..TREE_DEPTH as u8 {
        if row.len() % 2 == 1 {
            row.push(zero);
        }
        row = row
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| tree_node(Tree::Coin, level, &p[0], &p[1]))
            .collect();
        zero = tree_node(Tree::Coin, level, &zero, &zero);
    }
    row.first().copied().unwrap_or(zero)
}

#[derive(Default)]
struct Rows {
    tags: Vec<([u8; 16], u64)>,
    leaves: Vec<Hash>,
    markers: Vec<(Hash, Option<u64>)>,
}
impl Rows {
    fn append(&mut self, b: &CanonicalBlock) {
        self.tags.extend(b.list.coin_entries());
        self.leaves.extend(b.coin_leaves.iter().map(|v| v.0));
        self.markers
            .extend(b.list.coin_markers.iter().copied().zip(b.appended.iter().copied()));
    }
    fn roots(&self, digest: Hash) -> HeaderRoots {
        HeaderRoots {
            coin_tree_root: padded_root(&self.leaves),
            coin_lookup_root: LookupIndex::from_entries(LookupTree::Coin, self.tags.iter().copied())
                .unwrap()
                .root(),
            coin_marker_root: CoinMarkerSet::from_spends(self.markers.iter().copied()).unwrap().root(),
            lookup_digest: digest,
        }
    }
}
const OLD: &[u8] = &[1, 0, 22, 0, 13, 0];
fn id(height: usize, common: usize) -> u8 {
    u8::try_from(height + if height <= common { 60 } else { 140 }).unwrap()
}
fn body(height: usize, common: usize, start: u64, code: u8) -> CanonicalBlock {
    let mut list = BlockLookupList {
        coin_start: start,
        ..Default::default()
    };
    let mut coin_leaves = Vec::new();
    let mut appended = Vec::new();
    let count = match code {
        1..=9 | 20..=29 => 1,
        30..=39 => 2,
        _ => 0,
    };
    for i in 0..count {
        list.coin_tags.push([1 + code % 3; 16]);
        coin_leaves.push(Commitment(word(10 + code + i)));
    }
    if (10..40).contains(&code) {
        list.coin_markers.push(word(code % 10));
        appended.push((count > 0).then_some(start));
    }
    if code >= 40 {
        list.data_tags.push([code; 16]);
    }
    CanonicalBlock {
        height: height as u64,
        hash: word(id(height, common)),
        list,
        coin_leaves,
        appended,
    }
}
fn path(common: usize, codes: &[u8]) -> Vec<CanonicalBlock> {
    let mut start = 0;
    OLD[..common]
        .iter()
        .chain(codes)
        .enumerate()
        .map(|(i, code)| {
            let b = body(i + 1, common, start, *code);
            start += b.coin_leaves.len() as u64;
            b
        })
        .collect()
}
fn weight(code: u8) -> u128 {
    match code {
        255 => u128::MAX,
        n => n.into(),
    }
}

fn proof(blocks: &[CanonicalBlock], common: usize, score: u8, linked: usize) -> ProvenChain {
    let first = if linked == 0 { 0 } else { linked + 1 };
    let mut tail = Tail {
        network: Network {
            genesis: word(60),
            params: 1,
        },
        tip_height: blocks.len() as u64,
        tip_hash: word(id(blocks.len(), common)),
        parent_hash: (first > 0).then(|| word(id(linked, common))),
        leaf_count: blocks.len() as u64 + 1,
        headers: vec![],
        hashes: vec![],
        works: vec![],
    };
    let mut rows = Rows::default();
    for h in 0..=blocks.len() {
        if h > 0 {
            rows.append(&blocks[h - 1]);
        }
        if h >= first {
            let digest = if h == 0 {
                word(0)
            } else {
                blocks[h - 1].list.digest().unwrap()
            };
            tail.headers.push(encode(&rows.roots(digest)));
            tail.hashes.push(word(id(h, common)));
            tail.works.push(if h <= common { 1 } else { weight(score) });
        }
    }
    ProvenChain { tail }
}

fn defect(q: &mut ProvenChain, blocks: &mut Vec<CanonicalBlock>, edit: u8) {
    let header = q.tail.headers.last_mut().unwrap();
    let Some(b) = blocks.last_mut() else {
        if edit == 17 {
            blocks.push(body(1, 1, 0, 1));
        }
        return;
    };
    match edit {
        0 => {}
        1 => q.tail.network.params = 2,
        2 => b.hash = word(4),
        3 => header.clear(),
        4 => header[96..128].fill(5),
        5 => b.coin_leaves.push(Commitment(word(8))),
        6 => b.appended.push(None),
        7 => b.list.coin_start += 1,
        8 => {
            b.list.coin_tags.push([0; 16]);
            b.coin_leaves.push(Commitment(word(19)));
        }
        9 => {
            b.list.coin_markers.push(word(0));
            b.appended.push(None);
        }
        10 => {
            b.list.coin_markers.push(word(9));
            b.appended.push(Some(lookup::NO_POSITION));
        }
        11 => {
            b.list.coin_markers.extend([word(9), word(9)]);
            b.appended.extend([None, None]);
        }
        12 => header[0..32].fill(5),
        13 => header[32..64].fill(5),
        14 => header[64..96].fill(5),
        15 => b.height += 1,
        16 => {
            blocks.pop();
            return;
        }
        18 => q.tail.network.genesis = word(4),
        _ => unreachable!(),
    }
    if (7..=11).contains(&edit) {
        header[96..128].copy_from_slice(&b.list.digest().unwrap());
    }
}

fn inserted(e: InsertError) -> u64 {
    match e {
        InsertError::ZeroKey => 6,
        InsertError::PositionOutOfRange => 7,
        InsertError::Full => 8,
        InsertError::Duplicate => 9,
    }
}
fn report(result: Result<Followed, CanonicalError>) -> Vec<u64> {
    use CanonicalError as E;
    match result {
        Ok(Followed::Unchanged) => vec![0],
        Ok(Followed::Extended { connected }) => vec![1, connected],
        Ok(Followed::Reorganised {
            ancestor_height,
            disconnected,
            connected,
        }) => {
            let mut v = vec![2, ancestor_height, disconnected.len() as u64];
            v.extend(disconnected.iter().map(|d| u64::from(d[0])));
            v.push(connected);
            v
        }
        Ok(Followed::KeptHeavier { ancestor_height }) => vec![3, ancestor_height],
        Err(E::Network) => vec![4],
        Err(E::TooDeep { checkpoint_height }) => vec![5, checkpoint_height],
        Err(E::NoCommonHeader) => vec![6],
        Err(E::Blocks { from, to }) => vec![7, from, to],
        Err(E::BlockHash { height }) => vec![8, height, 1],
        Err(E::Roots { height }) => vec![8, height, 2],
        Err(E::LookupDigest { height }) => vec![8, height, 3],
        Err(E::Counts { height }) => vec![8, height, 4],
        Err(E::CoinStart { height }) => vec![8, height, 5],
        Err(E::Insert { height, error }) => vec![8, height, inserted(error)],
        Err(E::Root { height, root }) => vec![
            8,
            height,
            match root {
                TreeRoot::CoinTree => 10,
                TreeRoot::CoinLookup => 11,
                TreeRoot::CoinMarker => 12,
            },
        ],
    }
}

fn replayed(t: &CanonicalTrees, all: &[CanonicalBlock]) {
    let mut rows = Rows::default();
    for b in all {
        rows.append(b);
    }
    let roots = rows.roots(word(0));
    assert_eq!(t.coin_tree_root(), roots.coin_tree_root);
    assert_eq!(t.lookup_index().root(), roots.coin_lookup_root);
    assert_eq!(t.marker_set().root(), roots.coin_marker_root);
    assert_eq!(t.tip_height() as usize, all.len());
    assert_eq!(t.next_coin_position() as usize, rows.leaves.len());
    assert_eq!(t.lookup_index().len() as usize, rows.tags.len() + 1);
    assert_eq!(t.marker_set().len() as usize, rows.markers.len() + 1);
    for h in 0..=all.len() + 1 {
        let expected = if (h as u64) < t.checkpoint_height() || h > all.len() {
            None
        } else if h == 0 {
            Some(word(60))
        } else {
            Some(all[h - 1].hash)
        };
        assert_eq!(t.hash_at(h as u64), expected);
    }
    for i in 1..=9 {
        let value = word(i);
        let want = rows.markers.iter().find(|(k, _)| *k == value).map(|(_, v)| *v);
        match t.marker_status(&Commitment(value)) {
            MarkerStatus::Spent { appended, witness } => {
                assert_eq!(want, Some(appended));
                let found = verify_marker_membership(&roots.coin_marker_root, &witness.to_bytes(), &value).unwrap();
                assert_eq!(found.appended, appended);
            }
            MarkerStatus::Unspent { witness } => {
                assert_eq!(want, None);
                verify_marker_absence(&roots.coin_marker_root, &witness.to_bytes(), &value).unwrap();
            }
        }
    }
}

fn state(t: &CanonicalTrees) -> Vec<u64> {
    let mut out = vec![
        t.checkpoint_height(),
        t.checkpoint_hash[0].into(),
        t.tip_height(),
        t.tip_hash()[0].into(),
        t.window,
        t.blocks.len() as u64,
    ];
    for c in &t.blocks {
        let snap = c.before.as_ref().map_or([0, 0], |v| [v.index_len, v.marker_len]);
        out.push(c.block.hash[0].into());
        out.extend(snap);
    }
    out.extend([t.next_coin_position(), t.marker_set().len() - 1]);
    for i in 1..=9 {
        if let MarkerStatus::Spent { appended, .. } = t.marker_status(&Commitment(word(i))) {
            out.extend([u64::from(i), appended.map_or(0, |v| v + 1)]);
        }
    }
    out
}

fn follow_case(window: u64, common: usize, score: u8, linked: usize, edit: u8, codes: &[u8]) -> Vec<u64> {
    let origin = path(6, &[]);
    let mut t = CanonicalTrees::with_window(word(60), window);
    t.follow(&proof(&origin, 6, 1, 0), &origin).unwrap();
    let before = t.clone();
    let blocks = path(common, codes);
    let mut q = proof(&blocks, common, score, linked);
    let mut incoming = blocks[common..].to_vec();
    defect(&mut q, &mut incoming, edit);
    let result = t.follow(&q, &incoming);
    if matches!(result, Ok(Followed::Extended { .. } | Followed::Reorganised { .. })) {
        replayed(&t, &blocks);
    } else {
        assert_eq!(t, before);
        replayed(&t, &origin);
        if result.is_err() && edit > 0 {
            let mut retry = t.clone();
            let valid = proof(&blocks, common, score, linked);
            retry.follow(&valid, &blocks[common..]).unwrap();
            replayed(&retry, &blocks);
        }
    }
    let mut v = report(result);
    v.extend(state(&t));
    v
}

fn keep_case(h: usize, m: u8, edit: u8) -> Vec<u64> {
    let blocks = path(6, &[]);
    let mut q = proof(&blocks, 6, 1, if edit == 1 { h } else { 0 });
    let mut rows = Rows::default();
    for b in &blocks[..h] {
        rows.append(b);
    }
    let set = CoinMarkerSet::from_spends(rows.markers).unwrap();
    let key = word(m);
    let witness = set
        .membership_witness(&key)
        .or_else(|| set.absence_witness(&key))
        .unwrap();
    let mut answer = KeepUpAnswer {
        snapshot_height: h as u64,
        marker_witness: witness.to_bytes(),
        later_blocks: blocks[h..].iter().map(|b| b.list.clone()).collect(),
    };
    match edit {
        0 | 1 => {}
        2 => q.tail.headers[h].clear(),
        3 => {
            answer.later_blocks.pop();
        }
        4 => q.tail.headers[6].clear(),
        5 => q.tail.headers[6][96..].fill(5),
        6 => answer.marker_witness.clear(),
        7 => {
            q.tail.headers[6][96..].fill(5);
            answer.marker_witness.clear();
        }
        _ => unreachable!(),
    }
    let marker = Commitment(key);
    use KeepUpError as E;
    match check_keep_up(&marker, &q, &answer) {
        Ok(value) => {
            let mut out = match value.status {
                KeepUpStatus::Unspent => vec![0],
                KeepUpStatus::Spent(SpentAt::Snapshot { set_position, appended }) => {
                    vec![1, set_position, appended.map_or(0, |v| v + 1)]
                }
                KeepUpStatus::Spent(SpentAt::LaterBlock { height }) => vec![2, height],
            };
            out.extend([value.snapshot_height, value.tip_height, u64::from(value.tip_hash[0])]);
            let read = |p: &ProvenChain, marker: &Marker| u64::from(value.status_for(marker, p) == Some(value.status));
            out.extend([read(&q, &marker), read(&q, &Commitment(word(9)))]);
            let mut other = q.clone();
            other.tail.network.params = 2;
            out.push(read(&other, &marker));
            other = q.clone();
            other.tail.tip_hash = word(7);
            out.push(read(&other, &marker));
            other = q.clone();
            other.tail.tip_height = 7;
            out.push(read(&other, &marker));
            out
        }
        Err(E::SnapshotNotInTail { height }) => vec![3, height],
        Err(E::Roots { height }) => vec![4, height],
        Err(E::LaterBlocks { expected, got }) => vec![5, expected, got as u64],
        Err(E::LookupDigest { height }) => vec![6, height],
        Err(E::Witness(_)) => vec![7],
    }
}

// Independently materialize rows for selected prefix roots. At capacity,
// use a compressed frontier of equal left siblings, then roll to tree one.
fn prefixes() {
    let leaves: Vec<_> = (0..1031).map(|i| word(1 + (i % 151) as u8)).collect();
    let mut scan = CoinPrefixes::new(&leaves);
    for n in [0, 1, 2, 3, 8, 32, 33, 33, 1023, 1024, 1031] {
        assert_eq!(scan.root_at(n), Some(padded_root(&leaves[..n])));
        let saved = scan.frontier.clone();
        if n > 0 {
            assert_eq!(scan.root_at(n - 1), None);
        }
        assert_eq!(scan.root_at(1032), None);
        assert_eq!(scan.root_at(TREE_POSITIONS as usize + 1), None);
        assert_eq!(saved, scan.frontier);
    }
    let recent = padded_root(&leaves[..1024]);
    assert_eq!(
        CoinPrefixes::counts_for_roots(&leaves, &[padded_root(&leaves[..2]), recent]),
        [Some(2), Some(1024)]
    );
    assert_eq!(
        CoinPrefixes::counts_for_roots(&leaves, &[recent, word(99)]),
        [Some(1024), None]
    );
    assert_eq!(
        CoinPrefixes::counts_for_roots(&leaves, &[recent, recent]),
        [Some(1024); 2]
    );
    let mut edge = CoinFrontier {
        count: TREE_POSITIONS - 1,
        left: [word(31); TREE_DEPTH],
        ..CoinFrontier::new()
    };
    let mut value = word(2);
    edge.append(&value);
    for level in 0..TREE_DEPTH as u8 {
        value = tree_node(Tree::Coin, level, &word(31), &value);
    }
    assert_eq!(edge.root(), value);
    assert_eq!(edge.next_position(), TREE_POSITIONS);
    edge.append(&word(9));
    assert_eq!(edge.root(), padded_root(&[word(9)]));
    assert_eq!(edge.next_position(), TREE_POSITIONS + 1);
}

// Count the native coin-node calls during a full 64-block extension,
// independently charging for the carries of each single-leaf append.
fn root_work() {
    let initial = path(6, &[]);
    let mut start = CanonicalTrees::genesis(word(60));
    start.follow(&proof(&initial, 6, 1, 0), &initial).unwrap();
    for stride in [65, 16, 4, 1] {
        let codes: Vec<_> = (1..=64)
            .map(|i| match i {
                _ if i % stride == 0 => 1,
                2 => 14,
                3 => 40,
                _ => 0,
            })
            .collect();
        let all = path(6, &codes);
        let checked = proof(&all, 6, 1, 6);
        let mut t = start.clone();
        let incoming = &all[6..];
        let before = CALLS.get();
        t.follow(&checked, incoming).unwrap();
        let work = CALLS.get() - before;
        let reads = 1 + incoming[1..].iter().filter(|b| !b.coin_leaves.is_empty()).count() as u64;
        let carries: u64 = (start.next_coin_position()..t.next_coin_position())
            .map(|n| u64::from(n.trailing_ones()))
            .sum();
        assert_eq!(work, reads * TREE_DEPTH as u64 + carries);
    }
}

fn decisions() {
    println!("{TREE_DEPTH} {REORG_WINDOW} {} {}", TREE_POSITIONS, lookup::NO_POSITION);
    let mut t = CanonicalTrees::genesis(word(60));
    let blocks = path(6, &[]);
    println!("{:?}", report(t.follow(&proof(&blocks, 6, 1, 0), &blocks)));
    println!("{:?}", state(&t));
    let mut short = CanonicalTrees::with_window(word(60), 3);
    println!("{:?}", report(short.follow(&proof(&blocks, 6, 1, 0), &blocks)));
    println!("{:?}", state(&short));
    let tie = path(3, &[34, 0, 0]);
    println!("{:?}", report(t.follow(&proof(&tie, 3, 1, 0), &tie[3..])));
    println!("{:?}", keep_case(1, 2, 0));
    let mut frontier = CoinFrontier::new();
    frontier.append(&word(2));
    println!("{}", frontier.next_position());
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("decisions") {
        return decisions();
    }
    prefixes();
    root_work();
    let mut rows = Vec::new();
    let mut case = |w, a, s, l, e, b: &[u8]| {
        let v = follow_case(w, a, s, l, e, b);
        rows.push(format!("(followCase {w} {a} {s} {l} {e} {b:?}, {v:?})"));
    };
    case(64, 6, 1, 0, 0, &[]);
    case(64, 3, 1, 0, 0, &[]);
    case(3, 6, 1, 0, 17, &[]);
    case(0, 6, 1, 6, 0, &[0, 0, 14, 0, 2, 3, 40]);
    case(4, 6, 1, 1, 0, &[1, 1, 1, 1, 1]);
    case(4, 6, 1, 0, 0, &[0, 40, 0]);
    case(3, 3, 2, 3, 0, &[34, 0]);
    case(5, 5, 3, 0, 0, &[40]);
    case(8, 0, 4, 0, 0, &[34, 25, 0]);
    case(4, 2, 9, 1, 0, &[2]);
    case(6, 3, 2, 0, 0, &[0, 0, 0, 0]);
    case(2, 3, 2, 0, 0, &[0, 0, 0, 0]);
    case(2, 3, 2, 5, 0, &[0, 0, 0, 0]);
    case(3, 6, 2, 7, 0, &[0, 0]);
    case(6, 3, 1, 0, 0, &[1, 1]);
    case(6, 3, 1, 0, 0, &[1, 1, 1]);
    case(6, 3, 255, 0, 0, &[1, 1]);
    case(6, 3, 255, 0, 0, &[1]);
    for edit in (1..=16).chain([18]) {
        case(4, 3, 2, 0, edit, &[34, 0, 25, 0]);
    }
    for edit in 12..=14 {
        case(3, 6, 1, 6, edit, &[1, 14, 40]);
        case(3, 3, 2, 3, edit, &[0, 1, 25]);
    }
    case(5, 2, 3, 0, 11, &[0, 1, 26]);
    for (h, m) in [
        (0, 2),
        (0, 3),
        (1, 8),
        (2, 2),
        (3, 2),
        (4, 3),
        (5, 3),
        (6, 2),
        (6, 3),
        (6, 8),
        (4, 2),
    ] {
        rows.push(format!("(keepCase {h} {m} 0, {:?})", keep_case(h, m, 0)));
    }
    for edit in 1..=7 {
        rows.push(format!("(keepCase 3 2 {edit}, {:?})", keep_case(3, 2, edit)));
    }
    for edit in [4, 5, 6, 7] {
        rows.push(format!("(keepCase 1 3 {edit}, {:?})", keep_case(1, 3, edit)));
    }
    assert_eq!(rows.len(), 64);
    println!("import TreeFixtures\n\nnamespace Ghost.CanonicalTrees\n");
    for (i, block) in rows.chunks(4).enumerate() {
        println!(
            "theorem native{i} : ([\n  {}\n  ] : List (List Nat × List Nat)).all (fun pair => pair.1 == pair.2) = true := by decide\n",
            block.join(",\n  ")
        );
    }
    for i in 0..rows.len().div_ceil(4) {
        println!("#print axioms native{i}");
    }
    println!("\nend Ghost.CanonicalTrees");
}
