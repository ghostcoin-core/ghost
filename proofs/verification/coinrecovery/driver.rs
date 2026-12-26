// Synthetic public receipts. Authentication and decoding are observations.
// Code at the insertion points comes directly from the pinned client.
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt;

type Hash = [u8; 32];
type TypeTag = [u8; 2];
type ChainParams = u8;
type Salt = u8;
type Rule = u8;
const CHAIN_ID: u64 = 7;
const NOTE_BYTES: usize = 380;
const REVEAL_NOTE_BYTES: usize = 156;
const TAG_COIN_MARKER_SET_NODE: &str = "observed";
// DEPTH
// CAPACITY
// TAG
// TREE_POSITIONS
// NO_POSITION
// GLOBAL
// NETWORK
// ROOT_CHOICE
// ROOT_KIND

fn word(i: u8) -> Hash {
    [i; 32]
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Commitment(Hash);
type Marker = Commitment;

impl Commitment {
    fn as_bytes(&self) -> &Hash {
        &self.0
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Amount(u8);

impl Amount {
    fn wei(self) -> u128 {
        self.0.into()
    }

    fn to_bytes(self) -> Hash {
        let mut out = [0; 32];
        out[31] = self.0;
        out
    }
}

pub struct OwnedCoin {
    pub number: u64,
    pub amount: Amount,
    pub rule: Rule,
    pub salt: Salt,
    pub position: u32,
    pub path: [Hash; TREE_DEPTH],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteError {
    Unauthentic,
    Malformed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Capsule(u8);

impl Capsule {
    fn empty() -> Self {
        Self(0)
    }
}

struct NoteContents {
    type_tag: TypeTag,
    number: u64,
    amount: Amount,
    rule: Rule,
    salt: Salt,
}

struct Commit {
    commitment: Commitment,
    marker: Marker,
    salt: Salt,
}

pub struct PhantomKey;
pub struct NoteKey;

impl PhantomKey {
    fn note_key(&self) -> NoteKey {
        NoteKey
    }

    fn coin_commit_with_rule(&self, id: u64, _: Amount, _: Rule, salt: Salt) -> Commit {
        // Different leaves can be given a common observed marker.
        Commit {
            commitment: Commitment(word(id as u8)),
            marker: Commitment(word((id % 100) as u8)),
            salt,
        }
    }

    fn coin_commit_with_salt(&self, n: u64, amount: Amount, rule: Rule, salt: Salt) -> Result<Commit, ()> {
        if rule != 0 {
            return Err(());
        }
        Ok(self.coin_commit_with_rule(n, amount, rule, salt))
    }
}

fn decoded(bytes: &[u8]) -> NoteContents {
    NoteContents {
        type_tag: if bytes[0] == 3 { [2, 2] } else { COIN_V2 },
        number: bytes[1].into(),
        amount: Amount(bytes[2]),
        rule: bytes[3],
        salt: 1,
    }
}

fn decrypt_note_with_capsule(
    _: &NoteKey,
    chain: u64,
    _: &Commitment,
    note: &[u8; NOTE_BYTES],
) -> Result<(NoteContents, Capsule), NoteError> {
    match note[0] {
        0 | 4..=6 => Err(NoteError::Unauthentic),
        _ if chain != CHAIN_ID => Err(NoteError::Unauthentic),
        2 => Err(NoteError::Malformed),
        _ => Ok((decoded(note), Capsule(1))),
    }
}

fn decrypt_note_v2(
    _: &NoteKey,
    chain: u64,
    _: &Commitment,
    note: &[u8; REVEAL_NOTE_BYTES],
) -> Result<NoteContents, NoteError> {
    match note[0] {
        _ if chain != CHAIN_ID => Err(NoteError::Unauthentic),
        // If tried, a bad fallback order or padding check would change
        // the recorded outcome rather than silently agree with it.
        2 | 4 | 6 => Ok(decoded(note)),
        1 | 5 => Err(NoteError::Malformed),
        _ => Err(NoteError::Unauthentic),
    }
}

fn read<const N: usize>(src: &[u8]) -> [u8; N] {
    src.try_into().unwrap()
}

// UNPAD
// LEAF_TYPES
// RECORDS
// OPEN

#[derive(Clone, Copy)]
enum Tree {
    Coin,
}

fn empty_leaf() -> Hash {
    word(0)
}

thread_local! {
    static NODES: RefCell<BTreeMap<(u8, Hash, Hash), Hash>> = const { RefCell::new(BTreeMap::new()) };
}

// Equal observed triples get equal tokens. No digest is implemented.
fn tree_node(_: Tree, level: u8, a: &Hash, b: &Hash) -> Hash {
    NODES.with_borrow_mut(|map| {
        let mut value = [255; 32];
        value[..8].copy_from_slice(&(map.len() as u64).to_be_bytes());
        *map.entry((level, *a, *b)).or_insert(value)
    })
}

mod paths {
    use super::*;
    // PATHS

    // A compressed frontier for 2^32 - 1 equal, nonempty leaves.
    pub(super) fn near_full() -> Paths<usize> {
        let mut p = Paths::new(Tree::Coin);
        p.count = MAX_TREE_LEAVES - 1;
        let mut root = word(7);
        for level in 0..TREE_DEPTH {
            p.left[level].hash = root;
            root = tree_node(Tree::Coin, level as u8, &root, &root);
        }
        p
    }
}

use paths::{Opening, Paths};

#[derive(Clone, Debug)]
struct MerkleCache;

impl MerkleCache {
    fn new(_: &str) -> Self {
        Self
    }
    fn changed(&mut self, _: usize, _: usize) {}
}

// INSERT_ERROR
// MARKER_LEAF
// MARKERS

impl CoinMarkerSet {
    // Check the complete sorted successor relation and position map
    // before returning a fixture token for the ordered spends.
    fn root(&self) -> Hash {
        assert_eq!(self.leaves.len(), self.positions.len());
        let mut token = [0; 32];
        token[0] = self.leaves.len().try_into().unwrap();
        for (i, leaf) in self.leaves.iter().enumerate() {
            assert_eq!(self.positions.get(&leaf.value), Some(&i));
            let next = self
                .positions
                .range((std::ops::Bound::Excluded(leaf.value), std::ops::Bound::Unbounded))
                .next();
            let wanted = next.map(|(v, n)| (*v, *n as u64)).unwrap_or((word(0), 0));
            assert_eq!((leaf.next_value, leaf.next_index), wanted);
            if i != 0 {
                token[i * 2 - 1] = leaf.value[0];
                token[i * 2] = u8::try_from(leaf.appended.unwrap()).unwrap();
            }
        }
        token
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiptError {
    Header(()),
    RootMismatch,
    RecordSequence { tree_index: u32, position: u32 },
}

#[derive(Clone)]
pub struct ProvenChain {
    network: Network,
    height: u64,
    hash: Hash,
    known: BTreeMap<u64, Hash>,
    genesis: Option<Roots>,
}

impl ProvenChain {
    fn network(&self) -> Network {
        self.network
    }

    // TIP
    fn tip_hash(&self) -> Hash {
        self.hash
    }
    fn tip_height(&self) -> u64 {
        self.height
    }
    fn hash_at(&self, height: u64) -> Option<Hash> {
        self.known.get(&height).copied()
    }
    fn expected_genesis_hash(&self) -> Hash {
        self.network.genesis
    }
    fn recovery_roots_at(&self, height: u64) -> Option<Roots> {
        assert_eq!(height, 0);
        self.genesis
    }
}

#[derive(Clone, Copy)]
struct Roots {
    coin_tree_root: Hash,
    coin_marker_root: Hash,
}

mod seal {
    use super::*;
    pub(super) struct Link {
        pub(super) number: u64,
        pub(super) hash: Hash,
        pub(super) parent_hash: Hash,
    }

    pub(super) fn receipt_header(header: &[u8]) -> Result<(Link, Hash), ()> {
        if header[3] == 1 {
            return Err(());
        }
        Ok((
            Link {
                number: header[0].into(),
                hash: word(header[1]),
                parent_hash: word(header[2]),
            },
            read(&header[4..36]),
        ))
    }

    pub(super) fn recovery_roots(header: &[u8]) -> Result<Roots, ()> {
        if header[3] == 2 {
            return Err(());
        }
        Ok(Roots {
            coin_tree_root: read(&header[36..68]),
            coin_marker_root: read(&header[68..100]),
        })
    }
}

mod history {
    use super::*;
    // HISTORY

    pub(super) fn near_full() -> Sequence {
        Sequence {
            next: Some((0, u32::MAX)),
            last_height: 1,
        }
    }
}
use history::{Boundary, Sequence, visit_blocks};

// ERROR
// SCAN

// Fields: read outcome, opened number, amount, rule, public leaf, salt
// (zero for a reveal), commit value, spent marker, position offset.
const FACTS: [[u8; 9]; 24] = [
    [0, 2, 0, 0, 2, 1, 0, 0, 0],
    [1, 7, 30, 0, 7, 1, 30, 0, 0],
    [1, 7, 30, 0, 7, 1, 30, 0, 0],
    [1, 107, 15, 0, 107, 1, 15, 0, 0],
    [1, 8, 20, 0, 8, 0, 0, 7, 0],
    [1, 9, 0, 0, 9, 0, 0, 8, 0],
    [0, 35, 0, 0, 35, 0, 0, 9, 0],
    [1, 21, 3, 0, 21, 1, 4, 0, 0],
    [0, 22, 0, 0, 22, 1, 7, 0, 0],
    [2, 24, 0, 0, 24, 1, 1, 0, 0],
    [3, 25, 0, 0, 25, 1, 1, 0, 0],
    [1, 26, 7, 0, 26, 2, 7, 0, 0],
    [1, 27, 2, 0, 90, 1, 2, 0, 0],
    [4, 12, 6, 0, 12, 0, 0, 23, 0],
    [4, 13, 6, 1, 13, 0, 0, 24, 0],
    [5, 14, 6, 0, 14, 0, 0, 25, 0],
    [1, 4, 9, 0, 4, 1, 9, 0, 0],
    [6, 15, 6, 0, 15, 0, 0, 26, 0],
    [1, 7, 30, 0, 7, 1, 30, 0, 1],
    [1, 7, 30, 0, 0, 1, 30, 0, 0],
    [0, 20, 0, 0, 20, 0, 0, 0, 0],
    [0, 29, 0, 0, 29, 0, 0, 7, 0],
    [1, 18, 8, 1, 18, 1, 8, 0, 0],
    [1, 19, 1, 0, 19, 0, 0, 4, 0],
];

fn record(code: u8, position: u8) -> CoinRecord {
    let [how, id, amount, rule, leaf, salt, value, marker, offset] = FACTS[code as usize];
    let mut note = [0; NOTE_BYTES];
    note[..4].copy_from_slice(&[how, id, amount, rule]);
    if how == 6 {
        note[REVEAL_NOTE_BYTES] = 1;
    }
    let item = AppendedLeaf {
        tree_index: 0,
        position: (position + offset).into(),
        leaf: Commitment(word(leaf)),
        note,
        salt: (salt != 0).then_some(salt),
    };
    if salt != 0 {
        CoinRecord::Commit {
            appended: item,
            v: Amount(value).to_bytes(),
        }
    } else {
        CoinRecord::Reveal {
            remainder: item,
            marker: Commitment(word(marker)),
            recipient: [0; 20],
            out: word(0),
        }
    }
}

fn receipt_token<R: AsRef<[u8]>>(receipts: &[R]) -> Hash {
    let mut root = [0; 32];
    root[0] = receipts.len().try_into().unwrap();
    for (i, r) in receipts.iter().enumerate() {
        root[1 + 2 * i..3 + 2 * i].copy_from_slice(r.as_ref());
    }
    root
}

fn check_block_receipts<R: AsRef<[u8]>>(receipts: &[R], root: &Hash) -> Result<CheckedBlock, ReceiptError> {
    if receipt_token(receipts) != *root {
        return Err(ReceiptError::RootMismatch);
    }
    let records = receipts.iter().map(|r| record(r.as_ref()[0], r.as_ref()[1])).collect();
    Ok(CheckedBlock { records })
}

type Block = (Vec<u8>, Vec<Vec<u8>>);

// Compute the fixture tree independently by whole layers.
fn tree_root(leaves: &[Hash]) -> Hash {
    let mut row = leaves.to_vec();
    let mut zero = empty_leaf();
    for level in 0..TREE_DEPTH {
        row = row
            .chunks(2)
            .map(|c| tree_node(Tree::Coin, level as u8, &c[0], c.get(1).unwrap_or(&zero)))
            .collect();
        zero = tree_node(Tree::Coin, level as u8, &zero, &zero);
    }
    row.first().copied().unwrap_or(zero)
}

const GENESIS: u8 = 200;

fn chain(groups: &[&[u8]], fork: Option<usize>, at: usize, fault: u8) -> (ProvenChain, Vec<Block>) {
    let mut rows = Vec::new();
    let mut known = BTreeMap::from([(0, word(GENESIS))]);
    let mut leaves = Vec::new();
    let mut parent = GENESIS;
    let mut markers = [0; 32];
    markers[0] = 1;
    let mut genesis = Some(Roots {
        coin_tree_root: tree_root(&[]),
        coin_marker_root: markers,
    });
    for (i, codes) in groups.iter().enumerate() {
        let h = i + 1;
        let hash = h as u8 + if fork.is_some_and(|base| h > base) { 60 } else { 10 };
        let mut receipts = Vec::new();
        for &c in *codes {
            let p = u8::try_from(leaves.len()).unwrap();
            receipts.push(vec![c, p]);
            let row = FACTS[c as usize];
            leaves.push(word(row[4]));
            if row[5] == 0 {
                let j = 2 * markers[0] as usize;
                markers[j - 1] = row[7];
                markers[j] = p;
                markers[0] += 1;
            }
        }
        let mut header = vec![h as u8, hash, parent, 0];
        header.extend(receipt_token(&receipts));
        header.extend(tree_root(&leaves));
        header.extend(markers);
        known.insert(h as u64, word(hash));
        if at == h {
            match fault {
                1 | 2 => header[3] = fault,
                3 => header[4] ^= 1,
                4 => header[36] ^= 1,
                5 => header[68] ^= 1,
                6 => header[2] ^= 1,
                7 => header[0] += 1,
                8 => {
                    known.insert(h as u64, word(222));
                }
                18 => {
                    known.remove(&(h as u64));
                }
                19 => {
                    header[36] ^= 1;
                    header[68] ^= 1;
                }
                _ => {}
            }
        }
        parent = hash;
        rows.push((header, receipts));
    }
    let height = rows.len() as u64;
    match fault {
        9 => {
            rows.pop().unwrap();
        }
        10 => rows.push(rows.last().unwrap().clone()),
        11 => {
            parent = 207;
            known.remove(&height);
        }
        13 => genesis.as_mut().unwrap().coin_tree_root = word(42),
        14 => genesis.as_mut().unwrap().coin_marker_root = word(42),
        15 => genesis = None,
        _ => {}
    }
    let network = Network {
        genesis: word(GENESIS),
        params: if fault == 12 { 2 } else { 1 },
    };
    (
        ProvenChain {
            network,
            height,
            hash: word(parent),
            known,
            genesis,
        },
        rows,
    )
}

fn error(e: CoinHistoryError) -> (u64, u64) {
    use CoinHistoryError::*;
    match e {
        Chain { height } => (1, height),
        Block { height, source } => match source {
            ReceiptError::Header(_) => (2, height),
            ReceiptError::RootMismatch => (3, height),
            ReceiptError::RecordSequence { .. } => (4, height),
        },
        Leaf { height } => (5, height),
        Marker { height, source } => match source {
            InsertError::ZeroKey => (6, height),
            InsertError::Duplicate => (7, height),
            _ => unreachable!(),
        },
        Root {
            height,
            tree: TreeRoot::CoinTree,
        } => (8, height),
        Root {
            height,
            tree: TreeRoot::CoinMarker,
        } => (9, height),
        ConflictingMarker => (10, 0),
        WrongContext => (11, 0),
        _ => unreachable!(),
    }
}

fn report(result: Result<CoinHistory, CoinHistoryError>, chain: &ProvenChain, count: usize) -> Vec<u64> {
    let mut out = vec![count as u64];
    let history = match result {
        Err(e) => {
            let (kind, h) = error(e);
            out.extend([kind, h]);
            return out;
        }
        Ok(h) => h,
    };
    out.extend([0, history.coins().len() as u64]);
    for c in history.coins() {
        let (code, anchor) = match c.status_at(chain, CHAIN_ID).unwrap() {
            CoinStatus::Spent => (1, 0),
            CoinStatus::Empty => (2, 0),
            CoinStatus::Waiting => (3, 0),
            CoinStatus::Settled(block) => (4, block.height),
        };
        let coin = c.coin();
        let owned = c.owned_at(chain, CHAIN_ID).unwrap();
        if let Some((root, value)) = &owned {
            let mut current = *coin.commitment.as_bytes();
            for (level, sib) in value.path.iter().enumerate() {
                current = if value.position >> level & 1 == 0 {
                    tree_node(Tree::Coin, level as u8, &current, sib)
                } else {
                    tree_node(Tree::Coin, level as u8, sib, &current)
                };
            }
            assert_eq!(current, root.root);
            assert_eq!(value.number, coin.number);
            assert_eq!(value.position, coin.position);
            assert!(value.amount == coin.amount && value.rule == coin.rule && value.salt == coin.salt);
        }
        assert_eq!(owned.is_some(), code == 4);
        assert_eq!(c.path.is_some(), code == 4);
        let mut foreign = chain.clone();
        foreign.network.params += 1;
        assert_eq!(c.status_at(&foreign, CHAIN_ID), Err(CoinHistoryError::WrongContext));
        assert!(matches!(
            c.owned_at(&foreign, CHAIN_ID),
            Err(CoinHistoryError::WrongContext)
        ));
        assert!(matches!(
            c.owned_at(chain, CHAIN_ID + 1),
            Err(CoinHistoryError::WrongContext)
        ));
        out.extend([
            coin.number,
            coin.position.into(),
            coin.amount.wei() as u64,
            c.block().height,
            coin.marker.as_bytes()[0].into(),
            code,
            anchor,
            u64::from(owned.is_some()),
        ]);
    }
    out.push(history.discarded().len() as u64);
    for (tree, discard) in history.discarded() {
        let reason = match discard.reason {
            DiscardReason::Malformed(_) => 1,
            DiscardReason::NotACoin => 2,
            DiscardReason::LeafMismatch => 3,
        };
        out.extend([u64::from(*tree), u64::from(discard.position), reason]);
    }
    out
}

// A different chain identifier changes only the fixture's private
// observations. The client still requests the same number of blocks.
fn unrelated(out: &[u64], other: Result<CoinHistory, CoinHistoryError>, count: usize) {
    assert_eq!(out[0], count as u64);
    if out[1] == 0 || out[1] == 10 {
        let empty = other.unwrap();
        assert!(empty.coins().is_empty() && empty.discarded().is_empty());
    } else {
        let Err(e) = other else {
            panic!("public error disappeared")
        };
        assert_eq!(error(e), (out[1], out[2]));
    }
}

fn full(groups: &[&[u8]], at: usize, fault: u8) -> Vec<u64> {
    let (chain, blocks) = chain(groups, None, at, fault);
    let count = Cell::new(0);
    let result = chain.restore_coins_from_receipts(
        &PhantomKey,
        CHAIN_ID,
        blocks
            .iter()
            .inspect(|_| count.set(count.get() + 1))
            .map(|(h, r)| (h, r)),
    );
    let read = report(result, &chain, count.get());
    let n = Cell::new(0);
    let other = chain.restore_coins_from_receipts(
        &PhantomKey,
        CHAIN_ID + 1,
        blocks.iter().inspect(|_| n.set(n.get() + 1)).map(|(h, r)| (h, r)),
    );
    unrelated(&read, other, n.get());
    let session = chain.begin_coin_recovery(&PhantomKey, CHAIN_ID, blocks);
    let next = report(
        session.map(|(session, history)| {
            assert_eq!(session.first_height(), chain.height.saturating_sub(2) + 1);
            session.markers.root();
            history
        }),
        &chain,
        count.get(),
    );
    assert_eq!(read, next);
    read
}

fn saved(session: &CoinRecovery) -> Vec<u64> {
    let scan = &session.prefix;
    let (_, pending) = scan.paths.clone().take_paths();
    session.markers.root();
    let mut out = vec![
        session.first_height(),
        session.markers.len(),
        scan.paths.count(),
        scan.result.coins.len() as u64,
        scan.result.discarded.len() as u64,
        pending.len() as u64,
    ];
    for leaf in &session.markers.leaves()[1..] {
        out.extend([leaf.value[0] as u64, leaf.appended.unwrap()]);
    }
    out
}

const START: &[&[u8]] = &[&[1, 9], &[4, 16], &[5], &[]];

fn refresh(suffix: &[&[u8]], at: usize, fault: u8) -> (Vec<u64>, Vec<u64>) {
    let (original, first) = chain(START, None, 0, 0);
    let (mut alternate, _) = original
        .begin_coin_recovery(&PhantomKey, CHAIN_ID + 1, first.iter().map(|(h, r)| (h, r)))
        .unwrap();
    let (mut session, old) = original.begin_coin_recovery(&PhantomKey, CHAIN_ID, first).unwrap();
    let saved_before = saved(&session);
    let markers_before = session.markers.leaves().to_vec();
    let root_before = session.prefix.paths.clone().root();
    let groups = [&START[..2], suffix].concat();
    let (next, blocks) = chain(&groups, Some(2), at, fault);
    let count = Cell::new(0);
    let result = session.refresh(
        &next,
        blocks
            .iter()
            .skip(2)
            .inspect(|_| count.set(count.get() + 1))
            .map(|(h, r)| (h, r)),
    );
    for coin in old.coins() {
        assert_eq!(coin.status_at(&next, CHAIN_ID), Err(CoinHistoryError::WrongContext));
    }
    let failed = result.is_err();
    let outcome = report(result, &next, count.get());
    let n = Cell::new(0);
    let other = alternate.refresh(
        &next,
        blocks
            .iter()
            .skip(2)
            .inspect(|_| n.set(n.get() + 1))
            .map(|(h, r)| (h, r)),
    );
    unrelated(&outcome, other, n.get());
    let snapshot = saved(&session);
    if failed {
        assert_eq!(snapshot, saved_before);
        assert_eq!(session.markers.leaves(), markers_before);
        assert_eq!(session.prefix.paths.clone().root(), root_before);
    } else {
        let full = next.restore_coins_from_receipts(&PhantomKey, CHAIN_ID, blocks);
        assert_eq!(outcome, report(full, &next, count.get()));
    }
    // Follow every trial by a valid update from the retained prefix.
    // This consumes markers that may already have appeared in failed work.
    let mut retry = if failed {
        START[..2].to_vec()
    } else {
        groups[..groups.len() - 2].to_vec()
    };
    if failed {
        retry.extend_from_slice(&[&[5][..], &[6][..], &[23][..]]);
    }
    retry.extend_from_slice(&[&[][..], &[][..]]);
    let (latest, new_blocks) = chain(&retry, Some(2), 0, 0);
    let kept = session.first_height() as usize - 1;
    let update = session.refresh(&latest, new_blocks.iter().skip(kept).map(|(h, r)| (h, r)));
    let replay = latest.restore_coins_from_receipts(&PhantomKey, CHAIN_ID, new_blocks);
    assert!(update.is_ok() && replay.is_ok());
    assert_eq!(report(update, &latest, 0), report(replay, &latest, 0));
    session.markers.root();
    (outcome, snapshot)
}

fn histories() {
    println!("def facts : List (List Nat) := {FACTS:?}");
    println!("def scans : List (List (List Nat) × Nat × Nat × List Nat) := [");
    let write = |groups: &[&[u8]], at: usize, fault: u8| {
        let out = full(groups, at, fault);
        println!("({groups:?},{at},{fault},{out:?}),");
    };
    for fault in [0, 13, 14, 15] {
        write(&[], 0, fault);
    }
    for code in 0..FACTS.len() as u8 {
        write(&[&[code], &[], &[]], 0, 0);
    }
    for empty in 0..=3 {
        let mut rows = vec![&[1][..]];
        rows.resize(empty + 1, &[]);
        write(&rows, 0, 0);
    }
    write(START, 0, 0);
    write(&[&[1, 2, 8], &[7, 9, 10, 11, 12], &[4], &[5], &[6]], 0, 0);
    write(&[&[1, 3], &[], &[4], &[5]], 0, 0);
    write(&[&[1, 3], &[], &[4], &[5]], 4, 5);
    write(&[&[4], &[21], &[]], 0, 0);
    write(&[&[9, 10, 11, 12, 13], &[14, 15, 17, 22], &[]], 0, 0);
    for fault in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19] {
        write(START, 3, fault);
    }
    println!("]");
    println!("def refreshes : List (List (List Nat) × Nat × Nat × List Nat × List Nat) := [");
    let next = |groups: &[&[u8]], at, fault| {
        let (out, saved) = refresh(groups, at, fault);
        println!("({groups:?},{at},{fault},{out:?},{saved:?}),");
    };
    for fault in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19] {
        next(&[&[5], &[6], &[23], &[]], 5, fault);
    }
    next(&[], 0, 0);
    next(&[&[]], 0, 0);
    next(&[&[], &[]], 0, 0);
    next(&[&[], &[]], 2, 8);
    next(&[&[23], &[]], 0, 0);
    next(&[&[9, 11, 17], &[], &[]], 0, 0);
    next(&[&[2, 22], &[23], &[], &[]], 0, 0);
    next(&[&[5], &[3], &[], &[]], 0, 0);
    next(&[&[5], &[4], &[], &[]], 0, 0);
    next(&[&[5], &[18], &[], &[]], 0, 0);
    println!("]");
}

// Exercise a real final append and the first entry in the next tree.
// No iteration over the compressed prefix is required.
fn rollover() {
    let (chosen, _) = chain(&[&[][..]; 6], None, 0, 0);
    let mut scan = Scan::new(&chosen, &PhantomKey, CHAIN_ID);
    scan.paths = paths::near_full();
    scan.sequence = history::near_full();
    let mut markers = CoinMarkerSet::new();
    let mut root = word(7);
    for level in 0..TREE_DEPTH {
        root = tree_node(Tree::Coin, level as u8, &root, &root);
    }
    let final_root = HeaderRoot { height: 2, root };
    let mut last = record(1, 0);
    let CoinRecord::Commit { appended, .. } = &mut last else {
        unreachable!()
    };
    appended.position = u32::MAX;
    scan.append(final_root, &last, &NoteKey, &mut markers).unwrap();
    scan.check_block(final_root, &markers, markers.root()).unwrap();
    let mut first = record(16, 0);
    let CoinRecord::Commit { appended, .. } = &mut first else {
        unreachable!()
    };
    appended.tree_index = 1;
    let early = scan.append(final_root, &first, &NoteKey, &mut markers).unwrap_err();
    assert_eq!(error(early), (4, 2));
    let next = HeaderRoot {
        height: 3,
        root: tree_root(&[word(4)]),
    };
    scan.append(next, &first, &NoteKey, &mut markers).unwrap();
    scan.check_block(next, &markers, markers.root()).unwrap();
    assert!(scan.earlier == [final_root]);
    let settled = HeaderRoot { height: 4, ..next };
    scan.check_block(settled, &markers, markers.root()).unwrap();
    scan.settled = Some(settled);
    scan.freeze_paths();
    let out = report(scan.finish(&markers), &chosen, 0);
    println!("def rollover : List Nat := {out:?}");
    assert_eq!(global_position(255, u32::MAX - 1), Some(NO_POSITION - 1));
    assert_eq!(global_position(255, u32::MAX), None);
    assert_eq!(global_position(256, 0), None);
}

// Every permutation of five marker keys, cut back at every prefix.
fn marker_trials() {
    for mut n in 0..120 {
        let mut remaining = vec![1, 2, 3, 4, 5];
        let mut spends = Vec::new();
        for i in (1..=5).rev() {
            let key = remaining.remove(n % i);
            n /= i;
            spends.push((word(key), Some(5 - i as u64)));
        }
        for keep in 0..=5 {
            let mut set = CoinMarkerSet::from_spends(spends.iter().copied()).unwrap();
            set.root();
            set.rewind(keep as u64 + 1);
            let expected = CoinMarkerSet::from_spends(spends[..keep].iter().copied()).unwrap();
            assert_eq!(set.leaves(), expected.leaves());
            assert_eq!(set.root(), expected.root());
        }
    }
}

// A zero in an optional input column denotes no candidate.
fn choices() {
    println!("def choices : List (List Nat) := [");
    for tip in [0, 1, 2, 3, 4, 6] {
        let leaf = HeaderRoot {
            height: 2,
            root: word(8),
        };
        for current in [0, 2, 4] {
            let open = (current != 0).then_some(HeaderRoot {
                height: current,
                root: word(9),
            });
            for closed in [0, 1, 2, 5] {
                let prior = (closed != 0).then_some(HeaderRoot {
                    height: closed,
                    root: word(10),
                });
                let kind = match choose_tree_state(open.as_slice(), tip, &leaf, prior.as_ref()) {
                    TreeStateChoice::Wait => 0,
                    TreeStateChoice::Settled(a) => {
                        assert!(Some(a) == open);
                        1
                    }
                    TreeStateChoice::FinalRoot(a) => {
                        assert!(Some(a) == prior);
                        2
                    }
                };
                println!("[{tip},{current},{closed},{kind}],");
            }
        }
    }
    println!("]");
}

fn main() {
    println!("namespace Ghost.CoinRecovery.Observed");
    histories();
    rollover();
    marker_trials();
    choices();
    println!("end Ghost.CoinRecovery.Observed");
}
