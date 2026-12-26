//! Offline, synthetic receipt histories. Include the unmodified recovery
//! routines. Interned labels stand for digest and proof observations.
extern crate self as ghost_proofs;

use std::{cell::RefCell, collections::BTreeMap, fmt};

type Hash = [u8; 32];
type TypeTag = [u8; 2];
type ChainParams = u8;
type HeaderError = &'static str;
type Block = (Vec<u8>, Vec<Vec<u8>>);

include!("api.rs");

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Commitment(Hash);
pub type Marker = Commitment;
impl Commitment {
    fn from_bytes(bytes: Hash) -> Self {
        Self(bytes)
    }
    fn as_bytes(&self) -> &Hash {
        &self.0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Salt([u8; SALT_BYTES]);
impl Salt {
    fn from_bytes(bytes: [u8; SALT_BYTES]) -> Self {
        Self(bytes)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DataPurpose {
    Reveal,
    Revoke,
}
fn purpose(code: DataPurpose) -> u64 {
    match code {
        DataPurpose::Reveal => 1,
        DataPurpose::Revoke => 2,
    }
}

fn word(id: u8) -> Hash {
    [id; 32]
}

#[derive(Clone)]
pub struct DataCommit {
    commitment: Commitment,
    marker: Marker,
    content_fingerprint: u8,
}
pub struct Content(Vec<u8>);
impl Content {
    fn len(&self) -> usize {
        self.0.len()
    }
    fn fingerprint(&self) -> u8 {
        self.0[0]
    }
}

pub struct PhantomKey;
pub struct NoteKey;
impl PhantomKey {
    fn note_key(&self) -> NoteKey {
        NoteKey
    }
    fn data_commit_from_fingerprint(&self, fingerprint: u8, _: Salt) -> DataCommit {
        DataCommit {
            commitment: Commitment(word(fingerprint)),
            marker: Commitment(word(if fingerprint == 17 { 0 } else { fingerprint })),
            content_fingerprint: fingerprint,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NoteError {
    Unauthentic,
    Bad,
}
impl fmt::Display for NoteError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{self:?}")
    }
}
struct Amount;
impl Amount {
    fn wei(&self) -> u64 {
        0
    }
}
struct Note {
    type_tag: TypeTag,
    number: u64,
    amount: Amount,
    rule: Vec<u8>,
    content_length: u64,
    content_fingerprint: u8,
    salt: Salt,
}

fn decrypt_note(_: &NoteKey, id: u64, _: &Commitment, bytes: &[u8; NOTE_BYTES]) -> Result<Note, NoteError> {
    assert_eq!(id, 7);
    let code = bytes[0];
    if code == 10 {
        return Err(NoteError::Unauthentic);
    }
    if code == 11 {
        return Err(NoteError::Bad);
    }
    Ok(Note {
        type_tag: DATA_V2,
        number: u64::from(code == 12),
        amount: Amount,
        rule: vec![],
        content_length: bytes[2].into(),
        content_fingerprint: bytes[1],
        salt: Salt([if code == 13 { 9 } else { 8 }; SALT_BYTES]),
    })
}

#[derive(Clone, Copy)]
enum Tree {
    Data,
}
fn empty_leaf() -> Hash {
    word(0)
}

thread_local! {
    static LABELS: RefCell<BTreeMap<Vec<u8>, Hash>> = const { RefCell::new(BTreeMap::new()) };
}
fn token(input: Vec<u8>) -> Hash {
    LABELS.with_borrow_mut(|map| {
        let mut label = word(250);
        label[..8].copy_from_slice(&(map.len() as u64).to_be_bytes());
        *map.entry(input).or_insert(label)
    })
}
fn tree_node(_: Tree, level: u8, a: &Hash, b: &Hash) -> Hash {
    token([&[1, level][..], a, b].concat())
}
fn k(tag: &str, _: &[&[u8]]) -> Hash {
    match tag {
        "ghost/data-commit-receipt/v1" => word(81),
        "ghost/data-reveal-receipt/v1" => word(82),
        _ => unreachable!(),
    }
}
fn receipts_root<R: AsRef<[u8]>>(receipts: &[R]) -> Hash {
    let mut bytes = vec![2];
    for receipt in receipts {
        let item = receipt.as_ref();
        bytes.extend((item.len() as u64).to_be_bytes());
        bytes.extend(item);
    }
    token(bytes)
}

fn marker_set_leaf(value: &Hash, next: &Hash, at: &[u8; 5]) -> Hash {
    assert_eq!(at[..4], [0; 4]);
    let mut data = [0; 32];
    data[..3].copy_from_slice(&[value[0], next[0], at[4]]);
    data
}
fn marker_root(markers: &[u8]) -> Hash {
    let mut result = [0; 32];
    result[0] = markers.len() as u8;
    result[1..=markers.len()].copy_from_slice(markers);
    result
}
pub struct AbsenceWitness {
    pub low_value: Hash,
    pub low_next_value: Hash,
    pub low_next_index: [u8; 5],
    pub position: u64,
    pub siblings: [Hash; 40],
}

mod lookup {
    use super::*;
    include!("marker_api.rs");
    const TAG_DATA_MARKER_SET_NODE: &str = "observed";
    struct MerkleCache;
    impl MerkleCache {
        fn new(_: &str) -> Self {
            Self
        }
        fn changed(&mut self, _: usize, _: usize) {}
        fn subtree(&self, depth: usize, start: usize, leaf: &impl Fn(usize) -> Option<Hash>) -> Hash {
            assert_eq!((depth, start), (40, 0));
            let leaves: Vec<_> = (0..).map_while(leaf).collect();
            assert_eq!(leaves[0][0], 0);
            let mut order: Vec<_> = (0..leaves.len()).collect();
            order.sort_by_key(|&i| leaves[i][0]);
            order.push(0);
            for pair in order.windows(2) {
                let [i, j] = [pair[0], pair[1]];
                assert_eq!(leaves[i][1..3], [leaves[j][0], j as u8]);
            }
            marker_root(&leaves[1..].iter().map(|leaf| leaf[0]).collect::<Vec<_>>())
        }
        fn siblings(&self, _: usize, _: impl Fn(usize) -> Option<Hash>) -> [Hash; 40] {
            [[0; 32]; 40]
        }
    }
    include!("markers.rs");

    impl DataSpends {
        pub(super) fn state(&self) -> Vec<u64> {
            assert_eq!(self.markers.len(), self.purposes.len());
            assert_eq!(self.next.len(), self.positions.len());
            assert_eq!(self.next.len(), self.markers.len() + 1);
            assert_eq!(self.positions.get(&word(0)), Some(&0));
            self.root();
            let mut result = vec![self.markers.len() as u64];
            for (i, (m, p)) in self.markers.iter().zip(&self.purposes).enumerate() {
                assert_eq!(self.positions[m], i + 1);
                result.extend([u64::from(m[0]), purpose(*p)]);
            }
            result
        }
    }
}
use lookup::{CheckedDataMarkers, DataMarkerError, DataMarkerStatus, DataSpends, InsertError};

mod paths {
    use super::*;
    include!("paths.rs");

    // The right edge of 2^32-1 identical public leaves, all unmatched.
    pub(super) fn nearly_full<T>() -> Paths<T> {
        let mut paths = Paths::new(Tree::Data);
        paths.count = MAX_TREE_LEAVES - 1;
        let mut root = word(7);
        for (i, slot) in paths.left[..TREE_DEPTH].iter_mut().enumerate() {
            slot.hash = root;
            root = tree_node(Tree::Data, i as u8, &root, &root);
        }
        paths
    }
}
use paths::{Opening, Paths};
mod receipts {
    use super::*;
    include!("logs.rs");
}
use receipts::{AppendedLeaf, ReceiptError, read_data_block, rlp};
mod history {
    use super::*;
    include!("links.rs");
    pub(super) fn last_slot() -> Sequence {
        Sequence {
            next: Some((0, u32::MAX)),
            last_height: 8,
        }
    }
}
use history::{Boundary, Sequence, visit_blocks};

#[derive(Clone)]
pub struct ProvenChain {
    network: Network,
    tip: u8,
    headers: Vec<Vec<u8>>,
    available: bool,
    fault: u8,
}
impl ProvenChain {
    fn network(&self) -> Network {
        self.network
    }
    fn expected_genesis_hash(&self) -> Hash {
        self.network.genesis
    }
    fn tip_height(&self) -> u64 {
        self.tip.into()
    }
    fn tip_hash(&self) -> Hash {
        self.hash_at(self.tip_height()).unwrap()
    }
    fn hash_at(&self, h: u64) -> Option<Hash> {
        self.header_at(h).map(|x| word(x[1]))
    }
    fn header_at(&self, h: u64) -> Option<&[u8]> {
        self.headers.get(h as usize).map(Vec::as_slice)
    }
    fn settled_data_roots(&self, h: u64) -> Option<(Hash, Hash)> {
        if !self.available || h + 2 > self.tip_height() {
            return None;
        }
        let mut roots = seal::data_hold_roots(self.header_at(h)?, self.header_at(self.tip_height())?)?;
        if self.fault == 8 {
            roots.0 = word(240);
        }
        if self.fault == 9 {
            roots.1 = word(240);
        }
        Some(roots)
    }
}
mod seal {
    use super::*;
    pub(super) struct Link {
        pub(super) number: u64,
        pub(super) parent_hash: Hash,
        pub(super) hash: Hash,
    }
    pub(super) fn receipt_header(bytes: &[u8]) -> Result<(Link, Hash), HeaderError> {
        if bytes[3] == 1 {
            return Err("header");
        }
        let link = Link {
            number: bytes[0].into(),
            hash: word(bytes[1]),
            parent_hash: word(bytes[2]),
        };
        Ok((link, bytes[4..36].try_into().unwrap()))
    }
    pub(super) fn data_marker_root(bytes: &[u8]) -> Option<Hash> {
        bytes.get(68..100)?.try_into().ok()
    }
    pub(super) fn data_hold_roots(data: &[u8], spent: &[u8]) -> Option<(Hash, Hash)> {
        if data[3] == 2 {
            return None;
        }
        Some((data[36..68].try_into().ok()?, data_marker_root(spent)?))
    }
}

include!("data.rs");
include!("once.rs");
include!("refresh.rs");

// Independent rows of each level supply the header's expected root.
fn tree_root(leaves: &[Hash]) -> Hash {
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
            .map(|p| tree_node(Tree::Data, level, &p[0], &p[1]))
            .collect();
        zero = tree_node(Tree::Data, level, &zero, &zero);
    }
    row.first().copied().unwrap_or(zero)
}

fn log(code: u8, leaves: &mut Vec<Hash>, markers: &mut Vec<u8>, out: &mut Vec<u8>) {
    let mut data = Vec::new();
    let mut record = Vec::new();
    let mut topics = Vec::new();
    let account = if code == 30 {
        [4; 20]
    } else {
        receipts::DATA_TREE_ACCOUNT
    };
    rlp::bytes(&mut record, &account);
    if code < 20 {
        rlp::bytes(&mut topics, &word(81));
        let position = leaves.len() as u32 + u32::from(code == 16);
        let tree = u32::from(code == 19);
        let leaf = match code {
            15 => 1,
            18 => 0,
            _ => code,
        };
        let mut note = [0; NOTE_BYTES];
        note[..3].copy_from_slice(&[code, if code == 14 { 7 } else { leaf }, code + 10]);
        leaves.push(word(leaf));
        data.extend(tree.to_be_bytes());
        data.extend(position.to_be_bytes());
        data.extend(word(leaf));
        data.extend(note);
        data.extend([8; SALT_BYTES]);
    } else {
        let marker = code % 10;
        let action = match code {
            31 => 3,
            40..=49 => 2,
            _ => 1,
        };
        rlp::bytes(&mut topics, &word(if code == 34 { 83 } else { 82 }));
        rlp::bytes(&mut topics, &word(marker));
        data.push(action);
        data.extend([7; 20]);
        if code == 32 {
            data.pop();
        }
        if code != 30 {
            markers.push(marker);
        }
    }
    rlp::list(&mut record, &topics);
    rlp::bytes(&mut record, &data);
    rlp::list(out, &record);
}

fn receipt(codes: &[u8], tx: usize, leaves: &mut Vec<Hash>, markers: &mut Vec<u8>) -> Vec<u8> {
    let mut logs = vec![];
    for code in codes {
        log(*code, leaves, markers, &mut logs);
    }
    let mut fields = vec![];
    fields.push(if codes.contains(&33) { rlp::EMPTY } else { 1 });
    rlp::uint(&mut fields, (tx as u64 + 1) * 21000);
    rlp::bytes(&mut fields, &[0; 256]);
    rlp::list(&mut fields, &logs);
    let mut result = if tx % 2 == 1 { vec![2] } else { vec![] };
    rlp::list(&mut result, &fields);
    result
}

fn build(groups: &[&[u8]], fork: bool, fault: u8) -> (ProvenChain, Vec<Block>) {
    let tip = u8::try_from(groups.len()).unwrap();
    let mut leaves = vec![];
    let mut markers = vec![];
    let mut blocks = vec![];
    let mut headers = vec![];
    for height in 0..=tip {
        let edit = if height == tip { fault } else { 0 };
        let codes = if height == 0 {
            &[][..]
        } else {
            groups[usize::from(height) - 1]
        };
        let raw: Vec<_> = codes
            .chunks(2)
            .enumerate()
            .map(|(tx, c)| receipt(c, tx, &mut leaves, &mut markers))
            .collect();
        let hash = |h: u8| if h > 1 && fork { 100 + h } else { 60 + h };
        let parent = if edit == 2 { 23 } else { hash(height.saturating_sub(1)) };
        let mut header = vec![
            height,
            hash(height),
            parent,
            match edit {
                3 => 1,
                4 => 2,
                _ => 0,
            },
        ];
        header.extend(if edit == 1 { word(237) } else { receipts_root(&raw) });
        header.extend(if edit == 5 { word(238) } else { tree_root(&leaves) });
        header.extend(if edit == 6 { word(239) } else { marker_root(&markers) });
        if height > 0 {
            blocks.push((header.clone(), raw));
        }
        headers.push(header);
    }
    let network = Network {
        genesis: word(60),
        params: if fault == 10 { 2 } else { 1 },
    };
    if fault == 11 {
        blocks.pop();
    }
    if fault == 13 {
        headers[1][1] = 32;
    }
    (
        ProvenChain {
            network,
            tip,
            headers,
            available: fault != 7,
            fault,
        },
        blocks,
    )
}

fn error(err: DataHistoryError) -> u64 {
    use DataHistoryError::*;
    use DataRestoreError::*;
    match err {
        Chain { .. } => 1,
        Block {
            source: ReceiptError::Header(_),
            ..
        } => 2,
        Block { .. } => 3,
        Restore(Markers(DataMarkerError::Invalid(InsertError::ZeroKey))) => 4,
        Restore(Markers(DataMarkerError::Invalid(InsertError::Duplicate))) => 5,
        Restore(Markers(DataMarkerError::Invalid(InsertError::Full))) => 6,
        Restore(InvalidTree) => 7,
        Restore(Markers(DataMarkerError::Root)) => 8,
        Restore(NoSettledRoot) => 9,
        Restore(MissingSalt) => 10,
        Restore(Malformed(_)) => 11,
        Restore(InvalidData) => 12,
        Restore(LeafMismatch) => 13,
        Restore(ConflictingMarker) => 14,
        other => panic!("unexpected error {other:?}"),
    }
}
fn rows(chain: &ProvenChain, target: u64, found: &[FoundData]) -> Vec<u64> {
    let mut result = vec![0, found.len() as u64];
    let mut stale = chain.clone();
    stale.headers[usize::from(chain.tip)][1] += 1;
    let mut other = chain.clone();
    other.network.params += 1;
    let expected = chain.settled_data_roots(target).unwrap().0;
    for row in found {
        assert_eq!(row.chain_id(), 7);
        assert_eq!(row.root(), expected);
        let mut hash = *row.commit().commitment.as_bytes();
        let leaf = hash[0];
        let position = row.position();
        for (level, sibling) in row.path().iter().enumerate() {
            let (a, b) = if (position >> level) & 1 == 0 {
                (&hash, sibling)
            } else {
                (sibling, &hash)
            };
            hash = tree_node(Tree::Data, level as u8, a, b);
        }
        assert_eq!(hash, expected);
        for changed in [&stale, &other] {
            assert!(matches!(row.status_at(changed), Err(DataMarkerError::WrongTip)));
            assert!(matches!(row.spent_purpose_at(changed), Err(DataMarkerError::WrongTip)));
        }
        let marker = row.commit().marker.0[0];
        let spent = match row.status_at(chain).unwrap() {
            DataMarkerStatus::Spent { position } => *position,
            DataMarkerStatus::Unspent { witness } => {
                assert!(witness.low_value[0] < marker);
                assert!(witness.low_next_value[0] == 0 || marker < witness.low_next_value[0]);
                0
            }
        };
        let action = row.spent_purpose_at(chain).unwrap().map(purpose).unwrap_or(0);
        result.extend([
            leaf.into(),
            marker.into(),
            row.content_length(),
            position.into(),
            spent,
            action,
        ]);
    }
    result
}

fn state(session: &DataRecovery) -> Vec<u64> {
    let mut out = vec![
        session.first_height() - 1,
        session.prefix.paths.count(),
        session.prefix.seen.len() as u64,
    ];
    out.extend(session.spends.state());
    out
}
const BASE: &[u8] = &[1, 3, 2, 24];
const SEED: &[&[u8]] = &[BASE, &[5, 41], &[22, 6]];

fn compare(chain: &ProvenChain, at: u64, blocks: &[Block], found: &[FoundData]) -> Vec<u64> {
    let reported = rows(chain, at, found);
    let once = chain.restore_data_from_receipts(&PhantomKey, 7, at, blocks.iter().cloned());
    if found.is_empty() {
        assert!(matches!(
            once,
            Err(DataHistoryError::Restore(DataRestoreError::NoMatch))
        ));
    } else {
        assert_eq!(rows(chain, at, &once.unwrap()), reported);
    }
    reported
}

fn execute(seed: bool, at: u64, fault: u8, groups: &[&[u8]]) -> Vec<u64> {
    if !seed {
        let (chain, blocks) = build(groups, false, fault);
        return match chain.begin_data_recovery(&PhantomKey, 7, at, blocks.clone()) {
            Ok((session, found)) => {
                let mut out = compare(&chain, at, &blocks, &found);
                out.extend(state(&session));
                out
            }
            Err(e) => vec![error(e), 0, 0, 0, 0, 0],
        };
    }
    let (initial, prefix_blocks) = build(SEED, false, 0);
    let (mut session, found) = initial
        .begin_data_recovery(&PhantomKey, 7, 1, prefix_blocks.clone())
        .unwrap();
    compare(&initial, 1, &prefix_blocks, &found);
    let old = state(&session);
    let replaced = [&[BASE][..], groups].concat();
    let (chain, blocks) = build(&replaced, true, fault);
    let mut out = match session.refresh(&chain, at, blocks[1..].iter().cloned()) {
        Ok(updated) => compare(&chain, at, &blocks, &updated),
        Err(e) => {
            assert_eq!(old, state(&session));
            let retry = session
                .refresh(&initial, 1, prefix_blocks[1..].iter().cloned())
                .unwrap();
            assert_eq!(rows(&initial, 1, &retry), rows(&initial, 1, &found));
            vec![error(e), 0]
        }
    };
    out.extend(state(&session));
    out
}

fn rollover(code: u8, selected: bool) -> Vec<u64> {
    let mut scan = DataScan::new(&PhantomKey, 7);
    scan.paths = paths::nearly_full();
    let mut seq = history::last_slot();
    let mut pending = None;
    for (height, tree_index, position, id) in [(9, 0, u32::MAX, code), (10, 1, 0, 3)] {
        let mut note = [0; NOTE_BYTES];
        note[..3].copy_from_slice(&[id, id, id + 10]);
        let item = AppendedLeaf {
            tree_index,
            position,
            leaf: Commitment(word(id)),
            note,
            salt: Some(Salt([8; 16])),
        };
        seq.check(height, tree_index, position).unwrap();
        if scan
            .append_checked(item, height == 9 || selected, &NoteKey, &mut pending)
            .is_err()
        {
            return vec![3];
        }
    }
    let (_, openings) = scan.paths.take_paths();
    let mut out = vec![pending.map(|e| error(e.into())).unwrap_or_default(), scan.paths.count()];
    out.extend(openings.iter().map(|o| u64::from(o.item.commit.marker.0[0])));
    out
}

// Compare source variations at the exact observable boundary. The sole
// recovered marker has three unrelated successors in receipt order.
fn decisions() {
    let (chain, blocks) = build(&[&[1], &[21, 42], &[23, 24]], false, 0);
    for at in 0..=1 {
        let output = match chain.begin_data_recovery(&PhantomKey, 7, at, blocks.clone()) {
            Ok((saved, items)) => {
                let mut out = rows(&chain, at, &items);
                out.extend(state(&saved));
                out
            }
            Err(err) => vec![error(err)],
        };
        println!("{output:?}");
    }
    println!("{:?}", rollover(11, true));
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("decisions") {
        return decisions();
    }

    let mut observations = Vec::new();
    let mut case = |seed: bool, h: u64, fault: u8, groups: &[&[u8]]| {
        let out = execute(seed, h, fault, groups);
        observations.push(format!("(trialCase {seed} {h} {fault} {groups:?}, {out:?})"));
    };
    case(false, 0, 0, &[&[1, 2], &[21]]);
    case(false, 1, 0, SEED);
    case(false, 2, 0, &[&[1, 3, 2, 24], &[5, 41], &[22, 6], &[25]]);
    case(false, 1, 0, &[&[1, 1, 30, 2, 10], &[30], &[42, 21]]);
    case(false, 1, 0, &[&[], &[1], &[]]);
    case(false, 1, 0, &[&[10], &[21], &[1]]);
    case(false, 1, 0, &[&[2], &[11, 15], &[42]]);
    for code in [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 31, 32, 33, 34, 40] {
        case(false, 1, 0, &[&[1, 24, code], &[2], &[]]);
    }
    for (h, suffix) in [
        (1, &[&[21, 42][..], &[][..]][..]),
        (1, &[&[42, 21], &[23]]),
        (1, &[&[23, 41], &[22]]),
        (1, &[&[41], &[22]]),
        (1, &[&[], &[]]),
        (1, &[&[11, 14, 15], &[30]]),
        (2, &[&[5, 41], &[25], &[22]]),
        (2, &[&[22, 6, 1, 10], &[], &[41]]),
        (3, &[&[10, 6], &[1, 29, 26], &[48], &[22]]),
        (2, &[&[11, 22], &[15], &[27]]),
        (2, &[&[15, 22], &[15], &[27]]),
        (1, &[&[24, 22], &[27]]),
        (1, &[&[21, 21, 31], &[25]]),
        (1, &[&[28, 23, 22], &[45, 43]]),
        (1, &[&[28, 23, 22], &[45, 16]]),
    ] {
        case(true, h, 0, suffix);
    }
    for fault in 1..=11 {
        case(true, 2, fault, &[&[22, 5], &[7, 48], &[21, 23]]);
    }
    case(true, 0, 0, &[&[], &[]]);
    case(true, 1, 13, &[&[], &[]]);
    case(true, 3, 0, &[&[], &[]]);
    case(true, 2, 6, &[&[11, 22], &[7, 48], &[21, 23]]);
    case(true, 2, 1, &[&[15, 22], &[7, 48], &[21, 23]]);
    for code in [1, 10, 11] {
        for selected in [false, true] {
            let output = rollover(code, selected);
            observations.push(format!("(rolloverCase {code} {selected}, {output:?})"));
        }
    }
    println!("import DataFixtures\n\nnamespace Ghost.DataRecovery\n");
    for (i, block) in observations.chunks(6).enumerate() {
        println!(
            "theorem native{} : ([\n  {}\n  ] : List (List Nat × List Nat)).all (fun pair => pair.1 == pair.2) = true := by decide\n",
            i,
            block.join(",\n  ")
        );
    }
    for i in 0..observations.len().div_ceil(6) {
        println!("#print axioms native{i}");
    }
    println!("\nend Ghost.DataRecovery");
}
