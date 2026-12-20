//! The keep-up status check and reorganisation handling of `restore`, on
//! header proofs checked by `header_sample` (docs/scale/stage2-design.md,
//! "Wallet restore volume", steps 5 and 6, and the paragraph on spent status
//! following the canonical chain; spec 05, section 7).
//!
//! The test chain is real headers, sealed and checked as in the header
//! sample tests: the genesis header carries the start difficulty, 4096, and
//! every other header is stamped 13 half-lives behind the schedule, where the
//! rule requires difficulty 1, so any nonce seals it and a branch's work above
//! a fork is its number of blocks. The tail is 6 headers, not the design's 64.
//!
//! The test headers are decision 0004's 23-item headers, with the four roots
//! the wallet reads in their own fields: `coinTreeRoot` in field 16, and
//! `coinLookupRoot`, `coinMarkerRoot` and `lookupDigest` in fields 19, 21
//! and 22. Every root is built here, apart from
//! the trees under test: the lookup index and marker set from the library's
//! tree builders, the coin tree level by level over the proofs crate's hash.
//!
//! The chain, from genesis:
//!
//! - heights 1 to 4, shared by every branch: another key's coin at coin
//!   leaf 0 and the test key's number 0 at leaf 1 (block 1), another coin at
//!   leaf 2 (block 2), two empty blocks;
//! - branch A, heights 5 to 7: block 5 reveals number 0 (its marker spent,
//!   its remainder appended at leaf 3), two empty blocks;
//! - branch B, heights 5 to 8: another coin at leaf 3, three empty blocks.
//!   One block heavier than A above the fork: number 0 is not spent on it;
//! - branch C, heights 5 to 8: another coin at leaf 3, then block 6 reveals
//!   number 0 (remainder at leaf 4), two empty blocks: the spend kept;
//! - branch D, heights 5 to 8: four empty blocks, as heavy as B;
//! - branch B long: B and four more empty blocks, to height 12.
//!
//! Each RandomX cache takes 256 MiB; the proofs are built once, under one
//! sampler, and shared.

use std::sync::OnceLock;

use ghost_client::header_chain::{required_difficulty, ChainParams};
use ghost_client::header_sample::{
    ChainChange, HeaderCheck, HeaderSampler, MmrNode, MmrPath, ProvenChain, ProvenHeader, ProvenSample, Request,
    SampleSettings,
};
use ghost_client::lookup::{
    key_lookup_tag, verify_lookup, verify_marker_absence, verify_marker_membership, BlockLookupList, CoinMarkerSet,
    LookupAnswer, LookupIndex, LookupTag, LookupTree, SpentMarker, WitnessError,
};
use ghost_client::restore::{
    check_keep_up, keep_up_holds, CanonicalBlock, CanonicalError, CanonicalTrees, Followed, HeaderRoots,
    KeepUpAnswer, KeepUpError, KeepUpStatus, MarkerStatus, SpentAt, TreeRoot,
};
use ghost_client::seal::seed_height;
use ghost_client::{
    encrypt_note, restore_coins, Amount, Capsule, Commitment, Current, KeyFormat, Marker, NoteContents, PhantomKey,
    Rule, TreeLeaf, NOTE_BYTES,
};
use ghost_proofs::{empty_leaf, tree_node, Tree as CoinTree};
use rand::rngs::StdRng;
use rand::SeedableRng;
use tiny_keccak::{Hasher, Keccak};

#[path = "keep_up_and_reorg/coin_history.rs"]
mod coin_history;
#[path = "keep_up_and_reorg/confirmation.rs"]
mod confirmation;
#[path = "keep_up_and_reorg/data_restore.rs"]
mod data_restore;

const CHAIN: ChainParams =
    ChainParams { block_time: 30, half_life: 3600, start_difficulty: 4096, min_difficulty: 1, future_drift: 30 };
const GENESIS_TIME: u64 = 0x6abd_a280;
/// A clock well after every test header.
const LATER: u64 = GENESIS_TIME + 1_000_000_000;
const TAIL: u64 = 6;
/// Behind the schedule by 13 half-lives: difficulty 1.
const SLOW: u64 = 13 * 3600;
/// The last height every branch shares.
const FORK: u64 = 4;
const CHAIN_ID: u64 = 1234;
const KEY_SEED: u64 = 0x6b65_6570;

fn keccak(bytes: &[u8]) -> [u8; 32] {
    let mut hasher = Keccak::v256();
    hasher.update(bytes);
    let mut out = [0u8; 32];
    hasher.finalize(&mut out);
    out
}

// ---------------------------------------------------------------------------
// Headers with the roots in their specified fields.

fn int(value: u64) -> Vec<u8> {
    let bytes = value.to_be_bytes();
    let first = bytes.iter().position(|&b| b != 0).unwrap_or(8);
    bytes[first..].to_vec()
}

fn rlp_length(len: usize, base: u8) -> Vec<u8> {
    if len < 56 {
        return vec![base + len as u8];
    }
    let digits = int(len as u64);
    let mut out = vec![base + 55 + digits.len() as u8];
    out.extend(digits);
    out
}

fn rlp_list(fields: &[Vec<u8>]) -> Vec<u8> {
    let mut payload = Vec::new();
    for field in fields {
        if field.len() == 1 && field[0] < 0x80 {
            payload.push(field[0]);
        } else {
            payload.extend(rlp_length(field.len(), 0x80));
            payload.extend(field);
        }
    }
    let mut out = rlp_length(payload.len(), 0xc0);
    out.extend(payload);
    out
}

fn bytes(value: &[u8]) -> Vec<u8> {
    if value.len() == 1 && value[0] < 128 {
        return value.to_vec();
    }
    [rlp_length(value.len(), 0x80), value.to_vec()].concat()
}

fn list(items: &[Vec<u8>]) -> Vec<u8> {
    let body = items.concat();
    [rlp_length(body.len(), 0xc0), body].concat()
}

fn log(address: [u8; 20], topics: &[[u8; 32]], data: &[u8]) -> Vec<u8> {
    let topics: Vec<_> = topics.iter().map(|t| t.to_vec()).collect();
    list(&[bytes(&address), rlp_list(&topics), bytes(data)])
}

fn receipt(status: u64, logs: &[Vec<u8>]) -> Vec<u8> {
    list(&[bytes(&int(status)), bytes(&int(21_000)), bytes(&[0; 256]), list(logs)])
}

#[derive(Clone)]
struct Draft {
    parent: [u8; 32],
    number: u64,
    timestamp: u64,
    difficulty: u64,
    branch: u8,
    transactions_root: [u8; 32],
    receipts_root: [u8; 32],
    data_root: [u8; 32],
    data_markers: [u8; 32],
    roots: HeaderRoots,
}

impl Draft {
    fn rlp(&self) -> Vec<u8> {
        let mut coinbase = vec![0u8; 20];
        coinbase[19] = self.branch;
        rlp_list(&[
            self.parent.to_vec(),
            vec![0x1d; 32],
            coinbase,
            vec![0x11; 32],
            self.transactions_root.to_vec(),
            self.receipts_root.to_vec(),
            vec![0; 256],
            int(self.difficulty),
            int(self.number),
            int(30_000_000),
            int(0),
            int(self.timestamp),
            vec![],
            vec![0u8; 32],
            0u64.to_be_bytes().to_vec(),
            int(1_000_000_000),
            self.roots.coin_tree_root.to_vec(),
            self.data_root.to_vec(),
            self.data_markers.to_vec(),
            self.roots.coin_lookup_root.to_vec(),
            vec![0x77; 32],
            self.roots.coin_marker_root.to_vec(),
            self.roots.lookup_digest.to_vec(),
        ])
    }

    fn hash(&self) -> [u8; 32] {
        keccak(&self.rlp())
    }
}

fn required(number: u64, timestamp: u64) -> u64 {
    let be = required_difficulty(&CHAIN, GENESIS_TIME, number, timestamp).to_be_bytes();
    assert!(be[..24].iter().all(|&b| b == 0), "a test difficulty fits in 8 bytes");
    u64::from_be_bytes(be[24..].try_into().unwrap())
}

// ---------------------------------------------------------------------------
// The trees, built here, and the branches.

/// The coin tree's root over `leaves`, level by level over the whole depth.
fn coin_root(leaves: &[[u8; 32]]) -> [u8; 32] {
    tree_root(CoinTree::Coin, leaves)
}

fn tree_root(tree: CoinTree, leaves: &[[u8; 32]]) -> [u8; 32] {
    let mut level = leaves.to_vec();
    let mut zero = empty_leaf();
    for depth in 0..32u8 {
        if level.is_empty() {
            level.push(zero);
        }
        level = level
            .chunks(2)
            .map(|pair| tree_node(tree, depth, &pair[0], pair.get(1).unwrap_or(&zero)))
            .collect();
        zero = tree_node(tree, depth, &zero, &zero);
    }
    level[0]
}

/// The trees after one block.
#[derive(Clone)]
struct State {
    index: LookupIndex,
    markers: CoinMarkerSet,
    leaves: Vec<[u8; 32]>,
}

impl State {
    fn genesis() -> Self {
        Self { index: LookupIndex::new(LookupTree::Coin), markers: CoinMarkerSet::new(), leaves: Vec::new() }
    }

    fn roots(&self, list: &BlockLookupList) -> HeaderRoots {
        HeaderRoots {
            coin_tree_root: coin_root(&self.leaves),
            coin_lookup_root: self.index.root(),
            coin_marker_root: self.markers.root(),
            lookup_digest: list.digest().unwrap(),
        }
    }
}

/// What one block appends and spends.
#[derive(Clone, Default)]
struct Contents {
    coins: Vec<(LookupTag, Commitment)>,
    spends: Vec<([u8; 32], Option<u64>)>,
}

/// A branch from genesis: its headers, its blocks and the trees after each.
#[derive(Clone)]
struct Branch {
    drafts: Vec<Draft>,
    blocks: Vec<CanonicalBlock>,
    states: Vec<State>,
}

impl Branch {
    fn genesis() -> Self {
        let state = State::genesis();
        let roots = state.roots(&BlockLookupList::default());
        let genesis = Draft {
            parent: [0; 32],
            number: 0,
            timestamp: GENESIS_TIME,
            difficulty: 4096,
            branch: 0,
            transactions_root: [0x22; 32],
            receipts_root: [0x33; 32],
            data_root: [0; 32],
            data_markers: [0; 32],
            roots,
        };
        Self { drafts: vec![genesis], blocks: Vec::new(), states: vec![state] }
    }

    fn tip(&self) -> u64 {
        self.drafts.len() as u64 - 1
    }

    fn push(&mut self, branch: u8, contents: Contents) {
        let mut state = self.states.last().unwrap().clone();
        let list = BlockLookupList {
            coin_start: state.leaves.len() as u64,
            coin_tags: contents.coins.iter().map(|(tag, _)| *tag).collect(),
            coin_markers: contents.spends.iter().map(|(marker, _)| *marker).collect(),
            ..BlockLookupList::default()
        };
        for (tag, position) in list.coin_entries() {
            state.index.insert(tag, position).unwrap();
        }
        state.leaves.extend(contents.coins.iter().map(|(_, leaf)| *leaf.as_bytes()));
        for (marker, appended) in &contents.spends {
            state.markers.insert(*marker, *appended).unwrap();
        }
        let roots = state.roots(&list);
        let parent = self.drafts.last().unwrap().hash();
        let number = self.drafts.len() as u64;
        let timestamp = GENESIS_TIME + 30 * number + SLOW;
        let draft = Draft {
            parent,
            number,
            timestamp,
            difficulty: required(number, timestamp),
            branch,
            transactions_root: [0x22; 32],
            receipts_root: [0x33; 32],
            data_root: [number as u8; 32],
            data_markers: [(branch << 4) | number as u8; 32],
            roots,
        };
        assert_eq!(draft.difficulty, 1);
        self.blocks.push(CanonicalBlock {
            height: number,
            hash: draft.hash(),
            list,
            coin_leaves: contents.coins.iter().map(|(_, leaf)| *leaf).collect(),
            appended: contents.spends.iter().map(|(_, appended)| *appended).collect(),
        });
        self.drafts.push(draft);
        self.states.push(state);
    }

    fn empty(&mut self, branch: u8, count: u64) {
        for _ in 0..count {
            self.push(branch, Contents::default());
        }
    }

    fn hash(&self, height: u64) -> [u8; 32] {
        self.drafts[height as usize].hash()
    }

    fn hashes(&self, from: u64, to: u64) -> Vec<[u8; 32]> {
        (from..=to).map(|height| self.hash(height)).collect()
    }

    /// The blocks from `from` to `to`, both included.
    fn blocks(&self, from: u64, to: u64) -> Vec<CanonicalBlock> {
        self.blocks[from as usize - 1..to as usize].to_vec()
    }

    fn lists(&self, from: u64, to: u64) -> Vec<BlockLookupList> {
        self.blocks(from, to).into_iter().map(|block| block.list).collect()
    }

    fn roots(&self, height: u64) -> HeaderRoots {
        self.drafts[height as usize].roots
    }

    fn absence(&self, height: u64, marker: &Marker) -> Vec<u8> {
        self.states[height as usize].markers.absence_witness(marker.as_bytes()).unwrap().to_bytes()
    }

    /// The keep-up answer an honest server gives for `marker` at `snapshot`.
    fn answer(&self, snapshot: u64, marker: &Marker) -> KeepUpAnswer {
        let set = &self.states[snapshot as usize].markers;
        let witness = match set.membership_witness(marker.as_bytes()) {
            Some(witness) => witness,
            None => set.absence_witness(marker.as_bytes()).unwrap(),
        };
        KeepUpAnswer {
            snapshot_height: snapshot,
            marker_witness: witness.to_bytes(),
            later_blocks: self.lists(snapshot + 1, self.tip()),
        }
    }
}

// ---------------------------------------------------------------------------
// The mountain range and the proofs.

fn tagged(tag: &str, parts: &[&[u8]]) -> [u8; 32] {
    let mut hasher = Keccak::v256();
    hasher.update(&[tag.len() as u8]);
    hasher.update(tag.as_bytes());
    for part in parts {
        hasher.update(part);
    }
    let mut out = [0u8; 32];
    hasher.finalize(&mut out);
    out
}

fn node_bytes(node: &MmrNode) -> Vec<u8> {
    let mut out = node.hash.to_vec();
    out.extend(node.work.to_be_bytes());
    out
}

fn join(left: &MmrNode, right: &MmrNode) -> MmrNode {
    MmrNode {
        hash: tagged("ghost/header-mmr-node/v1", &[&node_bytes(left), &node_bytes(right)]),
        work: left.work + right.work,
    }
}

struct Mmr {
    leaves: Vec<MmrNode>,
}

impl Mmr {
    fn count(&self) -> u64 {
        self.leaves.len() as u64
    }

    fn mountains(&self) -> Vec<(u64, u32)> {
        let mut out = Vec::new();
        let mut start = 0;
        for height in (0..64u32).rev() {
            if self.count() >> height & 1 == 1 {
                out.push((start, height));
                start += 1 << height;
            }
        }
        out
    }

    fn node(&self, start: u64, height: u32) -> MmrNode {
        if height == 0 {
            return self.leaves[start as usize];
        }
        let half = 1u64 << (height - 1);
        join(&self.node(start, height - 1), &self.node(start + half, height - 1))
    }

    fn root(&self) -> [u8; 32] {
        let peaks: Vec<MmrNode> = self.mountains().into_iter().map(|(s, h)| self.node(s, h)).collect();
        let mut bagged = *peaks.last().unwrap();
        for peak in peaks.iter().rev().skip(1) {
            bagged = join(peak, &bagged);
        }
        tagged("ghost/header-mmr-root/v1", &[&self.count().to_be_bytes(), &node_bytes(&bagged)])
    }

    fn path(&self, index: u64) -> MmrPath {
        let mountains = self.mountains();
        let which = mountains.iter().position(|&(start, height)| index < start + (1 << height)).unwrap();
        let (start, height) = mountains[which];
        let offset = index - start;
        let siblings = (0..height).map(|level| self.node(start + (((offset >> level) ^ 1) << level), level)).collect();
        let peaks = mountains
            .iter()
            .enumerate()
            .filter(|&(i, _)| i != which)
            .map(|(_, &(start, height))| self.node(start, height))
            .collect();
        MmrPath { leaf_count: self.count(), siblings, peaks }
    }

    fn height_at(&self, point: u128) -> u64 {
        let mut before = 0;
        for (height, leaf) in self.leaves.iter().enumerate() {
            if point < before + leaf.work {
                return height as u64;
            }
            before += leaf.work;
        }
        panic!("the point is past the chain's work");
    }
}

fn sampler() -> HeaderSampler {
    HeaderSampler::new(
        &Branch::genesis().drafts[0].rlp(),
        CHAIN,
        SampleSettings {
            tail_headers: TAIL,
            check: HeaderCheck::Sampled { attacker_ratio: 0.5, assurance_bits: 4.0 },
        },
    )
    .unwrap()
}

/// The header proof of a branch, checked by samples as a wallet checks it.
fn prove(sampler: &mut HeaderSampler, branch: &Branch, rng: &mut StdRng) -> ProvenChain {
    let rlp: Vec<Vec<u8>> = branch.drafts.iter().map(Draft::rlp).collect();
    let leaves = branch
        .drafts
        .iter()
        .map(|draft| {
            let hash = draft.hash();
            let work = u128::from(draft.difficulty);
            MmrNode { hash: tagged("ghost/header-mmr-leaf/v1", &[&hash, &work.to_be_bytes()]), work }
        })
        .collect();
    let mmr = Mmr { leaves };
    let root = mmr.root();
    let proven = |height: u64| ProvenHeader { header: rlp[height as usize].clone(), path: mmr.path(height) };
    let sample = |height: u64| ProvenSample {
        header: proven(height),
        key_block: (height > 0).then(|| proven(seed_height(height))),
    };
    let count = mmr.count();
    let first = count.saturating_sub(TAIL);
    let tail: Vec<ProvenSample> = (first..count).map(sample).collect();
    let parent = (first > 0).then(|| sample(first - 1));
    let tail = sampler.check_tail(&root, parent.as_ref(), &tail, LATER).unwrap();
    let Request::Points(points) = sampler.request(&tail, rng) else {
        panic!("a sampled check asks for points");
    };
    let samples: Vec<ProvenSample> = points.iter().map(|&point| sample(mmr.height_at(point))).collect();
    sampler.prove_sampled(tail, &points, &samples).unwrap()
}

// ---------------------------------------------------------------------------
// The world, built once.

fn key() -> PhantomKey {
    PhantomKey::generate(KeyFormat::Words, &mut StdRng::seed_from_u64(KEY_SEED))
}

fn tag(byte: u8) -> LookupTag {
    [byte; 16]
}

fn coin(byte: u8) -> Commitment {
    Commitment::from_bytes([byte; 32])
}

struct World {
    /// The test key's number 0: its leaf as the chain holds it, note and
    /// salt beside it.
    ours: TreeLeaf,
    /// Its marker, as the wallet computes it.
    marker: Marker,
    /// Another key's marker, never spent.
    unrelated: Marker,
    prefix: Branch,
    a: Branch,
    b: Branch,
    c: Branch,
    d: Branch,
    b_long: Branch,
    prefix_proof: ProvenChain,
    a_proof: ProvenChain,
    b_proof: ProvenChain,
    c_proof: ProvenChain,
    d_proof: ProvenChain,
    b_long_proof: ProvenChain,
}

fn world() -> &'static World {
    static WORLD: OnceLock<World> = OnceLock::new();
    WORLD.get_or_init(build_world)
}

fn build_world() -> World {
    let key = key();
    let mut rng = StdRng::seed_from_u64(0x7265_6f72);
    let amount = Amount::new(1_000_000_000).unwrap();
    let commit = key.salted_coin_commit(0, amount, Rule::EMPTY, &mut rng).unwrap();
    let note = encrypt_note(
        &key.note_key(),
        CHAIN_ID,
        &commit.commitment,
        &NoteContents::salted_coin(0, amount, Rule::EMPTY, commit.salt),
        &Capsule::empty(),
        &mut rng,
    );
    let ours = TreeLeaf { commitment: commit.commitment, note, salt: Some(commit.salt) };
    let marker = commit.marker;
    let reveal = |appended: u64| Contents {
        coins: vec![(key_lookup_tag(&key, 1), coin(0xa0 + appended as u8))],
        spends: vec![(*marker.as_bytes(), Some(appended))],
    };

    let mut prefix = Branch::genesis();
    let first = vec![(tag(0x10), coin(0x10)), (key_lookup_tag(&key, 0), ours.commitment)];
    prefix.push(1, Contents { coins: first, ..Contents::default() });
    prefix.push(1, Contents { coins: vec![(tag(0x12), coin(0x12))], ..Contents::default() });
    prefix.empty(1, 2);
    assert_eq!(prefix.tip(), FORK);

    let mut a = prefix.clone();
    a.push(0xa, reveal(3));
    a.empty(0xa, 2);

    let mut b = prefix.clone();
    b.push(0xb, Contents { coins: vec![(tag(0xb5), coin(0xb5))], ..Contents::default() });
    b.empty(0xb, 3);

    let mut c = prefix.clone();
    c.push(0xc, Contents { coins: vec![(tag(0xc5), coin(0xc5))], ..Contents::default() });
    c.push(0xc, reveal(4));
    c.empty(0xc, 2);

    let mut d = prefix.clone();
    d.empty(0xd, 4);

    let mut b_long = b.clone();
    b_long.empty(0xb, 4);

    let mut sampler = HeaderSampler::new(
        &prefix.drafts[0].rlp(),
        CHAIN,
        SampleSettings { tail_headers: TAIL, check: HeaderCheck::Sampled { attacker_ratio: 0.5, assurance_bits: 4.0 } },
    )
    .unwrap();
    let mut points = StdRng::seed_from_u64(0x706f_696e);
    let mut prove = |branch: &Branch| prove(&mut sampler, branch, &mut points);
    World {
        ours,
        marker,
        unrelated: Marker::from_bytes([0x77; 32]),
        prefix_proof: prove(&prefix),
        a_proof: prove(&a),
        b_proof: prove(&b),
        c_proof: prove(&c),
        d_proof: prove(&d),
        b_long_proof: prove(&b_long),
        prefix,
        a,
        b,
        c,
        d,
        b_long,
    }
}

impl World {
    fn genesis_hash(&self) -> [u8; 32] {
        self.prefix.hash(0)
    }

    /// Canonical trees that followed the shared blocks, then `branch`.
    fn trees_on(&self, branch: &Branch, proof: &ProvenChain) -> CanonicalTrees {
        let mut trees = CanonicalTrees::genesis(self.genesis_hash());
        follow_ok(&mut trees, &self.prefix_proof, &self.prefix.blocks(1, FORK));
        follow_ok(&mut trees, proof, &branch.blocks(FORK + 1, branch.tip()));
        trees
    }

    /// The test key's restore over a branch's coin leaves and the markers
    /// the trees hold spent.
    fn restore_on(&self, branch: &Branch, trees: &CanonicalTrees) -> Current {
        let leaves: Vec<TreeLeaf> = branch
            .states
            .last()
            .unwrap()
            .leaves
            .iter()
            .map(|leaf| {
                if leaf == self.ours.commitment.as_bytes() {
                    self.ours.clone()
                } else {
                    TreeLeaf { commitment: Commitment::from_bytes(*leaf), note: [leaf[0]; NOTE_BYTES], salt: None }
                }
            })
            .collect();
        let spent: Vec<Marker> =
            trees.marker_set().leaves().iter().skip(1).map(|leaf| Marker::from_bytes(leaf.value)).collect();
        restore_coins(&key(), CHAIN_ID, 0, &leaves, &spent).unwrap().current
    }
}

fn follow_ok(trees: &mut CanonicalTrees, proof: &ProvenChain, blocks: &[CanonicalBlock]) -> Followed {
    trees.follow(proof, blocks).unwrap()
}

fn status(world: &World, proof: &ProvenChain, answer: &KeepUpAnswer) -> Result<KeepUpStatus, KeepUpError> {
    check_keep_up(&world.marker, proof, answer).map(|checked| checked.status)
}

/// The trees' coin tree, lookup index and marker set roots.
fn tree_roots(trees: &CanonicalTrees) -> ([u8; 32], [u8; 32], [u8; 32]) {
    (trees.coin_tree_root(), trees.lookup_index().root(), trees.marker_set().root())
}

fn header_roots(roots: HeaderRoots) -> ([u8; 32], [u8; 32], [u8; 32]) {
    (roots.coin_tree_root, roots.coin_lookup_root, roots.coin_marker_root)
}

// ---------------------------------------------------------------------------
// The tests.

#[test]
fn the_proofs_link_what_the_branches_hold() {
    let w = world();
    // Restore finds the coin the keep-up check follows, its marker the one
    // the wallet computed.
    let Current::One(found) = w.restore_on(&w.prefix, &CanonicalTrees::genesis(w.genesis_hash())) else {
        panic!("the test key's one coin");
    };
    assert_eq!((found.position, found.marker), (1, w.marker));

    // A tail of 6 from height 2 on A, the header before it at height 1.
    let a = &w.a_proof;
    assert_eq!((a.tip_height(), a.first_height(), a.linked_from()), (7, 2, 1));
    assert_eq!(a.tip_hash(), w.a.hash(7));
    assert_eq!(a.hash_at(1), Some(w.a.hash(1)));
    assert_eq!(a.hash_at(0), None);
    assert_eq!(a.header_at(1), None);
    assert_eq!(a.header_at(2), Some(w.a.drafts[2].rlp().as_slice()));
    assert_eq!(a.work_above(FORK), Some(3));
    assert_eq!(a.work_above(1), Some(6));
    assert_eq!(a.work_above(0), None);
    assert_eq!(a.height_of(&w.a.hash(5)), Some(5));
    assert_eq!(a.height_of(&w.b.hash(5)), None);
    // The prefix fits the tail: linked from genesis.
    assert_eq!((w.prefix_proof.first_height(), w.prefix_proof.linked_from()), (0, 0));
    assert_eq!(w.prefix_proof.hash_at(0), Some(w.genesis_hash()));
    // The linked parent has only a hash, and future headers are absent.
    assert_eq!(a.recovery_roots_at(1), None);
    assert_eq!(a.recovery_roots_at(8), None);
    assert_eq!(a.recovery_roots_at(u64::MAX), None);
    for height in a.first_height()..=a.tip_height() {
        assert_eq!(a.recovery_roots_at(height), Some(w.a.roots(height)));
    }
    assert_eq!(w.b_proof.recovery_roots_at(5), Some(w.b.roots(5)));
    assert_ne!(w.b_proof.recovery_roots_at(5), a.recovery_roots_at(5));
}

#[test]
fn keep_up_reads_the_spent_status_from_a_later_proof() {
    let w = world();
    // Before the spend: absent from the prefix tip's set.
    let before = w.prefix.answer(FORK, &w.marker);
    let result = check_keep_up(&w.marker, &w.prefix_proof, &before).unwrap();
    assert_eq!(result.status, KeepUpStatus::Unspent);
    assert_eq!((result.snapshot_height, result.tip_height, result.tip_hash), (FORK, FORK, w.prefix.hash(FORK)));
    assert_eq!(result.status_for(&w.marker, &w.prefix_proof), Some(KeepUpStatus::Unspent));
    assert_eq!(result.status_for(&w.unrelated, &w.prefix_proof), None);
    assert_eq!(result.status_for(&w.marker, &w.a_proof), None);
    assert!(!format!("{result:?}").contains("Marker("));

    // On A, a snapshot at the spend's block: spent, with the leaf the
    // reveal appended, from the membership witness.
    let spent = KeepUpStatus::Spent(SpentAt::Snapshot { set_position: 1, appended: Some(3) });
    assert_eq!(status(w, &w.a_proof, &w.a.answer(5, &w.marker)), Ok(spent));
    assert_eq!(status(w, &w.a_proof, &w.a.answer(7, &w.marker)), Ok(spent));
    let checked = check_keep_up(&w.marker, &w.a_proof, &w.a.answer(5, &w.marker)).unwrap();
    assert_eq!((checked.snapshot_height, checked.tip_height, checked.tip_hash), (5, 7, w.a.hash(7)));

    // A snapshot below the spend: absent there, found in block 5's list.
    let answer = w.a.answer(3, &w.marker);
    assert_eq!(answer.later_blocks.len(), 4);
    assert_eq!(status(w, &w.a_proof, &answer), Ok(KeepUpStatus::Spent(SpentAt::LaterBlock { height: 5 })));

    // Another key's marker is unspent on A, from any snapshot.
    for snapshot in 2..=7 {
        let answer = w.a.answer(snapshot, &w.unrelated);
        let checked = check_keep_up(&w.unrelated, &w.a_proof, &answer);
        assert_eq!(checked.map(|c| c.status), Ok(KeepUpStatus::Unspent), "snapshot {snapshot}");
    }
}

#[test]
fn keep_up_refuses_a_wrong_or_missing_item() {
    let w = world();
    let proof = &w.a_proof;
    let honest = w.a.answer(FORK, &w.marker);
    assert_eq!(status(w, proof, &honest), Ok(KeepUpStatus::Spent(SpentAt::LaterBlock { height: 5 })));

    // The snapshot must be a tail header: not the header before the tail,
    // nor one past the tip.
    for height in [0, 1, 8] {
        let answer = KeepUpAnswer { snapshot_height: height, ..honest.clone() };
        assert_eq!(status(w, proof, &answer), Err(KeepUpError::SnapshotNotInTail { height }));
    }

    // A later block missing, or one too many.
    let mut short = honest.clone();
    short.later_blocks.pop();
    assert_eq!(status(w, proof, &short), Err(KeepUpError::LaterBlocks { expected: 3, got: 2 }));
    let mut long = honest.clone();
    long.later_blocks.push(BlockLookupList::default());
    assert_eq!(status(w, proof, &long), Err(KeepUpError::LaterBlocks { expected: 3, got: 4 }));

    // Block 5's list with the spend taken out: not the list its header
    // commits to, so the spend cannot be hidden.
    let mut hidden = honest.clone();
    hidden.later_blocks[0].coin_markers.clear();
    assert_eq!(status(w, proof, &hidden), Err(KeepUpError::LookupDigest { height: 5 }));

    // At the spend's block, the absence witness of the block before: it
    // folds to another root.
    let stale = KeepUpAnswer {
        snapshot_height: 5,
        marker_witness: w.a.absence(FORK, &w.marker),
        later_blocks: w.a.lists(6, 7),
    };
    assert_eq!(status(w, proof, &stale), Err(KeepUpError::Witness(WitnessError::Root)));

    // A witness cut short.
    let mut cut = w.a.answer(5, &w.marker);
    cut.marker_witness.truncate(100);
    assert!(matches!(status(w, proof, &cut), Err(KeepUpError::Witness(WitnessError::Length { .. }))));

    // Another marker's absence witness at the spend's block never says
    // unspent: it is refused, or it is the spent leaf itself.
    let other = KeepUpAnswer { marker_witness: w.a.absence(5, &w.unrelated), ..w.a.answer(5, &w.marker) };
    match status(w, proof, &other) {
        Err(KeepUpError::Witness(WitnessError::NotTheLowLeaf)) => {}
        Ok(KeepUpStatus::Spent(SpentAt::Snapshot { appended: Some(3), .. })) => {}
        result => panic!("a wrong witness gave {result:?}"),
    }
}

#[test]
fn chain_change_tracks_the_checked_chain_across_a_reorganisation() {
    let w = world();
    assert_eq!(w.a_proof.compare(&w.a_proof), ChainChange::Same);
    assert_eq!(w.prefix_proof.compare(&w.a_proof), ChainChange::Extended { from_height: FORK });
    assert_eq!(w.a_proof.compare(&w.prefix_proof), ChainChange::Behind { tip_height: FORK });

    let ChainChange::Reorganised(reorg) = w.a_proof.compare(&w.b_proof) else {
        panic!("B is heavier above the fork");
    };
    assert_eq!((reorg.ancestor_height, reorg.ancestor_hash), (FORK, w.prefix.hash(FORK)));
    assert_eq!(reorg.disconnected, w.a.hashes(5, 7));
    assert_eq!(reorg.connected, w.b.hashes(5, 8));
    assert_eq!((reorg.disconnected_work, reorg.connected_work), (3, 4));

    // Back from B to A, or to D of equal work: B stays.
    let ChainChange::Lighter(lighter) = w.b_proof.compare(&w.a_proof) else {
        panic!("A is lighter than B");
    };
    assert_eq!((lighter.ancestor_height, lighter.disconnected_work, lighter.connected_work), (FORK, 4, 3));
    assert!(matches!(w.b_proof.compare(&w.d_proof), ChainChange::Lighter(tie) if tie.connected_work == 4));
    assert!(matches!(w.d_proof.compare(&w.b_proof), ChainChange::Lighter(_)));

    // The long tail starts at height 7, above the prefix's tip: nothing in
    // common is linked.
    assert_eq!(w.b_long_proof.linked_from(), 6);
    assert_eq!(w.prefix_proof.compare(&w.b_long_proof), ChainChange::Unknown);
    assert_eq!(w.b_proof.compare(&w.b_long_proof), ChainChange::Extended { from_height: 8 });
}

#[test]
fn a_keep_up_result_holds_only_at_the_tip_it_was_checked_to() {
    let w = world();
    let check = |proof: &ProvenChain, branch: &Branch, snapshot: u64| {
        check_keep_up(&w.marker, proof, &branch.answer(snapshot, &w.marker)).unwrap()
    };

    // Unspent at the prefix's tip.
    let at_prefix = check(&w.prefix_proof, &w.prefix, FORK);
    assert_eq!(at_prefix.status, KeepUpStatus::Unspent);
    assert!(keep_up_holds(&at_prefix, &w.prefix_proof));

    // A extends that tip and spends the coin in block 5. The unspent result
    // does not carry over to A, though A runs through the prefix's tip.
    assert_eq!(w.prefix_proof.compare(&w.a_proof), ChainChange::Extended { from_height: FORK });
    assert!(!keep_up_holds(&at_prefix, &w.a_proof));
    // Checked again against A, the coin is spent.
    let on_a = check(&w.a_proof, &w.a, FORK);
    assert_eq!(on_a.status, KeepUpStatus::Spent(SpentAt::LaterBlock { height: 5 }));
    assert!(keep_up_holds(&on_a, &w.a_proof));

    // No other tip keeps a result either: behind it, extending it, another
    // branch or proofs that share nothing linked.
    assert!(!keep_up_holds(&on_a, &w.prefix_proof));
    assert!(!keep_up_holds(&on_a, &w.b_proof));
    let on_b = check(&w.b_proof, &w.b, 8);
    assert_eq!(on_b.status, KeepUpStatus::Unspent);
    assert!(keep_up_holds(&on_b, &w.b_proof));
    assert!(!keep_up_holds(&on_b, &w.b_long_proof));
    assert!(!keep_up_holds(&on_b, &w.d_proof));
    assert!(!keep_up_holds(&at_prefix, &w.b_long_proof));

    // A result is bound to its tip, not to its height: B's tip at height 8
    // does not hold for D's, at the same height.
    assert_eq!(w.b_proof.tip_height(), w.d_proof.tip_height());
    let on_d = check(&w.d_proof, &w.d, 8);
    assert!(keep_up_holds(&on_d, &w.d_proof));
    assert!(!keep_up_holds(&on_d, &w.b_proof));
    assert_eq!(on_b.status_for(&w.marker, &w.d_proof), None);
}

#[test]
fn identical_tips_under_different_rules_do_not_share_recovery_state() {
    let w = world();
    let mut sampler = HeaderSampler::new(
        &w.prefix.drafts[0].rlp(),
        ChainParams { future_drift: CHAIN.future_drift + 1, ..CHAIN },
        SampleSettings { tail_headers: TAIL, check: HeaderCheck::Sampled { attacker_ratio: 0.5, assurance_bits: 4.0 } },
    ).unwrap();
    let mut rng = StdRng::seed_from_u64(74);
    let prefix = prove(&mut sampler, &w.prefix, &mut rng);
    let later = prove(&mut sampler, &w.a, &mut rng);
    assert_eq!(later.expected_genesis_hash(), w.genesis_hash());
    assert_eq!(later.hash_at(0), None);
    assert_eq!(later.tip_hash(), w.a_proof.tip_hash());
    assert_eq!(later.compare(&w.a_proof), ChainChange::Unknown);
    assert_eq!(prefix.compare(&w.a_proof), ChainChange::Unknown);
    let result = check_keep_up(&w.marker, &w.a_proof, &w.a.answer(5, &w.marker)).unwrap();
    assert!(!keep_up_holds(&result, &later));
    assert_eq!(result.status_for(&w.marker, &later), None);

    let blocks = w.prefix.blocks(1, FORK);
    let mut wrong = CanonicalTrees::genesis([0; 32]);
    assert_eq!(wrong.follow(&prefix, &blocks), Err(CanonicalError::Network));

    let mut trees = CanonicalTrees::with_window(w.genesis_hash(), 2);
    // A refused first extension must not pin its rules.
    assert!(trees.follow(&prefix, &[]).is_err());
    follow_ok(&mut trees, &w.prefix_proof, &blocks);
    assert!(trees.checkpoint_height() > 0);
    let before = trees.clone();
    assert_eq!(trees.follow(&prefix, &[]), Err(CanonicalError::Network));
    assert_eq!(trees.follow(&later, &w.a.blocks(5, 7)), Err(CanonicalError::Network));
    assert_eq!(trees, before);
    follow_ok(&mut trees, &w.a_proof, &w.a.blocks(5, 7));
}

#[test]
fn a_spend_only_on_a_disconnected_block_shows_unspent_again() {
    let w = world();
    let mut trees = CanonicalTrees::genesis(w.genesis_hash());
    assert_eq!(follow_ok(&mut trees, &w.prefix_proof, &w.prefix.blocks(1, FORK)), Followed::Extended { connected: 4 });
    assert!(matches!(trees.marker_status(&w.marker), MarkerStatus::Unspent { .. }));

    // A: the spend.
    assert_eq!(follow_ok(&mut trees, &w.a_proof, &w.a.blocks(5, 7)), Followed::Extended { connected: 3 });
    assert_eq!((trees.tip_height(), trees.tip_hash()), (7, w.a.hash(7)));
    assert_eq!(tree_roots(&trees), header_roots(w.a.roots(7)));
    let MarkerStatus::Spent { appended: Some(3), witness } = trees.marker_status(&w.marker) else {
        panic!("spent on A");
    };
    let old_spend = witness.to_bytes();
    let a_root = trees.marker_set().root();
    assert_eq!(
        verify_marker_membership(&a_root, &old_spend, w.marker.as_bytes()),
        Ok(SpentMarker { position: 1, appended: Some(3) })
    );
    assert!(matches!(w.restore_on(&w.a, &trees), Current::None));

    // B, heavier: A's blocks are disconnected and B's connected.
    assert_eq!(
        follow_ok(&mut trees, &w.b_proof, &w.b.blocks(5, 8)),
        Followed::Reorganised { ancestor_height: FORK, disconnected: w.a.hashes(5, 7), connected: 4 }
    );
    assert_eq!((trees.tip_height(), trees.tip_hash()), (8, w.b.hash(8)));
    for height in 0..=8 {
        assert_eq!(trees.hash_at(height), Some(w.b.hash(height)), "height {height}");
    }

    // Every root is the new branch's, as a wallet that never saw A builds
    // them.
    assert_eq!(tree_roots(&trees), header_roots(w.b.roots(8)));
    let fresh = w.trees_on(&w.b, &w.b_proof);
    assert_eq!(tree_roots(&trees), tree_roots(&fresh));
    assert_eq!(trees.next_coin_position(), 4);

    // The coin shows unspent again, with an absence witness under B's root,
    // and A's membership witness no longer holds.
    let MarkerStatus::Unspent { witness } = trees.marker_status(&w.marker) else {
        panic!("the spend was only on A");
    };
    let b_root = trees.marker_set().root();
    assert_ne!(b_root, a_root);
    assert_eq!(verify_marker_absence(&b_root, &witness.to_bytes(), w.marker.as_bytes()), Ok(()));
    assert_eq!(verify_marker_membership(&b_root, &old_spend, w.marker.as_bytes()), Err(WitnessError::Root));
    // A's remainder entry is gone from the lookup index: number 1 is absent.
    let number_1 = key_lookup_tag(&key(), 1);
    assert!(trees.lookup_index().membership_witness(&number_1, 3).is_none());
    let lookup = trees.lookup_index().lookup_witness(&number_1).unwrap().to_bytes();
    let lookup_root = trees.lookup_index().root();
    assert_eq!(verify_lookup(LookupTree::Coin, &lookup_root, &lookup, &number_1), Ok(LookupAnswer::Absent));
    // Restore over B finds the coin current again.
    let Current::One(found) = w.restore_on(&w.b, &trees) else {
        panic!("the coin is current on B");
    };
    assert_eq!(found.marker, w.marker);

    // The keep-up check on B's proof agrees: A's witness is refused, B's
    // says unspent from any snapshot.
    let replayed = KeepUpAnswer { marker_witness: old_spend.clone(), ..w.b.answer(8, &w.marker) };
    assert_eq!(status(w, &w.b_proof, &replayed), Err(KeepUpError::Witness(WitnessError::Root)));
    for snapshot in 3..=8 {
        assert_eq!(status(w, &w.b_proof, &w.b.answer(snapshot, &w.marker)), Ok(KeepUpStatus::Unspent), "{snapshot}");
    }
    // A's later lists do not pass under B's headers.
    let crossed = KeepUpAnswer { later_blocks: w.a.lists(5, 7), ..w.b.answer(FORK, &w.marker) };
    assert_eq!(status(w, &w.b_proof, &crossed), Err(KeepUpError::LaterBlocks { expected: 4, got: 3 }));
    let mut crossed = w.b.answer(FORK, &w.marker);
    crossed.later_blocks[0] = w.a.lists(5, 5).remove(0);
    assert_eq!(status(w, &w.b_proof, &crossed), Err(KeepUpError::LookupDigest { height: 5 }));
}

#[test]
fn a_spend_kept_on_the_new_branch_stays_spent() {
    let w = world();
    let mut trees = w.trees_on(&w.a, &w.a_proof);
    assert!(matches!(trees.marker_status(&w.marker), MarkerStatus::Spent { appended: Some(3), .. }));

    // C spends number 0 too, one block later, its remainder at leaf 4.
    assert_eq!(
        follow_ok(&mut trees, &w.c_proof, &w.c.blocks(5, 8)),
        Followed::Reorganised { ancestor_height: FORK, disconnected: w.a.hashes(5, 7), connected: 4 }
    );
    assert_eq!(tree_roots(&trees), header_roots(w.c.roots(8)));
    let MarkerStatus::Spent { appended, witness } = trees.marker_status(&w.marker) else {
        panic!("spent on C");
    };
    assert_eq!(appended, Some(4));
    assert_eq!(
        verify_marker_membership(&trees.marker_set().root(), &witness.to_bytes(), w.marker.as_bytes()),
        Ok(SpentMarker { position: 1, appended: Some(4) })
    );
    assert_eq!(
        status(w, &w.c_proof, &w.c.answer(5, &w.marker)),
        Ok(KeepUpStatus::Spent(SpentAt::LaterBlock { height: 6 }))
    );
    assert_eq!(
        status(w, &w.c_proof, &w.c.answer(6, &w.marker)),
        Ok(KeepUpStatus::Spent(SpentAt::Snapshot { set_position: 1, appended: Some(4) }))
    );
}

#[test]
fn a_lighter_or_equal_branch_is_not_followed() {
    let w = world();
    let mut trees = w.trees_on(&w.b, &w.b_proof);
    let before = trees.clone();
    assert_eq!(follow_ok(&mut trees, &w.a_proof, &w.a.blocks(5, 7)), Followed::KeptHeavier { ancestor_height: FORK });
    // Equal work: the first seen stays.
    assert_eq!(follow_ok(&mut trees, &w.d_proof, &w.d.blocks(5, 8)), Followed::KeptHeavier { ancestor_height: FORK });
    assert_eq!(trees, before);
    assert!(matches!(trees.marker_status(&w.marker), MarkerStatus::Unspent { .. }));

    // A proof of the trees' own tip, or behind it, changes nothing.
    assert_eq!(follow_ok(&mut trees, &w.b_proof, &[]), Followed::Unchanged);
    assert_eq!(follow_ok(&mut trees, &w.prefix_proof, &[]), Followed::Unchanged);
    assert_eq!(trees, before);
    // And the long branch extends it.
    assert_eq!(follow_ok(&mut trees, &w.b_long_proof, &w.b_long.blocks(9, 12)), Followed::Extended { connected: 4 });
    assert_eq!(tree_roots(&trees), header_roots(w.b_long.roots(12)));
}

#[test]
fn a_refused_follow_changes_nothing() {
    let w = world();
    let trees = w.trees_on(&w.a, &w.a_proof);
    let try_follow = |proof: &ProvenChain, blocks: &[CanonicalBlock]| {
        let mut copy = trees.clone();
        let result = copy.follow(proof, blocks);
        // Nothing changes on a refusal, the disconnection included.
        assert_eq!(copy, trees, "{result:?}");
        assert!(matches!(copy.marker_status(&w.marker), MarkerStatus::Spent { .. }));
        result
    };

    // A block missing, or out of order.
    let mut missing = w.b.blocks(5, 8);
    missing.pop();
    assert_eq!(try_follow(&w.b_proof, &missing), Err(CanonicalError::Blocks { from: 5, to: 8 }));
    let mut swapped = w.b.blocks(5, 8);
    swapped.swap(1, 2);
    assert_eq!(try_follow(&w.b_proof, &swapped), Err(CanonicalError::Blocks { from: 5, to: 8 }));

    // A block that is not the proof's header: another branch's.
    let mut foreign = w.b.blocks(5, 8);
    foreign[0] = w.d.blocks(5, 5).remove(0);
    assert_eq!(try_follow(&w.b_proof, &foreign), Err(CanonicalError::BlockHash { height: 5 }));

    // The last block's list changed: refused after the others were
    // connected, and still nothing changes.
    let mut tampered = w.b.blocks(5, 8);
    tampered[3].list.coin_markers.push([0x99; 32]);
    tampered[3].appended.push(None);
    assert_eq!(try_follow(&w.b_proof, &tampered), Err(CanonicalError::LookupDigest { height: 8 }));

    // A coin leaf that is not the one the header's coin tree holds.
    let mut leaf = w.b.blocks(5, 8);
    leaf[0].coin_leaves[0] = coin(0xee);
    assert_eq!(try_follow(&w.b_proof, &leaf), Err(CanonicalError::Root { height: 5, root: TreeRoot::CoinTree }));

    // An appended position the header's marker set does not hold.
    let mut appended = w.c.blocks(5, 8);
    appended[1].appended[0] = Some(9);
    assert_eq!(
        try_follow(&w.c_proof, &appended),
        Err(CanonicalError::Root { height: 6, root: TreeRoot::CoinMarker })
    );

    // A coin leaf too many for the list.
    let mut extra = w.b.blocks(5, 8);
    extra[0].coin_leaves.push(coin(0xef));
    assert_eq!(try_follow(&w.b_proof, &extra), Err(CanonicalError::Counts { height: 5 }));

    // The honest blocks are followed.
    let mut copy = trees.clone();
    assert!(matches!(follow_ok(&mut copy, &w.b_proof, &w.b.blocks(5, 8)), Followed::Reorganised { .. }));
}

#[test]
fn a_fork_out_of_reach_is_refused() {
    let w = world();
    // Two blocks kept above the checkpoint.
    let mut trees = CanonicalTrees::with_window(w.genesis_hash(), 2);
    follow_ok(&mut trees, &w.prefix_proof, &w.prefix.blocks(1, FORK));
    assert_eq!(trees.checkpoint_height(), 2);
    follow_ok(&mut trees, &w.a_proof, &w.a.blocks(5, 7));
    assert_eq!(trees.checkpoint_height(), 5);
    assert_eq!(trees.hash_at(4), None);
    // The trees folded into the checkpoint still reach every root.
    assert_eq!(tree_roots(&trees), header_roots(w.a.roots(7)));
    assert!(matches!(trees.marker_status(&w.marker), MarkerStatus::Spent { appended: Some(3), .. }));

    // B forks at 4, below the checkpoint at 5: refused, and nothing changes.
    let before = trees.clone();
    assert_eq!(
        trees.follow(&w.b_proof, &w.b.blocks(5, 8)),
        Err(CanonicalError::TooDeep { checkpoint_height: 5 })
    );
    assert_eq!(trees, before);

    // The design's window of 64 follows the same reorganisation.
    let mut wide = w.trees_on(&w.a, &w.a_proof);
    assert_eq!(wide.checkpoint_height(), 0);
    assert!(matches!(follow_ok(&mut wide, &w.b_proof, &w.b.blocks(5, 8)), Followed::Reorganised { .. }));

    // A proof whose linked headers start above the trees' tip.
    let mut genesis = CanonicalTrees::genesis(w.genesis_hash());
    assert_eq!(genesis.follow(&w.a_proof, &w.a.blocks(1, 7)), Err(CanonicalError::NoCommonHeader));
    let mut at_prefix = CanonicalTrees::genesis(w.genesis_hash());
    follow_ok(&mut at_prefix, &w.prefix_proof, &w.prefix.blocks(1, FORK));
    assert_eq!(
        at_prefix.follow(&w.b_long_proof, &w.b_long.blocks(5, 12)),
        Err(CanonicalError::NoCommonHeader)
    );
}

#[test]
fn a_failed_switch_at_the_checkpoint_restores_every_witness_and_can_be_retried() {
    let w = world();
    for window in [3, 4, 5, 64] {
        let mut trees = CanonicalTrees::with_window(w.genesis_hash(), window);
        follow_ok(&mut trees, &w.prefix_proof, &w.prefix.blocks(1, FORK));
        follow_ok(&mut trees, &w.a_proof, &w.a.blocks(FORK + 1, 7));
        let before = trees.clone();
        let roots = tree_roots(&trees);
        let witnesses = |trees: &CanonicalTrees| {
            let index = trees.lookup_index();
            let markers = trees.marker_set();
            let paths: Vec<_> = (0..index.len()).map(|i| index.witness_at(i).unwrap().to_bytes()).collect();
            let spends: Vec<_> = (0..markers.len()).map(|i| markers.witness_at(i).unwrap().to_bytes()).collect();
            (paths, spends, trees.marker_status(&w.unrelated))
        };
        let expected = witnesses(&trees);

        // C moves the spend one position later. Fail after inserting it,
        // then again after checking all three of the changed roots.
        let mut wrong_position = w.c.blocks(5, 8);
        wrong_position[1].appended[0] = Some(3);
        let mut wrong_last = w.c.blocks(5, 8);
        wrong_last[3].hash[0] ^= 1;
        for bad in [&wrong_position, &wrong_last, &wrong_position] {
            assert!(trees.follow(&w.c_proof, bad).is_err());
            assert_eq!(trees, before);
            assert_eq!(tree_roots(&trees), roots);
            assert_eq!(witnesses(&trees), expected);
        }

        assert_eq!(
            follow_ok(&mut trees, &w.c_proof, &w.c.blocks(5, 8)),
            Followed::Reorganised { ancestor_height: FORK, disconnected: w.a.hashes(5, 7), connected: 4 }
        );
        let mut fresh = CanonicalTrees::with_window(w.genesis_hash(), window);
        follow_ok(&mut fresh, &w.prefix_proof, &w.prefix.blocks(1, FORK));
        follow_ok(&mut fresh, &w.c_proof, &w.c.blocks(5, 8));
        assert_eq!(trees, fresh);
        assert_eq!(tree_roots(&trees), header_roots(w.c.roots(8)));
        assert_eq!(witnesses(&trees), witnesses(&fresh));
        assert_eq!(trees.checkpoint_height(), 8u64.saturating_sub(window));
        for h in trees.checkpoint_height()..=8 {
            assert_eq!(trees.hash_at(h), Some(w.c.hash(h)));
        }
    }
}

#[test]
fn failed_extension_restores_cached_paths_and_can_be_retried() {
    let w = world();
    let mut trees = CanonicalTrees::genesis(w.genesis_hash());
    follow_ok(&mut trees, &w.prefix_proof, &w.prefix.blocks(1, FORK));
    let roots = tree_roots(&trees);
    let status = trees.marker_status(&w.marker);
    let before = trees.clone();
    let mut blocks = w.a.blocks(FORK + 1, 7);
    // Fail only after the first block has changed all three trees and the
    // new roots have already been checked and cached.
    blocks.last_mut().unwrap().hash[0] ^= 1;
    assert_eq!(
        trees.follow(&w.a_proof, &blocks),
        Err(CanonicalError::BlockHash { height: 7 })
    );
    assert_eq!(trees, before);
    assert_eq!(tree_roots(&trees), roots);
    assert_eq!(trees.marker_status(&w.marker), status);
    follow_ok(&mut trees, &w.a_proof, &w.a.blocks(FORK + 1, 7));
    assert_eq!(tree_roots(&trees), header_roots(w.a.roots(7)));
    assert!(matches!(trees.marker_status(&w.marker), MarkerStatus::Spent { .. }));
}

#[test]
fn holding_uses_the_settled_data_root_and_current_branch_marker_root() {
    let w = world();
    let context = |proof: &ProvenChain, height| proof.data_hold_context(height, [1; 32], [2; 32], [3; 32]);
    let a = context(&w.a_proof, FORK).unwrap();
    let b = context(&w.b_proof, FORK).unwrap();
    assert_eq!(a.type_tag, ghost_proofs::DATA_V2);
    assert_eq!((a.verifier, a.challenge, a.cf), ([1; 32], [2; 32], [3; 32]));
    assert_eq!(a.root, [FORK as u8; 32]);
    assert_eq!(b.root, a.root);
    assert_eq!(a.marker_set_root, [0xa7; 32]);
    assert_eq!(b.marker_set_root, [0xb8; 32]);
    assert_eq!(context(&w.a_proof, 5).unwrap().root, [5; 32]);
    for height in [1, 6, 7, 8, u64::MAX] {
        assert_eq!(context(&w.a_proof, height), None);
    }
}

#[test]
fn data_spends_match_the_checked_branch_and_the_spec_absence_path() {
    use ghost_client::{DataMarkerError, DataMarkerStatus, lookup::InsertError};

    // Published marker-set vectors, including a later spend with a smaller
    // value. Their links and their positions have different orders.
    let field = |name: &str, key: &str| {
        let spec = include_str!("../../docs/spec/05-trees-and-headers.md");
        let (_, body) = spec.split_once(&format!("\n[{name}]\n")).unwrap();
        body.lines()
            .take_while(|line| !line.is_empty())
            .find_map(|line| line.strip_prefix(&format!("{key} = ")))
            .unwrap()
    };
    let bytes = |s: &str| -> Vec<u8> {
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    };
    let word = |s: &str| -> [u8; 32] { bytes(s).try_into().unwrap() };
    let two = "marker-set-two-markers";
    let spends: Vec<_> = field(two, "markers").split_whitespace().map(word).collect();
    let marker = Marker::from_bytes(word(field("marker-set-absence", "marker")));

    let mut branch = Branch::genesis();
    let mut sampler = HeaderSampler::new(
        &branch.drafts[0].rlp(),
        CHAIN,
        SampleSettings {
            tail_headers: TAIL,
            check: HeaderCheck::Sampled {
                attacker_ratio: 0.5,
                assurance_bits: 4.0,
            },
        },
    )
    .unwrap();
    let mut rng = StdRng::seed_from_u64(0x6d61_726b);
    let mut extend = |chain: &mut Branch, id: u8, vector: &str| {
        chain.empty(id, 1);
        let tip = chain.drafts.last_mut().unwrap();
        tip.data_markers = word(field(vector, "root"));
        chain.blocks.last_mut().unwrap().hash = tip.hash();
        prove(&mut sampler, chain, &mut rng)
    };
    let empty = extend(&mut branch, 1, "marker-set-empty");
    let one = extend(&mut branch, 1, "marker-set-one-marker");
    let other = extend(&mut branch.clone(), 2, "marker-set-one-marker");
    let both = extend(&mut branch, 1, two);

    let check_absent = |chain: &ProvenChain, n: usize, marker: &Marker| {
        let set = chain.check_data_markers(&spends[..n]).unwrap();
        let DataMarkerStatus::Unspent { witness } = set.status_at(chain, marker).unwrap() else {
            panic!("expected an unused marker");
        };
        assert!(witness.low_value < *marker.as_bytes());
        assert!(witness.low_next_value == [0; 32] || marker.as_bytes() < &witness.low_next_value);
        witness
    };
    assert_eq!(check_absent(&empty, 0, &marker).position, 0);
    assert_eq!(check_absent(&one, 1, &marker).position, 0);
    assert_eq!(check_absent(&both, 2, &Marker::from_bytes([1; 32])).position, 0);
    assert_eq!(check_absent(&both, 2, &Marker::from_bytes([0xff; 32])).position, 1);
    let witness = check_absent(&both, 2, &marker);
    let mut encoded = Vec::new();
    encoded.extend(witness.low_value);
    encoded.extend(witness.low_next_value);
    encoded.extend(witness.low_next_index);
    encoded.extend(ghost_client::lookup::position_bytes(witness.position).unwrap());
    encoded.extend(witness.siblings.concat());
    assert_eq!(encoded, bytes(field("marker-set-absence", "absence")));
    assert_eq!(witness.root(), Some(word(field(two, "root"))));
    assert_eq!(
        both.data_hold_context(1, [1; 32], [2; 32], [3; 32])
            .unwrap()
            .marker_set_root,
        witness.root().unwrap()
    );

    let set = both.check_data_markers(&spends).unwrap();
    for (i, value) in spends.iter().enumerate() {
        let marker = Marker::from_bytes(*value);
        assert!(
            matches!(set.status_at(&both, &marker), Ok(DataMarkerStatus::Spent { position }) if position == i as u64 + 1)
        );
    }
    assert!(matches!(
        set.status_at(&both, &Marker::from_bytes([0; 32])),
        Err(DataMarkerError::Invalid(InsertError::ZeroKey))
    ));
    let first = one.check_data_markers(&spends[..1]).unwrap();
    for tip in [&both, &other] {
        assert!(matches!(first.status_at(tip, &marker), Err(DataMarkerError::WrongTip)));
    }
    let second = Marker::from_bytes(spends[1]);
    let alternative = other.check_data_markers(&spends[..1]).unwrap();
    assert!(matches!(
        alternative.status_at(&other, &second),
        Ok(DataMarkerStatus::Unspent { .. })
    ));
    assert!(matches!(set.status_at(&other, &second), Err(DataMarkerError::WrongTip)));
    assert!(matches!(
        both.check_data_markers(&spends[..1]),
        Err(DataMarkerError::Root)
    ));
    assert!(matches!(one.check_data_markers(&spends), Err(DataMarkerError::Root)));
    assert!(matches!(
        both.check_data_markers(&[spends[1], spends[0]]),
        Err(DataMarkerError::Root)
    ));
    assert!(matches!(
        both.check_data_markers(&[spends[0]; 2]),
        Err(DataMarkerError::Invalid(InsertError::Duplicate))
    ));
    assert!(matches!(
        both.check_data_markers(&[[0; 32]]),
        Err(DataMarkerError::Invalid(InsertError::ZeroKey))
    ));
}

/// Run in release mode to measure the cost of following a small fork after
/// a large common history. Fixture creation and seal checks are not timed.
#[test]
#[ignore = "release-mode canonical tree timing"]
fn branch_change_cost() {
    use std::time::Instant;

    let mut prefix = Branch::genesis();
    let size = 32_768u64;
    let mut batch = Contents::default();
    for i in 0..size {
        let mut bytes = [0; 32];
        bytes[..8].copy_from_slice(&(i + 1).wrapping_mul(0x9e3779b97f4a7c15).to_be_bytes());
        batch.coins.push((bytes[..16].try_into().unwrap(), Commitment::from_bytes(bytes)));
        batch.spends.push((bytes, Some(i)));
    }
    prefix.push(1, batch);
    prefix.empty(1, FORK - 1);
    let mut a = prefix.clone();
    let mut b = prefix.clone();
    for (branch, id, len) in [(&mut a, 0xa0, 3), (&mut b, 0xb0, 4)] {
        for i in 0..len {
            let byte = id + i;
            branch.push(id, Contents {
                coins: vec![(tag(id), coin(byte))],
                spends: vec![([byte; 32], Some(size + u64::from(i)))],
            });
        }
    }

    let mut sampler = HeaderSampler::new(
        &prefix.drafts[0].rlp(),
        CHAIN,
        SampleSettings { tail_headers: TAIL, check: HeaderCheck::Sampled { attacker_ratio: 0.5, assurance_bits: 4.0 } },
    )
    .unwrap();
    let mut rng = StdRng::seed_from_u64(0x666f_726b);
    let p_proof = prove(&mut sampler, &prefix, &mut rng);
    let a_proof = prove(&mut sampler, &a, &mut rng);
    let b_proof = prove(&mut sampler, &b, &mut rng);
    drop(sampler);
    let initial = prefix.blocks(1, FORK);
    let old = a.blocks(FORK + 1, a.tip());
    let new = b.blocks(FORK + 1, b.tip());
    let old_roots = header_roots(a.roots(a.tip()));
    let new_roots = header_roots(b.roots(b.tip()));
    let mut invalid = new.clone();
    invalid.last_mut().unwrap().coin_leaves[0] = coin(0xee);
    let genesis = prefix.hash(0);
    drop((prefix, a, b));

    let start = Instant::now();
    let mut trees = CanonicalTrees::with_window(genesis, 3);
    follow_ok(&mut trees, &p_proof, &initial);
    follow_ok(&mut trees, &a_proof, &old);
    let build = start.elapsed();
    assert_eq!(trees.checkpoint_height(), FORK);
    assert_eq!(tree_roots(&trees), old_roots);

    let start = Instant::now();
    for _ in 0..32 {
        assert_eq!(
            trees.follow(&b_proof, &invalid),
            Err(CanonicalError::Root { height: 8, root: TreeRoot::CoinTree })
        );
    }
    let refused = start.elapsed();
    let start = Instant::now();
    assert_eq!(tree_roots(&trees), old_roots);
    let restored = start.elapsed();
    let start = Instant::now();
    assert!(matches!(follow_ok(&mut trees, &b_proof, &new), Followed::Reorganised { .. }));
    let accepted = start.elapsed();
    assert_eq!(tree_roots(&trees), new_roots);
    assert_eq!(trees.checkpoint_height(), FORK + 1);
    println!(
        "pairs={size} build_us={} refused_us={} restored_us={} accepted_us={} roots={:02x?}",
        build.as_micros(), refused.as_micros(), restored.as_micros(), accepted.as_micros(), new_roots
    );
}
