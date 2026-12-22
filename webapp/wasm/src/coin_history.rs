//! Incremental recovery on the public network. A frame is the public
//! portion of one block, derived only after checking its receipt root.
//! Check the full public history first, then accept exactly those batches
//! for local note opening. No key is saved between calls.

use super::{
    COIN_ANCESTOR, CoinAncestor, Input, LEAF_RECORD_BYTES, SALT_RECORD_BYTES, byte_strings,
    byte_strings_up_to, chain, check_block_receipts, coin_out, keccak256, key, leaf_record,
    push_salt, receipt_header, run, scan_coin_notes,
};
use ghost_client::receipts::CoinRecord;
use ghost_client::restore::CoinStreamTree;
use ghost_client::{CoinMarkerSet, MAX_TREE_LEAVES, SETTLE_DEPTH};
use std::collections::{BTreeMap, VecDeque};

type Hash = [u8; 32];
const RECORD: usize = 8 + LEAF_RECORD_BYTES + SALT_RECORD_BYTES + 32;
const SALT: usize = 8 + LEAF_RECORD_BYTES;
const VALUE: usize = SALT + SALT_RECORD_BYTES;
const _: () = assert!(RECORD == 469);

// The same single-caller rule as CHAIN in the parent module applies.
// An authenticated public block needs only its digest here, regardless
// of how many notes the caller keeps in its session cache.
static mut FRAMES: BTreeMap<Hash, Hash> = BTreeMap::new();
static mut SCAN: Option<Scan> = None;

pub(super) fn clear() {
    // SAFETY: only the main worker calls the chain reset export.
    unsafe {
        SCAN = None;
        FRAMES.clear();
    }
}

/// Input as in ghost_receipts_add. Each output row is a counted frame
/// containing height, hash, parent, coin and marker roots and the ordered
/// appends. A commit carries a salt and value, a spend carries its marker.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_coin_frames(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let count = input.count()?;
        if count == 0 || count > CoinAncestor::MAX_HEADERS {
            return Err("invalid number of receipt blocks".into());
        }
        let mut out = (count as u32).to_be_bytes().to_vec();
        for _ in 0..count {
            let n = input.count()?;
            let header = input.take(n)?;
            let receipts = byte_strings(input)?;
            let (fields, root) = receipt_header(header)
                .map_err(|e| format!("a block header does not decode: {e:?}"))?;
            let checked = check_block_receipts(&receipts, &root)
                .map_err(|e| format!("the receipts of block {}: {e}", fields.number))?;
            let roots = ghost_client::HeaderRoots::from_header(header)
                .map_err(|e| format!("a block header does not decode: {e:?}"))?;
            let size = out.len();
            out.extend_from_slice(&[0; 4]);
            let start = out.len();
            out.extend_from_slice(&fields.number.to_be_bytes());
            out.extend_from_slice(&fields.hash);
            out.extend_from_slice(&fields.parent_hash);
            out.extend_from_slice(&roots.coin_tree_root);
            out.extend_from_slice(&roots.coin_marker_root);
            out.extend_from_slice(&(checked.records().len() as u32).to_be_bytes());
            for record in checked.records() {
                let leaf = record.appended();
                out.extend_from_slice(&leaf.tree_index.to_be_bytes());
                out.extend_from_slice(&leaf.position.to_be_bytes());
                out.extend_from_slice(leaf.leaf.as_bytes());
                out.extend_from_slice(&leaf.note);
                push_salt(&mut out, leaf.salt.as_ref());
                out.extend_from_slice(match record {
                    CoinRecord::Commit { v, .. } => v,
                    CoinRecord::Reveal { marker, .. } => marker.as_bytes(),
                });
            }
            let data = &out[start..];
            let digest = keccak256(data);
            let length = u32::try_from(data.len()).map_err(|_| "a coin frame is too long")?;
            out[size..start].copy_from_slice(&length.to_be_bytes());
            // SAFETY: only this worker inserts public frame digests.
            unsafe { FRAMES.insert(fields.hash, digest) };
        }
        Ok(out)
    })
}

struct Frame<'a> {
    height: u64,
    hash: Hash,
    parent: Hash,
    root: Hash,
    marker_root: Hash,
    rows: &'a [[u8; RECORD]],
}

impl<'a> Frame<'a> {
    fn read(bytes: &'a [u8]) -> Result<Self, String> {
        let mut input = Input { bytes, at: 0 };
        let frame = Self {
            height: input.u64()?,
            hash: input.array()?,
            parent: input.array()?,
            root: input.array()?,
            marker_root: input.array()?,
            rows: input.record_slice()?,
        };
        input.end()?;
        Ok(frame)
    }
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_be_bytes(bytes[..4].try_into().expect("fixed-length frame field"))
}

fn commitment(row: &[u8; RECORD]) -> Hash {
    row[8..40].try_into().expect("fixed-length coin")
}

struct Tree {
    index: u32,
    edge: CoinStreamTree,
}

impl Tree {
    fn empty() -> Self {
        Self {
            index: 0,
            edge: CoinStreamTree::new(),
        }
    }

    // A full tree stays current through quiet blocks. Only the first
    // append of a later block can advance the index.
    fn next_block(&mut self, frame: &Frame) -> Result<(), String> {
        if self.edge.count() == MAX_TREE_LEAVES && !frame.rows.is_empty() {
            self.index = self
                .index
                .checked_add(1)
                .ok_or("coin tree index overflow")?;
            self.edge = CoinStreamTree::new();
        }
        Ok(())
    }

    fn add(&mut self, row: &[u8; RECORD], track: bool) -> Result<u64, String> {
        if word(row) != self.index {
            return Err("a coin append is outside its tree".into());
        }
        let pos = word(&row[4..]);
        let at = ghost_client::global_position(u64::from(self.index), pos)
            .ok_or("a coin append names an invalid position")?;
        self.edge.push(pos, commitment(row), track)?;
        Ok(at)
    }

    fn check(&mut self, f: &Frame) -> Result<(), String> {
        if self.edge.root() != f.root {
            return Err(format!(
                "the coin tree differs from the header of block {}",
                f.height
            ));
        }
        Ok(())
    }
}

struct Scan {
    first: (u64, Hash),
    start: Hash,
    tip: (u64, Hash),
    last: Option<(u64, Hash)>,
    passed_start: bool,
    tree: Tree,
    markers: CoinMarkerSet,
    batches: VecDeque<Hash>,
    // None during public verification. Once sealed this is the tree
    // index at the tip, even when the settled block is on an older tree.
    current: Option<u32>,
    chain_id: Option<u64>,
}

impl Scan {
    fn begin(height: u64, hash: Hash) -> Result<Self, String> {
        let chain = chain()?;
        let start = chain.start_hash();
        let empty = if start == hash {
            chain
                .pristine_coins(height, hash)
                .map_err(|e| e.to_string())?
        } else {
            // SAFETY: starting the chain clears the single-worker cursor.
            unsafe { COIN_ANCESTOR.as_ref() }
                .is_some_and(|a| a.height() == height && a.hash() == hash && a.pristine())
        };
        if !empty {
            return Err("the coin history lacks a checked empty start".into());
        }
        Ok(Self {
            first: (height, hash),
            start,
            tip: (chain.best_height(), chain.best_hash()),
            last: None,
            passed_start: false,
            tree: Tree::empty(),
            markers: CoinMarkerSet::new(),
            batches: VecDeque::new(),
            current: None,
            chain_id: None,
        })
    }

    fn verify(&mut self, bytes: &[u8]) -> Result<Vec<u8>, String> {
        if self.current.is_some() {
            return Err("the coin history is already sealed".into());
        }
        let mut input = Input { bytes, at: 0 };
        let frames = byte_strings_up_to(&mut input, CoinAncestor::MAX_HEADERS)?;
        input.end()?;
        if frames.is_empty() {
            return Err("no coin frames to check".into());
        }
        let mut out = (frames.len() as u32).to_be_bytes().to_vec();
        for raw in frames {
            let f = Frame::read(raw)?;
            // SAFETY: the single worker does not modify the map during a scan.
            if unsafe { FRAMES.get(&f.hash) } != Some(&keccak256(raw)) {
                return Err("the coin frame differs from its checked receipts".into());
            }
            let follows = match self.last {
                None => self.first == (f.height, f.hash) && f.rows.is_empty(),
                Some((height, hash)) => height.checked_add(1) == Some(f.height) && hash == f.parent,
            };
            if !follows || f.height > self.tip.0 {
                return Err("the coin receipts do not form a continuous chain".into());
            }
            self.passed_start |= f.hash == self.start;
            self.tree.next_block(&f)?;
            for row in f.rows {
                let at = self.tree.add(row, false)?;
                if row[SALT] == 0 {
                    let marker = row[VALUE..].try_into().expect("fixed-length marker");
                    self.markers
                        .insert(marker, Some(at))
                        .map_err(|e| e.to_string())?;
                }
            }
            self.tree.check(&f)?;
            if self.markers.root() != f.marker_root {
                return Err(format!(
                    "the spent markers differ from the header of block {}",
                    f.height
                ));
            }
            self.last = Some((f.height, f.hash));
            out.extend_from_slice(&self.tree.index.to_be_bytes());
            out.extend_from_slice(&self.tree.edge.count().to_be_bytes());
        }
        self.batches.push_back(keccak256(bytes));
        Ok(out)
    }

    fn seal(&mut self) -> Result<Vec<u8>, String> {
        if self.current.is_some() || !self.passed_start || self.last != Some(self.tip) {
            return Err(
                "the coin history does not reach the selected tip through the checkpoint".into(),
            );
        }
        self.current = Some(self.tree.index);
        self.tree = Tree::empty();
        Ok(Vec::new())
    }

    // Authenticate the entire ordered batch again before trying a key.
    // One note key suffices per block. Only unspent matches can need
    // siblings, and a match never changes the set of requested blocks.
    fn open(&mut self, input: &mut Input) -> Result<Vec<u8>, String> {
        let current = self.current.ok_or("the coin history is not sealed")?;
        let chain_id = input.u64()?;
        if self.chain_id.get_or_insert(chain_id) != &chain_id {
            return Err("the chain identifier changed during recovery".into());
        }
        let text = input.text()?;
        let bytes = input.rest();
        if self.batches.pop_front() != Some(keccak256(bytes)) {
            return Err("the coin frames changed after verification".into());
        }
        let mut data = Input { bytes, at: 0 };
        let frames = byte_strings_up_to(&mut data, CoinAncestor::MAX_HEADERS)?;
        data.end()?;
        let key = key(text)?;
        let mut out = vec![0; 4];
        // Every opened coin is still reported in its own batch. Only
        // the most recent unspent coin can be selected for a reveal.
        let mut saved = None;
        let mut matches = 0u32;
        for raw in frames {
            let f = Frame::read(raw)?;
            self.tree.next_block(&f)?;
            let earlier = self.tree.index < current;
            let settled = self.tip.0.checked_sub(SETTLE_DEPTH);
            let eligible = earlier || settled.is_some_and(|height| f.height <= height);
            if !f.rows.is_empty() {
                let leaves = f.rows.iter().map(|row| {
                    // The frame was made here from checked receipt records.
                    let salt = row[SALT..VALUE].try_into().expect("fixed-length salt");
                    (word(&row[4..]), leaf_record(&row[8..SALT], salt))
                });
                let mut opened = scan_coin_notes(&key, chain_id, self.tree.index, leaves)
                    .filter_map(Result::ok)
                    .peekable();
                for row in f.rows {
                    let mut track = false;
                    if let Some(coin) = opened.next_if(|c| c.position == word(&row[4..])) {
                        let spent = self.markers.contains(coin.marker.as_bytes());
                        coin_out(&mut out, &coin, spent);
                        matches = matches.checked_add(1).ok_or("too many matches")?;
                        if !spent {
                            saved = None;
                            track = eligible;
                        }
                    }
                    self.tree.add(row, track)?;
                }
                if opened.next().is_some() {
                    return Err("a recovered position differs from its receipt".into());
                }
            }
            self.tree.check(&f)?;
            // A completed earlier tree uses its final root. The tip tree
            // uses exactly the settled root even when more leaves follow.
            let freeze = if earlier {
                self.tree.edge.count() == MAX_TREE_LEAVES && !f.rows.is_empty()
            } else {
                settled == Some(f.height)
            };
            if freeze {
                if let Some((position, path)) = self.tree.edge.take_path() {
                    saved = Some((self.tree.index, position, path));
                }
            }
        }
        out[..4].copy_from_slice(&matches.to_be_bytes());
        out.extend_from_slice(&u32::from(saved.is_some()).to_be_bytes());
        if let Some((tree, position, path)) = saved {
            out.extend_from_slice(&tree.to_be_bytes());
            out.extend_from_slice(&position.to_be_bytes());
            out.extend_from_slice(path.as_flattened());
        }
        Ok(out)
    }
}

// Remove a partial scan on any error. The public frames can be reused
// after a fresh selection. Only a successful finish completes a scan.
fn advance(
    keep: bool,
    update: impl FnOnce(&mut Scan) -> Result<Vec<u8>, String>,
) -> Result<Vec<u8>, String> {
    // SAFETY: exclusive worker, no re-entry during a synchronous call.
    let mut scan = unsafe { SCAN.take() }.ok_or("no active coin history")?;
    let chain = chain()?;
    if scan.tip != (chain.best_height(), chain.best_hash()) || scan.start != chain.start_hash() {
        return Err("the selected tip changed during recovery".into());
    }
    let result = update(&mut scan)?;
    if keep {
        // SAFETY: still the only caller and no references escape.
        unsafe { SCAN = Some(scan) };
    }
    Ok(result)
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_begin_coins(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        // SAFETY: starting a new attempt discards all partial history.
        unsafe { SCAN = None };
        let height = input.u64()?;
        let hash = input.array()?;
        input.end()?;
        let scan = Scan::begin(height, hash)?;
        // SAFETY: only the main worker accesses the scan.
        unsafe { SCAN = Some(scan) };
        Ok(Vec::new())
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_verify_coins(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| advance(true, |s| s.verify(input.rest())))
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_seal_coins(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        advance(true, |s| {
            input.end()?;
            s.seal()
        })
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_open_coins(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| advance(true, |s| s.open(input)))
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_finish_coins(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        advance(false, |s| {
            input.end()?;
            if s.current != Some(s.tree.index) || s.chain_id.is_none() || !s.batches.is_empty() {
                return Err("the coin scan is incomplete".into());
            }
            Ok(Vec::new())
        })
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_discard_coins(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |_| {
        // SAFETY: only the main worker discards an interrupted scan.
        unsafe { SCAN = None };
        Ok(Vec::new())
    })
}
