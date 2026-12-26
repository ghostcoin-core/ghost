//! Checking block receipts against a header's `receiptsRoot`, and the coin
//! and data trees' leaves, notes and spent markers against those receipts (spec 05,
//! section 8, item 5 and "Marker status").
//!
//! Every function here is pure, over bytes the caller fetched in bulk:
//!
//! 1. [`check_block_receipts`] (or [`check_block_receipts_against_header`])
//!    computes the receipts root of a block's receipts, each given as its
//!    consensus encoding (the type byte, then RLP, for a typed receipt), and
//!    compares it with the header's. Only then does it read the coin tree
//!    records out of the receipts' logs, in block and log order, into a
//!    [`CheckedBlock`].
//! 2. [`check_leaves`] compares a downloaded run of leaves and notes with the
//!    records of the checked blocks: the same positions, leaves and note
//!    bytes, with no position missing, repeated, reordered or invented.
//! 3. [`check_markers`] compares a downloaded spent-marker list with the
//!    markers of the reveal records: the same markers in the same order.
//!
//! For the data tree, [`crate::ProvenChain::restore_data_from_receipts`]
//! takes the records directly from those receipts.
//!
//! The coin log layout is the node's (ghost-node `docs/private-transactions.md`,
//! "Receipts"). Each of these logs has the coin tree account as address:
//!
//! | Log | Topics | Data |
//! |---|---|---|
//! | salted commit | `K("ghost/commit-receipt/v1")` | tree index (4), position (4), leaf (32), `v` (32), note (380), salt (16) |
//! | reveal, version 1 | `K("ghost/reveal-receipt/v1")`, marker | tree index (4), position (4), remainder (32), note (156), recipient (20), out (32) |
//! | reveal, version 2 | `K("ghost/reveal-receipt/v1")`, marker | tree index (4), position (4), remainder (32), note (380), recipient (20), out (32) |
//!
//! A commit log is 468 bytes: the 380-byte note of note version 3, then the
//! commitment's salt the node appends. The 244-byte log of a commit with a
//! 156-byte note, and the 228-byte log of an unsalted version 1 commit, are
//! refused like any other wrong length. A version 1 reveal log keeps what it
//! has: the 156-byte remainder note the version 1 reveal binds, in 248 bytes;
//! its record holds that note zero-padded to 380 bytes, as the tree stores
//! it. The ordinary reveal of spec 10, section 4 (version `0x0002`) binds a
//! 380-byte note version 3, so its log has the same fields with that note
//! whole, 472 bytes. The node writes both reveal versions under the one
//! topic `K("ghost/reveal-receipt/v1")` and tells them apart by data length
//! (ghost-node `core/ghostpriv/reveal.go`, `revealLogSize` and
//! `revealLogSizeV1`): a 248-byte reveal log is version 1, a 472-byte one
//! version 2, and any other length is refused. No reveal log carries a salt:
//! a remainder's salt is only in its note.
//!
//! Integers are big-endian. Each reader considers logs of its own account.
//!
//! Uncertain means rejected: a receipt that does not decode, a root that
//! differs, a coin tree log whose topics or data length are not exactly the
//! layout above, and a leaf, note or marker that differs from the records, or
//! is missing, repeated, reordered or invented, are each an error. Nothing is
//! skipped.

use core::{borrow::Borrow, fmt};

use crate::commit::{Commitment, Marker, Salt, SALT_BYTES};
use crate::hash::{k, keccak256};
use crate::note::{pad_reveal_note, NOTE_BYTES, REVEAL_NOTE_BYTES};
use crate::restore::TreeLeaf;
use crate::seal::{receipt_header, HeaderError};

/// The coin tree account, the address of every commit and reveal log.
pub const COIN_TREE_ACCOUNT: [u8; 20] = [
    0x67, 0x68, 0x6f, 0x73, 0x74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01,
];
/// The data tree account, shared by data commits, reveals and revocations.
pub const DATA_TREE_ACCOUNT: [u8; 20] = [
    0x67, 0x68, 0x6f, 0x73, 0x74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x02,
];
/// Topic of a data commitment.
pub const TAG_DATA_COMMIT_RECEIPT: &str = "ghost/data-commit-receipt/v1";
/// First topic of a data reveal or revocation. The second is its marker.
pub const TAG_DATA_REVEAL_RECEIPT: &str = "ghost/data-reveal-receipt/v1";
/// Tag of the first topic of a commit log.
pub const TAG_COMMIT_RECEIPT: &str = "ghost/commit-receipt/v1";
/// Tag of the first topic of a reveal log, of either version: the data
/// length tells a version 1 log from a version 2 one.
pub const TAG_REVEAL_RECEIPT: &str = "ghost/reveal-receipt/v1";
/// Tag of the first topic of a policy reveal log (type `0x53`).
pub const TAG_POLICY_REVEAL_RECEIPT: &str = "ghost/policy-reveal-receipt/v1";
/// Data bytes of a salted (version 2) commit log, the only commit log read:
/// tree index, position, leaf, `v`, note, then the commitment's salt.
pub const SALTED_COMMIT_LOG_BYTES: usize = 4 + 4 + 32 + 32 + NOTE_BYTES + SALT_BYTES;

const _: () = assert!(SALTED_COMMIT_LOG_BYTES == 468);
/// Data bytes of a version 1 reveal log: tree index, position, remainder,
/// the 156-byte remainder note of the version 1 reveal, recipient, out.
pub const REVEAL_LOG_BYTES: usize = 4 + 4 + 32 + REVEAL_NOTE_BYTES + 20 + 32;

const _: () = assert!(REVEAL_LOG_BYTES == 248);
/// Data bytes of the log of a version 2 ordinary reveal: tree index,
/// position, remainder, the 380-byte remainder note, recipient, out.
pub const REVEAL_V2_LOG_BYTES: usize = 4 + 4 + 32 + NOTE_BYTES + 20 + 32;

const _: () = assert!(REVEAL_V2_LOG_BYTES == 472);
/// Data bytes of the log of a policy reveal (`0x53`): tree index, position,
/// remainder, the 380-byte remainder note, policy address, out, instr.
pub const POLICY_REVEAL_LOG_BYTES: usize = 4 + 4 + 32 + NOTE_BYTES + 20 + 32 + 32;

const _: () = assert!(POLICY_REVEAL_LOG_BYTES == 504);
/// The root of an empty trie: Keccak-256 of the RLP of the empty string.
pub const EMPTY_ROOT: [u8; 32] = [
    0x56, 0xe8, 0x1f, 0x17, 0x1b, 0xcc, 0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e,
    0x5b, 0x48, 0xe0, 0x1b, 0x99, 0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63, 0xb4, 0x21,
];

const BLOOM_BYTES: usize = 256;

/// A leaf appended to the coin tree, as its receipt records it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AppendedLeaf {
    /// The coin tree index the leaf went into.
    pub tree_index: u32,
    /// Its position in that tree.
    pub position: u32,
    /// The leaf `C`.
    pub leaf: Commitment,
    /// The note stored with it, 380 bytes: a version 2 reveal log's note as
    /// it is, a version 1 reveal log's 156-byte note zero-padded, as the
    /// tree stores it.
    pub note: [u8; NOTE_BYTES],
    /// The salt a commit log carries after the note; `None` for a reveal
    /// log.
    pub salt: Option<Salt>,
}

/// One coin tree record of a receipt.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CoinRecord {
    /// A commit log: the appended leaf and the committed value `v`.
    Commit { appended: AppendedLeaf, v: [u8; 32] },
    /// A reveal log: the remainder's leaf, the spent marker, the recipient
    /// and the amount paid out.
    Reveal { remainder: AppendedLeaf, marker: Marker, recipient: [u8; 20], out: [u8; 32] },
}

impl CoinRecord {
    /// The leaf the record appended.
    pub fn appended(&self) -> &AppendedLeaf {
        match self {
            Self::Commit { appended, .. } => appended,
            Self::Reveal { remainder, .. } => remainder,
        }
    }

    /// The spent marker, for a reveal.
    pub fn marker(&self) -> Option<&Marker> {
        match self {
            Self::Commit { .. } => None,
            Self::Reveal { marker, .. } => Some(marker),
        }
    }
}

/// The coin tree records of one block whose receipts matched its header's
/// `receiptsRoot`. Only [`check_block_receipts`] makes one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CheckedBlock {
    records: Vec<CoinRecord>,
}

impl CheckedBlock {
    /// The block's coin tree records, in receipt and log order.
    pub fn records(&self) -> &[CoinRecord] {
        &self.records
    }
}

/// Why receipts, leaves or markers were refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReceiptError {
    /// The header's bytes do not decode.
    Header(HeaderError),
    /// The receipts' root is not the header's `receiptsRoot`.
    RootMismatch,
    /// A receipt (by index in its block) does not decode.
    Receipt { receipt: usize, reason: &'static str },
    /// A log of the coin tree account is not exactly a commit or reveal log.
    CoinLog { receipt: usize, log: usize, reason: &'static str },
    /// A log of the data tree account is not a salted commit, reveal or revocation.
    DataLog { receipt: usize, log: usize, reason: &'static str },
    /// The records of the checked blocks do not append one position after
    /// another: a block is missing, repeated or out of order.
    RecordSequence { tree_index: u32, position: u32 },
    /// The run has no leaf where the records have one.
    LeafMissing { position: u32 },
    /// The run has a leaf where the records have none.
    LeafInvented { position: u32 },
    /// The records' next position in the run's tree is not the run's.
    LeafPosition { expected: u32, found: u32 },
    /// The run's leaf differs from the record's.
    LeafMismatch { position: u32 },
    /// The run's note differs from the record's.
    NoteMismatch { position: u32 },
    /// The salt the run holds beside a leaf differs from the record's, or
    /// one of the two has a salt and the other none.
    SaltMismatch { position: u32 },
    /// The list lacks a marker the records hold, at this index.
    MarkerMissing { index: usize },
    /// The list holds a marker the records do not, at this index.
    MarkerInvented { index: usize },
    /// The list's marker at this index differs from the records'.
    MarkerMismatch { index: usize },
}

impl fmt::Display for ReceiptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Header(error) => write!(f, "the header does not decode ({error:?})"),
            Self::RootMismatch => f.write_str("the receipts do not match the header's receipts root"),
            Self::Receipt { receipt, reason } => write!(f, "receipt {receipt} does not decode: {reason}"),
            Self::CoinLog { receipt, log, reason } => {
                write!(f, "log {log} of receipt {receipt} is not a coin tree log: {reason}")
            }
            Self::DataLog { receipt, log, reason } => {
                write!(f, "invalid data tree log {log} of receipt {receipt}: {reason}")
            }
            Self::RecordSequence { tree_index, position } => {
                write!(f, "the record of tree {tree_index}, position {position} is out of sequence")
            }
            Self::LeafMissing { position } => write!(f, "the leaf at position {position} is missing"),
            Self::LeafInvented { position } => write!(f, "the leaf at position {position} is not in the receipts"),
            Self::LeafPosition { expected, found } => {
                write!(f, "the receipts hold position {found} where the run holds {expected}")
            }
            Self::LeafMismatch { position } => write!(f, "the leaf at position {position} differs from its receipt"),
            Self::NoteMismatch { position } => write!(f, "the note at position {position} differs from its receipt"),
            Self::SaltMismatch { position } => write!(f, "the salt at position {position} differs from its receipt"),
            Self::MarkerMissing { index } => write!(f, "spent marker {index} is missing"),
            Self::MarkerInvented { index } => write!(f, "spent marker {index} is not in the receipts"),
            Self::MarkerMismatch { index } => write!(f, "spent marker {index} differs from its receipt"),
        }
    }
}

impl std::error::Error for ReceiptError {}

/// The receipts root of a block's receipts, each its consensus encoding: the
/// Merkle Patricia trie keyed by the RLP of each receipt's index, valued by
/// its encoding, hashed with Keccak-256. The working buffer holds one
/// value and a bounded path of partially encoded nodes, independent of
/// the number of receipts. Each input is borrowed once in input order.
pub fn receipts_root<R: AsRef<[u8]>>(receipts: &[R]) -> [u8; 32] {
    let Some(first) = receipts.first() else {
        return EMPTY_ROOT;
    };
    // Borrow zero up front to preserve one AsRef call per item in input
    // order, even when the trie visits zero after other leaves.
    let trie = ReceiptTrie {
        receipts,
        zero_rank: (receipts.len() - 1).min(127),
        zero_value: first.as_ref(),
    };
    // A leaf needs at most two RLP headers and an 11-byte encoded
    // path in addition to its value. Grow for other leaves as needed.
    let mut bytes = Vec::with_capacity(9 + 11 + 9 + trie.zero_value.len());
    let start = trie.node(&mut bytes, 0, receipts.len(), 0);
    keccak256(&bytes[start..])
}

/// Checks a block's receipts against its header's `receiptsRoot`, then reads
/// their coin tree records.
pub fn check_block_receipts<R: AsRef<[u8]>>(
    receipts: &[R],
    receipts_root: &[u8; 32],
) -> Result<CheckedBlock, ReceiptError> {
    let records = collect_coin_logs(receipts, receipts_root, CoinLog::record)?;
    Ok(CheckedBlock { records })
}

// Recovery consumes each record once. Keep the note in the input until it
// is needed, but still check every log before opening the first note.
pub(crate) fn checked_coin_records<'a, R: AsRef<[u8]>>(
    receipts: &'a [R],
    root: &[u8; 32],
) -> Result<impl Iterator<Item = CoinRecord> + 'a, ReceiptError> {
    let logs = collect_coin_logs(receipts, root, |log| log)?;
    Ok(logs.into_iter().map(CoinLog::record))
}

fn collect_coin_logs<'a, R: AsRef<[u8]>, T>(
    receipts: &'a [R],
    receipts_root: &[u8; 32],
    store: impl Fn(CoinLog<'a>) -> T,
) -> Result<Vec<T>, ReceiptError> {
    let mut records = Vec::new();
    for (receipt, bytes) in checked_bytes(receipts, receipts_root)?.into_iter().enumerate() {
        read_receipt(receipt, bytes, &COIN_TREE_ACCOUNT, |log, succeeded, topics, data| {
            let bad = |reason| ReceiptError::CoinLog { receipt, log, reason };
            if !succeeded {
                return Err(bad("a failed receipt has a coin tree log"));
            }
            records.push(store(CoinLog::parse(topics, data).map_err(bad)?));
            Ok(())
        })?;
    }
    Ok(records)
}

// Borrow the exact bytes being checked. Even an adapter with interior
// state is asked for each receipt only once.
fn checked_bytes<'a, R: AsRef<[u8]>>(
    receipts: &'a [R],
    expected: &[u8; 32],
) -> Result<Vec<&'a [u8]>, ReceiptError> {
    let bytes: Vec<_> = receipts.iter().map(AsRef::as_ref).collect();
    if &receipts_root(&bytes) != expected {
        return Err(ReceiptError::RootMismatch);
    }
    Ok(bytes)
}

/// Emit only the data records of this block, in order. Each receipt root
/// must match before opening any note from the block.
pub(crate) fn read_data_block<R: AsRef<[u8]>>(
    receipts: &[R],
    root: &[u8; 32],
    mut append: impl FnMut(AppendedLeaf) -> Result<(), ReceiptError>,
    mut spend: impl FnMut([u8; 32], ghost_proofs::DataPurpose),
) -> Result<(), ReceiptError> {
    use ghost_proofs::DataPurpose;
    const COMMIT_BYTES: usize = 4 + 4 + 32 + NOTE_BYTES + SALT_BYTES;
    let checked = checked_bytes(receipts, root)?;
    if checked.is_empty() {
        return Ok(());
    }
    let commit = k(TAG_DATA_COMMIT_RECEIPT, &[]);
    let reveal = k(TAG_DATA_REVEAL_RECEIPT, &[]);
    for (receipt, bytes) in checked.into_iter().enumerate() {
        read_receipt(receipt, bytes, &DATA_TREE_ACCOUNT, |log, succeeded, topics, bytes| {
            let bad = |reason| ReceiptError::DataLog { receipt, log, reason };
            if !succeeded {
                return Err(bad("a failed receipt has a data log"));
            }
            match topics {
                [tag] if tag == &commit && bytes.len() == COMMIT_BYTES => {
                    let mut data = Fields(bytes);
                    let head = data.appended_head();
                    append(AppendedLeaf { note: data.take(), salt: Some(Salt::from_bytes(data.take())), ..head })
                }
                [tag, marker] if tag == &reveal && bytes.len() == 1 + 20 => {
                    // The node log uses 1 and 2 before the party address.
                    // The proof statement has its own codes for these purposes.
                    let purpose = match bytes[0] {
                        1 => DataPurpose::Reveal,
                        2 => DataPurpose::Revoke,
                        _ => return Err(bad("unknown data spend purpose")),
                    };
                    spend(*marker, purpose);
                    Ok(())
                }
                _ => Err(bad("wrong topics or data length")),
            }
        })?;
    }
    Ok(())
}

/// [`check_block_receipts`] against the `receiptsRoot` of a header given as
/// its RLP (spec 05, section 10). The header itself is the caller's to check
/// against its header chain.
pub fn check_block_receipts_against_header<R: AsRef<[u8]>>(
    header: &[u8],
    receipts: &[R],
) -> Result<CheckedBlock, ReceiptError> {
    check_block_receipts(receipts, &header_receipts_root(header)?)
}

/// The `receiptsRoot` field of a header given as its RLP.
pub fn header_receipts_root(header: &[u8]) -> Result<[u8; 32], ReceiptError> {
    let (_, root) = receipt_header(header).map_err(ReceiptError::Header)?;
    Ok(root)
}

/// Checks a downloaded run of leaves and notes of coin tree `tree_index`,
/// starting at `start`, against the records of checked blocks given in chain
/// order. Records of other trees and at lower positions are passed over; the
/// records from `start` must match the run exactly, leaf for leaf and note
/// for note, and the blocks must cover the whole run.
pub fn check_leaves(
    blocks: &[CheckedBlock],
    tree_index: u32,
    start: u32,
    run: &[TreeLeaf],
) -> Result<(), ReceiptError> {
    check_leaf_run(blocks.iter(), tree_index, start, run.iter())
}

/// As [`check_leaves`], borrowing checked blocks and reading one leaf at
/// a time. The input records must be well formed before comparison. A
/// missing or extra leaf is a mismatch, including at the end of the run.
pub fn check_leaves_iter(
    blocks: &[&CheckedBlock],
    tree_index: u32,
    start: u32,
    leaves: impl IntoIterator<Item = TreeLeaf>,
) -> Result<(), ReceiptError> {
    check_leaf_run(blocks.iter().copied(), tree_index, start, leaves.into_iter())
}

fn check_leaf_run<'a, L: Borrow<TreeLeaf>>(
    blocks: impl Iterator<Item = &'a CheckedBlock> + Clone,
    tree_index: u32,
    start: u32,
    mut leaves: impl Iterator<Item = L>,
) -> Result<(), ReceiptError> {
    check_sequence(blocks.clone())?;
    let mut expected = start;
    let records = blocks.flat_map(|block| &block.records).map(CoinRecord::appended);
    for record in records.filter(|r| r.tree_index == tree_index && r.position >= start) {
        if record.position != expected {
            return Err(ReceiptError::LeafPosition { expected, found: record.position });
        }
        let Some(leaf) = leaves.next() else {
            return Err(ReceiptError::LeafMissing { position: record.position });
        };
        let leaf = leaf.borrow();
        if leaf.commitment != record.leaf {
            return Err(ReceiptError::LeafMismatch { position: record.position });
        }
        if leaf.note != record.note {
            return Err(ReceiptError::NoteMismatch { position: record.position });
        }
        if leaf.salt != record.salt {
            return Err(ReceiptError::SaltMismatch { position: record.position });
        }
        expected = expected.wrapping_add(1);
    }
    if leaves.next().is_some() {
        return Err(ReceiptError::LeafInvented { position: expected });
    }
    Ok(())
}

/// Checks a downloaded spent-marker list against the markers of the reveal
/// records of checked blocks given in chain order. The list is compared
/// whole, so the blocks must cover the same range as the list.
pub fn check_markers(blocks: &[CheckedBlock], markers: &[Marker]) -> Result<(), ReceiptError> {
    check_markers_iter(blocks, markers)
}

/// As [`check_markers`], reading the ordered blocks and markers without
/// copying either list. Both lists must cover exactly the same range.
pub fn check_markers_iter<'a, M: Borrow<Marker>>(
    blocks: impl IntoIterator<Item = &'a CheckedBlock>,
    markers: impl IntoIterator<Item = M>,
) -> Result<(), ReceiptError> {
    let mut expected = blocks.into_iter().flat_map(|block| &block.records).filter_map(CoinRecord::marker);
    let mut count = 0;
    for (index, marker) in markers.into_iter().enumerate() {
        match expected.next() {
            None => return Err(ReceiptError::MarkerInvented { index }),
            Some(record) if record != marker.borrow() => return Err(ReceiptError::MarkerMismatch { index }),
            Some(_) => {}
        }
        count += 1;
    }
    if expected.next().is_some() {
        return Err(ReceiptError::MarkerMissing { index: count });
    }
    Ok(())
}

/// Every record must append right after the one before it: the next position
/// in the same tree, or position 0 of the next tree once a tree is full.
fn check_sequence<'a>(blocks: impl Iterator<Item = &'a CheckedBlock>) -> Result<(), ReceiptError> {
    let mut last: Option<(u32, u32)> = None;
    for record in blocks.flat_map(|block| &block.records).map(CoinRecord::appended) {
        let here = (record.tree_index, record.position);
        if let Some((tree, position)) = last {
            let next = match position.checked_add(1) {
                Some(position) => Some((tree, position)),
                None => tree.checked_add(1).map(|tree| (tree, 0)),
            };
            if next != Some(here) {
                return Err(ReceiptError::RecordSequence { tree_index: here.0, position: here.1 });
            }
        }
        last = Some(here);
    }
    Ok(())
}

/// Decodes one receipt, `[status, cumulativeGasUsed, logsBloom, logs]`
/// optionally after a type byte, and visits the selected account's logs.
pub(crate) fn read_receipt<'a>(
    index: usize,
    bytes: &'a [u8],
    account: &[u8; 20],
    mut visit: impl FnMut(usize, bool, &[[u8; 32]], &'a [u8]) -> Result<(), ReceiptError>,
) -> Result<usize, ReceiptError> {
    let bad = |reason| ReceiptError::Receipt { receipt: index, reason };
    let body = match bytes.first() {
        None => return Err(bad("the receipt is empty")),
        Some(0x01..=0x7f) => &bytes[1..],
        Some(0xc0..=0xff) => bytes,
        Some(_) => return Err(bad("not a type byte or a list")),
    };
    let mut outer = rlp::Reader::new(body);
    let mut fields = rlp::Reader::new(outer.list().map_err(bad)?);
    outer.end().map_err(bad)?;
    let status = fields.bytes().map_err(bad)?;
    let succeeded = match status {
        [] => false,
        [1] => true,
        _ => return Err(bad("the status is not 0 or 1")),
    };
    fields.uint_u64().map_err(bad)?;
    if fields.bytes().map_err(bad)?.len() != BLOOM_BYTES {
        return Err(bad("the bloom is not 256 bytes"));
    }
    let mut logs = rlp::Reader::new(fields.list().map_err(bad)?);
    fields.end().map_err(bad)?;
    let mut log_index = 0;
    while !logs.is_empty() {
        let mut log = rlp::Reader::new(logs.list().map_err(bad)?);
        let address = log.bytes().map_err(bad)?;
        let mut topic_reader = rlp::Reader::new(log.list().map_err(bad)?);
        // Commit and reveal logs need one or two topics. Retain longer
        // lists in full for the visitor and check every topic as before.
        let mut pair = [[0; 32]; 2];
        let mut used = 0;
        let mut spilled = Vec::new();
        while !topic_reader.is_empty() {
            let topic: [u8; 32] = topic_reader.bytes().map_err(bad)?.try_into().map_err(|_| bad("a topic is not 32 bytes"))?;
            if used < pair.len() {
                pair[used] = topic;
                used += 1;
            } else {
                if spilled.is_empty() {
                    spilled.extend_from_slice(&pair);
                }
                spilled.push(topic);
            }
        }
        let data = log.bytes().map_err(bad)?;
        log.end().map_err(bad)?;
        if address.len() != 20 {
            return Err(bad("an address is not 20 bytes"));
        }
        if address == account {
            let topics = if spilled.is_empty() { &pair[..used] } else { &spilled };
            visit(log_index, succeeded, topics, data)?;
        }
        log_index += 1;
    }
    Ok(log_index)
}

/// Reads a commit or reveal log of the coin tree account, which must be
/// exactly the layout.
pub(crate) fn coin_record(topics: &[[u8; 32]], data: &[u8]) -> Result<CoinRecord, &'static str> {
    CoinLog::parse(topics, data).map(CoinLog::record)
}

// The data borrows the receipt. Only the marker needs a copy because the
// topic array belongs to the log visitor.
enum CoinLog<'a> {
    Commit(&'a [u8; SALTED_COMMIT_LOG_BYTES]),
    ShortReveal(&'a [u8; REVEAL_LOG_BYTES], Marker),
    Reveal(&'a [u8; REVEAL_V2_LOG_BYTES], Marker),
    Policy(&'a [u8; POLICY_REVEAL_LOG_BYTES], Marker),
}

impl<'a> CoinLog<'a> {
    fn parse(topics: &[[u8; 32]], data: &'a [u8]) -> Result<Self, &'static str> {
        let first = topics.first().ok_or("the log has no topic")?;
        if *first == k(TAG_COMMIT_RECEIPT, &[]) {
            if topics.len() != 1 {
                return Err("a commit log does not have exactly one topic");
            }
            let data = data.try_into().map_err(|_| "a commit log's data is not its length")?;
            Ok(Self::Commit(data))
        } else if *first == k(TAG_REVEAL_RECEIPT, &[]) {
            if topics.len() != 2 {
                return Err("a reveal log does not have exactly two topics");
            }
            let marker = Marker::from_bytes(topics[1]);
            if let Ok(bytes) = data.try_into() {
                Ok(Self::Reveal(bytes, marker))
            } else {
                let data = data.try_into().map_err(|_| "a reveal log's data is not its length")?;
                Ok(Self::ShortReveal(data, marker))
            }
        } else if *first == k(TAG_POLICY_REVEAL_RECEIPT, &[]) {
            if topics.len() != 2 {
                return Err("a policy reveal log does not have exactly two topics");
            }
            let data = data.try_into().map_err(|_| "a policy reveal log's data is not its length")?;
            Ok(Self::Policy(data, Marker::from_bytes(topics[1])))
        } else {
            Err("the first topic is neither a commit nor a reveal")
        }
    }

    fn record(self) -> CoinRecord {
        let (bytes, marker, version_2): (&[u8], _, _) = match self {
            Self::Commit(bytes) => {
                let mut data = Fields(bytes);
                let appended = data.appended_head();
                let v = data.take();
                let note = data.take();
                let salt = Some(Salt::from_bytes(data.take()));
                return CoinRecord::Commit { appended: AppendedLeaf { note, salt, ..appended }, v };
            }
            Self::ShortReveal(bytes, marker) => (bytes, marker, false),
            Self::Reveal(bytes, marker) => (bytes, marker, true),
            // Policy occupies the recipient slot. The trailing 32-byte
            // instruction is part of the checked width but not CoinRecord.
            Self::Policy(bytes, marker) => (bytes, marker, true),
        };
        let mut data = Fields(bytes);
        let remainder = data.appended_head();
        let note = if version_2 { data.take() } else { pad_reveal_note(&data.take()) };
        let recipient = data.take();
        let out = data.take();
        CoinRecord::Reveal { remainder: AppendedLeaf { note, ..remainder }, marker, recipient, out }
    }
}

/// Fixed-size fields read in order from data whose length is checked.
struct Fields<'a>(&'a [u8]);

impl Fields<'_> {
    fn take<const N: usize>(&mut self) -> [u8; N] {
        let (head, rest) = self.0.split_at(N);
        self.0 = rest;
        head.try_into().expect("a field of its own size")
    }

    /// Tree index, position and leaf, with the note still to read.
    fn appended_head(&mut self) -> AppendedLeaf {
        AppendedLeaf {
            tree_index: u32::from_be_bytes(self.take()),
            position: u32::from_be_bytes(self.take()),
            leaf: Commitment::from_bytes(self.take()),
            note: [0; NOTE_BYTES],
            salt: None,
        }
    }
}

pub(crate) mod state;

fn nibbles(bytes: &[u8]) -> Vec<u8> {
    bytes.iter().flat_map(|&b| [b >> 4, b & 0x0f]).collect()
}

// The caller provides space for a one-byte length and up to eight
// bytes of integer, expanded into nibbles.
fn index_key(index: u64, path: &mut [u8; 18]) -> &[u8] {
    let be = index.to_be_bytes();
    let (first, tail) = match index {
        0 => (0x80, &[][..]),
        1..=127 => (index as u8, &[][..]),
        _ => {
            let tail = &be[index.leading_zeros() as usize / 8..];
            (0x80 + tail.len() as u8, tail)
        }
    };
    for (pair, byte) in path.chunks_exact_mut(2).zip(core::iter::once(first).chain(tail.iter().copied())) {
        pair[0] = byte >> 4;
        pair[1] = byte & 15;
    }
    &path[..2 + 2 * tail.len()]
}

/// The RLP of an index occupies at most nine bytes. One-byte indices
/// 1..=127 sort first, then 0 (0x80), then all larger indices in order:
/// length prefixes increase and equal-length integers are big endian.
/// Each length is determined by the first byte, so no key can be a
/// proper prefix of another.
struct ReceiptTrie<'a, R> {
    receipts: &'a [R],
    zero_rank: usize,
    zero_value: &'a [u8],
}

impl<R: AsRef<[u8]>> ReceiptTrie<'_, R> {
    fn index(&self, rank: usize) -> usize {
        match rank.cmp(&self.zero_rank) {
            core::cmp::Ordering::Less => rank + 1,
            core::cmp::Ordering::Equal => 0,
            core::cmp::Ordering::Greater => rank,
        }
    }

    fn key<'a>(&self, rank: usize, path: &'a mut [u8; 18]) -> &'a [u8] {
        index_key(self.index(rank) as u64, path)
    }

    // Encode a nonempty interval of sorted keys, keeping the partially
    // encoded ancestors in the same buffer. Reserve the longest possible
    // RLP list prefix before the payload, then fill just its suffix.
    fn node(&self, out: &mut Vec<u8>, start: usize, end: usize, depth: usize) -> usize {
        let payload = out.len() + 9;
        out.resize(payload, 0);
        let mut path = [0; 18];
        let first = &self.key(start, &mut path)[depth..];
        if start + 1 == end {
            encode_path(out, first, true);
            let index = self.index(start);
            let value = if index == 0 { self.zero_value } else { self.receipts[index].as_ref() };
            rlp::bytes(out, value);
        } else {
            let mut other = [0; 18];
            let last = &self.key(end - 1, &mut other)[depth..];
            let shared = first.iter().zip(last).take_while(|(a, b)| a == b).count();
            if shared > 0 {
                encode_path(out, &first[..shared], false);
                self.child(out, start, end, depth + shared);
            } else {
                // One group per occupied nibble. A branch has sixteen
                // child slots and no terminal value for these keys.
                let mut low = start;
                for nibble in 0..16 {
                    let mut high = low;
                    while high < end && self.key(high, &mut other)[depth] == nibble {
                        high += 1;
                    }
                    if high == low {
                        out.push(rlp::EMPTY);
                    } else {
                        self.child(out, low, high, depth + 1);
                    }
                    low = high;
                }
                out.push(rlp::EMPTY);
            }
        }
        let len = out.len() - payload;
        payload - rlp::prefix(&mut out[payload - 9..payload], len, 0xc0)
    }

    // Replace the child's scratch space with exactly its parent
    // reference, inline for encodings below 32 bytes or hashed otherwise.
    fn child(&self, out: &mut Vec<u8>, low: usize, high: usize, depth: usize) {
        let before = out.len();
        let start = self.node(out, low, high, depth);
        let len = out.len() - start;
        if len < 32 {
            out.copy_within(start.., before);
            out.truncate(before + len);
        } else {
            let digest = keccak256(&out[start..]);
            out.truncate(before);
            rlp::bytes(out, &digest);
        }
    }
}

// An index path is at most 18 nibbles. Its hex-prefix encoding fits in
// ten bytes. A one-byte path encoding is already its own RLP.
fn encode_path(out: &mut Vec<u8>, path: &[u8], leaf: bool) {
    let len = 1 + path.len() / 2;
    if len > 1 {
        out.push(0x80 + len as u8);
    }
    let flag = if leaf { 0x20 } else { 0 };
    let rest = if path.len() % 2 == 1 {
        out.push(flag | 0x10 | path[0]);
        &path[1..]
    } else {
        out.push(flag);
        path
    };
    out.extend(rest.chunks_exact(2).map(|pair| pair[0] << 4 | pair[1]));
}

#[cfg(test)]
mod trie_tests;
#[cfg(test)]
mod coin_tests;

// The general, materialized trie remains a test oracle for index keys
// and provides arbitrary-key fixtures for the state proof tests.
#[cfg(test)]
fn hex_prefix(path: &[u8], leaf: bool) -> Vec<u8> {
    let flag = if leaf { 2 } else { 0 };
    let mut out = Vec::with_capacity(path.len() / 2 + 1);
    let rest = if path.len() % 2 == 1 {
        out.push((flag + 1) << 4 | path[0]);
        &path[1..]
    } else {
        out.push(flag << 4);
        path
    };
    out.extend(rest.chunks(2).map(|pair| pair[0] << 4 | pair[1]));
    out
}

#[cfg(test)]
fn trie_root(items: &[(Vec<u8>, &[u8])]) -> [u8; 32] {
    if items.is_empty() {
        return EMPTY_ROOT;
    }
    keccak256(&node(items, 0))
}

/// How a node is referred to from its parent: inline below 32 bytes,
/// otherwise by its hash.
#[cfg(test)]
fn reference(out: &mut Vec<u8>, encoded: Vec<u8>) {
    if encoded.len() < 32 {
        out.extend_from_slice(&encoded);
    } else {
        rlp::bytes(out, &keccak256(&encoded));
    }
}

/// The RLP of the node holding `items` (sorted, distinct, non-empty) below
/// `depth` nibbles.
#[cfg(test)]
fn node(items: &[(Vec<u8>, &[u8])], depth: usize) -> Vec<u8> {
    let mut payload = Vec::new();
    if let [(key, value)] = items {
        rlp::bytes(&mut payload, &hex_prefix(&key[depth..], true));
        rlp::bytes(&mut payload, value);
    } else {
        let first = &items[0].0[depth..];
        let last = &items[items.len() - 1].0[depth..];
        let shared = first.iter().zip(last).take_while(|(a, b)| a == b).count();
        if shared > 0 {
            rlp::bytes(&mut payload, &hex_prefix(&first[..shared], false));
            reference(&mut payload, node(items, depth + shared));
        } else {
            let mut value: &[u8] = &[];
            let mut rest = items;
            if rest[0].0.len() == depth {
                value = rest[0].1;
                rest = &rest[1..];
            }
            for nibble in 0..16u8 {
                let count = rest.iter().take_while(|(key, _)| key[depth] == nibble).count();
                if count == 0 {
                    payload.push(rlp::EMPTY);
                } else {
                    reference(&mut payload, node(&rest[..count], depth + 1));
                }
                rest = &rest[count..];
            }
            rlp::bytes(&mut payload, value);
        }
    }
    let mut out = Vec::new();
    rlp::list(&mut out, &payload);
    out
}

/// The RLP rules receipts and the trie need: byte strings, unsigned integers
/// without leading zeros and lists, encoded and read strictly.
pub(crate) mod rlp {
    pub const EMPTY: u8 = 0x80;

    // Write the header at the right edge of a nine-byte reservation.
    pub(super) fn prefix(out: &mut [u8], len: usize, short: u8) -> usize {
        if len < 56 {
            out[8] = short + len as u8;
            1
        } else {
            let be = (len as u64).to_be_bytes();
            let skip = (len as u64).leading_zeros() as usize / 8;
            out[skip] = short + 55 + (8 - skip) as u8;
            out[skip + 1..].copy_from_slice(&be[skip..]);
            9 - skip
        }
    }

    fn length(out: &mut Vec<u8>, len: usize, short: u8) {
        let mut header = [0; 9];
        let size = prefix(&mut header, len, short);
        out.extend_from_slice(&header[9 - size..]);
    }

    pub fn bytes(out: &mut Vec<u8>, b: &[u8]) {
        if b.len() == 1 && b[0] < 0x80 {
            out.push(b[0]);
        } else {
            length(out, b.len(), 0x80);
            out.extend_from_slice(b);
        }
    }

    #[cfg(test)]
    pub fn uint(out: &mut Vec<u8>, v: u64) {
        let be = v.to_be_bytes();
        let skip = be.iter().take_while(|&&b| b == 0).count();
        bytes(out, &be[skip..]);
    }

    #[cfg(test)]
    pub fn list(out: &mut Vec<u8>, payload: &[u8]) {
        length(out, payload.len(), 0xc0);
        out.extend_from_slice(payload);
    }

    pub struct Reader<'a> {
        rest: &'a [u8],
    }

    type R<T> = Result<T, &'static str>;

    impl<'a> Reader<'a> {
        pub fn new(rest: &'a [u8]) -> Self {
            Self { rest }
        }

        pub fn is_empty(&self) -> bool {
            self.rest.is_empty()
        }

        pub fn end(&self) -> R<()> {
            if self.rest.is_empty() { Ok(()) } else { Err("bytes after the item") }
        }

        fn take(&mut self, n: usize) -> R<&'a [u8]> {
            if self.rest.len() < n {
                return Err("an item runs past the end");
            }
            let (part, rest) = self.rest.split_at(n);
            self.rest = rest;
            Ok(part)
        }

        /// The payload of the next item and whether it is a list.
        pub(crate) fn item(&mut self) -> R<(&'a [u8], bool)> {
            let prefix = *self.rest.first().ok_or("an item runs past the end")?;
            if prefix < 0x80 {
                return Ok((self.take(1)?, false));
            }
            self.take(1)?;
            match prefix {
                0x80..=0xb7 => {
                    let n = usize::from(prefix - 0x80);
                    let payload = self.take(n)?;
                    if n == 1 && payload[0] < 0x80 {
                        return Err("a single byte below 0x80 is wrapped");
                    }
                    Ok((payload, false))
                }
                0xb8..=0xbf => Ok((self.long(prefix - 0xb7)?, false)),
                0xc0..=0xf7 => Ok((self.take(usize::from(prefix - 0xc0))?, true)),
                _ => Ok((self.long(prefix - 0xf7)?, true)),
            }
        }

        fn long(&mut self, size_bytes: u8) -> R<&'a [u8]> {
            let size = self.take(usize::from(size_bytes))?;
            if size[0] == 0 {
                return Err("a length has a leading zero");
            }
            if size.len() > 4 {
                return Err("a length is too large");
            }
            let n = size.iter().fold(0usize, |n, &b| n << 8 | usize::from(b));
            if n < 56 {
                return Err("a long length is used for a short item");
            }
            self.take(n)
        }

        pub fn bytes(&mut self) -> R<&'a [u8]> {
            match self.item()? {
                (payload, false) => Ok(payload),
                _ => Err("a list where a byte string belongs"),
            }
        }

        pub fn list(&mut self) -> R<&'a [u8]> {
            match self.item()? {
                (payload, true) => Ok(payload),
                _ => Err("a byte string where a list belongs"),
            }
        }

        pub fn uint_u64(&mut self) -> R<u64> {
            let b = self.bytes()?;
            if b.first() == Some(&0) {
                return Err("an integer has a leading zero");
            }
            if b.len() > 8 {
                return Err("an integer is too large");
            }
            Ok(b.iter().fold(0u64, |n, &x| n << 8 | u64::from(x)))
        }
    }
}
