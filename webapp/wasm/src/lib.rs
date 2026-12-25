//! The Ghost client library for the web app's background worker, as plain
//! WebAssembly exports (`../src/wasm.mjs` calls them; `../src/worker-core.mjs`
//! runs them in the worker).
//!
//! There is no bindings generator. The caller copies an input buffer into
//! linear memory through [`ghost_alloc`], calls one export with its pointer
//! and length, and reads the result from [`ghost_out_ptr`] and
//! [`ghost_out_len`]. Every export returns 0 on success and 1 otherwise;
//! [`ghost_error_ptr`] and [`ghost_error_len`] then give the message, which
//! never holds a digit of a key or a secret value. Integers in an input are
//! big-endian; a text is its length as 4 bytes, then its UTF-8 bytes.
//!
//! What it adds to the client library:
//!
//! - the coin tree over the leaves the wallet fetched in whole pages
//!   (spec 05, section 8): page roots, the tree root, the roots of every
//!   prefix of the leaves and the witness of one position, so no endpoint is
//!   ever asked for a path;
//! - new Phantom Keys in the client library's default format, 24 words, and
//!   the digit view of a key (21 groups for a words key); a typed key, words
//!   or digits, is read only by `PhantomKey::parse`, so its check is verified
//!   before anything is derived from it;
//! - the commit payload sent to the commit entry address: version `0x0003`,
//!   with a fresh per-coin salt in the clear beside `F` and the 380-byte note
//!   of note version 3, its capsule the empty rule's, then the key's 16-byte
//!   lookup tag of number 0 (decision 0004; 446 bytes);
//! - restore and the reveal over the salt the node serves beside each leaf,
//!   and restore by note buckets: the bucket bits of a tree, the key's lookup
//!   tags and restore over leaves given with their positions;
//! - the private transaction envelope of the ordinary reveal (spec 07,
//!   section 3, as spec 10, section 4.1 sets it: type `0x50`, version
//!   `0x0002`, the 380-byte remainder note, 1,311,307 bytes), proved and
//!   verified as statement S1 version 2, and its decoding and verification,
//!   which the test's stand-in node uses. The version 1 envelope, with its
//!   156-byte note, is neither built nor read;
//! - the built-in wallet (spec 09, section 9): a new seed as 24 words, the
//!   account a seed derives, and the account transaction (type 0x52) signed
//!   with ML-DSA-44, plus its decoding and check for the stand-in node; and
//!   the rescue-key account (scheme 0x0003, section 5), signed with its
//!   ML-DSA-44 key (0x0003) or with its SLH-DSA key alone (0x0004);
//! - the page's header chain, over the client library's `header_chain`: one
//!   chain held in the module's memory from a trusted start (genesis or a
//!   pinned header), to which the page adds every header the endpoint
//!   returns. Each header is adopted only once its difficulty (spec 06,
//!   section 4.3) and its RandomX seal (spec 08) check; the best chain is
//!   the one with the most work. Headers the page checked in an earlier
//!   session and read back from its own storage are added with every check
//!   but the seal (`ghost_chain_add_saved`);
//! - the block receipts, over the client library's `receipts`: each block's
//!   receipts checked against its header's `receiptsRoot`, and the coin
//!   tree's leaves, notes, salts and the spent markers the page downloaded
//!   checked against the records of those receipts, so an endpoint cannot
//!   alter, drop, reorder, hide or invent any of them;
//! - Ghost Guard, over the client library's `guard` module (the `guard`
//!   module below): the Guard commit, restore of Guard coins, the normal
//!   spend with the override, the transfer, the words-only spend in the
//!   policy class, the cancel by the stop card, the release and the
//!   warnings, with the client library's refusals. The guard secret is
//!   derived from the wallet seed's words and the stop root is the stop
//!   card's 32 bytes, passed in; neither is derived from a Phantom Key;
//! - the Poseidon2 reveal (the `poseidon2_reveal` module below): the version
//!   2 coin reveal proved and verified with the proofs crate's Poseidon2
//!   parameters, with the native functions' refusals, so the page's worker
//!   can measure that prover and verifier where it runs.
//!
//! # Secrets
//!
//! A key or a wallet seed is used only
//! during the call that received its words or digits, and the result buffer is overwritten with zeros
//! before it is replaced and when [`ghost_clear`] is called. Random bytes
//! come from the caller (`crypto.getRandomValues` in the worker), as a seed
//! for the generator the proofs crate already uses; its state is not wiped.
//!
//! The header chain, checked ancestors and receipt records or digests are
//! public data. A chain reset clears them. During streamed recovery the
//! worker also tracks the positions and paths of matching unspent notes
//! across batches. These can reveal which coins belong together. They
//! stay local and the worker drops the scan on finish, discard or reset.
//! Dropping a scan does not guarantee erasure of allocator memory.
//!
//! Only the page's worker calls the exports that access `static mut`.
//! Other pool threads work on proofs or on read-only header bytes and
//! the immutable seal cache. They never call these exports and their
//! work joins before the main worker mutates the chain or input buffer.

#![allow(static_mut_refs)]

mod coin_history;

use std::collections::{BTreeMap, BTreeSet};

use ghost_client::account::{AccountTx, WalletSeed, verify_envelope};
use ghost_client::header_chain::{
    Added, ChainError, ChainParams as ChainConstants, HeaderChain, ParsedHeader, PinnedStart, U256,
};
use ghost_client::receipts::{check_leaves_iter, check_markers_iter};
use ghost_client::restore::{CoinAncestor, CoinPrefixes, scan_coin_notes};
use ghost_client::seal::receipt_header;
use ghost_client::reveal::{ChainParams, CoinRevealV2, Proof, TREE_DEPTH};
use ghost_client::{
    Amount, Capsule, CheckedBlock, CoinAction, CoinStateProof, Commitment, HeaderRoot, Marker, NOTE_BYTES, NoteContents, OwnedCoin, PhantomKey,
    REVEAL_TX_TYPE, REVEAL_VERSION, ReceiptError, RevealTerms, Rule, SALT_BYTES, SALTED_COMMIT_DATA_BYTES,
    SALTED_COMMIT_FORMAT_VERSION, Salt, TreeLeaf, TreeStateChoice, check_block_receipts,
    choose_tree_state, claim_to_new_key, encrypt_note, partial_reveal, receipts_root,
    restore_coins_at, reveal_params, salted_commit_data,
};
use ghost_client::note_tag::{LOOKUP_TAG_BYTES, bucket_bits, lookup_tag};
use ghost_proofs::{Tree, empty_leaf, keccak256, merkle_root, tree_node, verify_coin_reveal_v2, verify_coin_reveal_v2_framed};
use rand::SeedableRng;
use rand::rngs::StdRng;

/// EIP-2718 type of the ordinary reveal (spec 07, section 2; spec 10,
/// section 4).
pub const TYPE_BYTE: u8 = REVEAL_TX_TYPE;
/// The version of the ordinary reveal, `0x0002` (spec 10, section 4): the
/// only one built or read. A version 2 node takes no version 1 reveal.
pub const TX_VERSION: [u8; 2] = REVEAL_VERSION;
const _: () = assert!(TYPE_BYTE == 0x50 && TX_VERSION[0] == 0x00 && TX_VERSION[1] == 0x02);
/// Width of the proof field of the envelope: 1,600 KiB (provably secure
/// standalone proofs, spec 09 section 4.1).
pub const PROOF_FIELD_BYTES: usize = 1_638_400;
const _: () = assert!(PROOF_FIELD_BYTES == ghost_proofs::PROOF_FIELD_BYTES);
/// The payload fields before the proof: version, chain identifier, marker,
/// root, remainder, recipient, amount out and fee.
const HEAD_BYTES: usize = 2 + 8 + 32 + 32 + 32 + 20 + 32 + 32;
/// Length of the remainder's lookup tag, the last field of the envelope
/// (decision 0004).
pub const REMAINDER_TAG_BYTES: usize = ghost_proofs::REMAINDER_TAG_BYTES;
/// Length of the envelope: the type byte and the payload, which ends with the
/// 380-byte remainder note (note version 3) and the remainder's 16-byte
/// lookup tag the version 2 reveal binds (spec 10, section 4.1).
pub const ENVELOPE_BYTES: usize = 1 + HEAD_BYTES + PROOF_FIELD_BYTES + NOTE_BYTES + REMAINDER_TAG_BYTES;
const _: () = assert!(ENVELOPE_BYTES == 1_638_987);

/// The commit payload, the only one the app makes: the version `0x0003`, `F`,
/// the coin's salt, the 380-byte note and the key's lookup tag of number 0,
/// 446 bytes (the node's `ghostpriv.SaltedCommitDataSize`).
pub const SALTED_COMMIT_PAYLOAD_BYTES: usize = SALTED_COMMIT_DATA_BYTES;
const _: () = assert!(SALTED_COMMIT_PAYLOAD_BYTES == 446);
const _: () = assert!(SALTED_COMMIT_FORMAT_VERSION[1] == 3);
const _: () = assert!(NOTE_BYTES == 380 && NOTE_BYTES == ghost_proofs::NOTE_V3_BYTES);
/// A salt beside a leaf, as an input carries it: 1 if the leaf has one, else
/// 0, then the 16 bytes (zero when there is none).
const SALT_RECORD_BYTES: usize = 1 + SALT_BYTES;

/// Leaves per page of wallet tree data (spec 05, section 8).
const PAGE_LEAVES: usize = 4096;
/// Levels below a page root: a page is a subtree of height 12.
const PAGE_LEVELS: usize = 12;
/// One leaf with its 380-byte note, as a page carries it.
const LEAF_RECORD_BYTES: usize = 32 + NOTE_BYTES;
/// One leaf of a note bucket: its position (4), the leaf with its note and
/// the salt record beside it.
const BUCKET_RECORD_BYTES: usize = 4 + LEAF_RECORD_BYTES + SALT_RECORD_BYTES;
/// The most lookup tags one [`ghost_note_tags`] call computes.
const MAX_NOTE_TAGS: u32 = 4096;

static mut OUT: Vec<u8> = Vec::new();
static mut ERROR: String = String::new();
/// The page's header chain, from [`ghost_chain_start`] on.
static mut CHAIN: Option<HeaderChain> = None;
/// Only the last verified parent, used to check a further backwards
/// batch against the same start. Cleared on every new chain.
static mut COIN_ANCESTOR: Option<CoinAncestor> = None;
/// The blocks whose receipts matched their header's `receiptsRoot`, by block
/// hash, from [`ghost_receipts_add`]; emptied when the chain is started.
static mut RECEIPTS: BTreeMap<[u8; 32], ReceiptBlock> = BTreeMap::new();

/// A block whose receipts were checked: its number, its parent's hash,
/// its marker root and the coin tree records its receipts hold.
struct ReceiptBlock {
    number: u64,
    parent: [u8; 32],
    marker_root: [u8; 32],
    checked: CheckedBlock,
}

/// Reads the fields of one input buffer in order.
struct Input<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Input<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        if self.bytes.len() - self.at < n {
            return Err(String::from("the input is too short"));
        }
        let part = &self.bytes[self.at..self.at + n];
        self.at += n;
        Ok(part)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], String> {
        Ok(self.take(N)?.try_into().expect("N bytes"))
    }

    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_be_bytes(self.array()?))
    }

    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_be_bytes(self.array()?))
    }

    fn count(&mut self) -> Result<usize, String> {
        Ok(self.u32()? as usize)
    }

    fn text(&mut self) -> Result<&'a str, String> {
        let n = self.count()?;
        core::str::from_utf8(self.take(n)?).map_err(|_| String::from("the text is not UTF-8"))
    }

    fn rest(&mut self) -> &'a [u8] {
        let part = &self.bytes[self.at..];
        self.at = self.bytes.len();
        part
    }

    fn record_slice<const N: usize>(&mut self) -> Result<&'a [[u8; N]], String> {
        let n = self.count()?;
        let n_bytes = n.checked_mul(N).ok_or_else(|| String::from("the input is too long"))?;
        Ok(self.take(n_bytes)?.as_chunks::<N>().0)
    }

    fn records<const N: usize>(&mut self) -> Result<Vec<[u8; N]>, String> {
        Ok(self.record_slice::<N>()?.to_vec())
    }

    fn leaf_records(&mut self) -> Result<LeafRecords<'a>, String> {
        let records = self.record_slice()?;
        let salts = self.record_slice()?;
        if salts.len() != records.len() {
            return Err(String::from("the salts do not match the leaves one for one"));
        }
        Ok(LeafRecords { records, salts })
    }

    fn end(&self) -> Result<(), String> {
        if self.at == self.bytes.len() {
            Ok(())
        } else {
            Err(String::from("the input has bytes left over"))
        }
    }
}

fn wipe(bytes: &mut [u8]) {
    for byte in bytes.iter_mut() {
        // SAFETY: `byte` is a valid, aligned reference.
        unsafe { core::ptr::write_volatile(byte, 0) };
    }
}

fn run(ptr: *const u8, len: usize, call: impl FnOnce(&mut Input) -> Result<Vec<u8>, String>) -> u32 {
    // SAFETY: the caller passes a buffer from `ghost_alloc` of at least `len`
    // bytes.
    let bytes = unsafe { core::slice::from_raw_parts(ptr, len) };
    let mut input = Input { bytes, at: 0 };
    let result = call(&mut input).and_then(|out| input.end().map(|()| out));
    match result {
        Ok(out) => unsafe {
            wipe(&mut OUT);
            OUT = out;
            0
        },
        Err(message) => unsafe {
            ERROR = message;
            1
        },
    }
}

/// The chain constants of the ordinary reveal: version `0x0002`.
fn params(chain_id: u64, domain: [u8; 32]) -> ChainParams {
    reveal_params(chain_id, domain)
}

fn amount(word: [u8; 32]) -> Result<Amount, String> {
    if word[..16].iter().any(|&byte| byte != 0) {
        return Err(String::from("an amount is above 2^96 - 1 wei"));
    }
    Amount::new(u128::from_be_bytes(word[16..].try_into().expect("16 bytes"))).map_err(|e| e.to_string())
}

fn key(text: &str) -> Result<PhantomKey, String> {
    PhantomKey::parse(text).map_err(|error| match error {
        ghost_client::KeyError::WrongLength { digits } => format!(
            "not a valid Phantom Key: a key shown as digits has {} digits, not {digits}",
            ghost_client::KeyFormat::DEFAULT.digit_count()
        ),
        _ => format!("not a valid Phantom Key: {error}"),
    })
}

fn rng(seed: [u8; 32]) -> StdRng {
    StdRng::from_seed(seed)
}

/// A salt record: 0 and 16 zero bytes for none, 1 and the salt.
fn salt_of(record: &[u8; SALT_RECORD_BYTES]) -> Result<Option<Salt>, String> {
    match record[0] {
        0 => Ok(None),
        1 => Ok(Some(Salt::from_bytes(record[1..].try_into().expect("16 bytes")))),
        _ => Err(String::from("unknown salt kind")),
    }
}

/// Two parallel views of the same input. Validate the entire salt list
/// before opening a note, even when only the first note is ours.
struct LeafRecords<'a> {
    records: &'a [[u8; LEAF_RECORD_BYTES]],
    salts: &'a [[u8; SALT_RECORD_BYTES]],
}

impl<'a> LeafRecords<'a> {
    fn leaves(self) -> Result<impl Iterator<Item = TreeLeaf> + 'a, String> {
        for salt in self.salts {
            salt_of(salt)?;
        }
        Ok(self.records.iter().zip(self.salts).map(|(record, salt)| leaf_record(record, salt)))
    }
}

fn leaf_record(leaf: &[u8], salt: &[u8; SALT_RECORD_BYTES]) -> TreeLeaf {
    TreeLeaf {
        commitment: Commitment::from_bytes(leaf[..32].try_into().expect("32 bytes")),
        note: leaf[32..].try_into().expect("note bytes"),
        salt: salt_of(salt).expect("salt kind already checked"),
    }
}

/// Writes a salt as a salt record.
fn push_salt(out: &mut Vec<u8>, salt: Option<&Salt>) {
    match salt {
        Some(salt) => {
            out.push(1);
            out.extend_from_slice(salt.as_bytes());
        }
        None => out.extend_from_slice(&[0u8; SALT_RECORD_BYTES]),
    }
}

/// Verifies a reveal's proof as a version 2 node does: statement S1 version
/// 2, against the verifier's own chain constants.
fn verify_any(params: &ChainParams, reveal: &CoinRevealV2, field: &[u8]) -> Result<(), ghost_proofs::ProofError> {
    verify_coin_reveal_v2_framed(params, reveal, field)
}

/// Verifies a reveal the worker made, as the node will.
fn verify_made(params: &ChainParams, made: &ghost_client::BuiltReveal) -> Result<(), ghost_proofs::ProofError> {
    verify_coin_reveal_v2(params, &made.reveal, &made.proof)
}

/// The refusal of a coin whose salt record says it has none: only a salted
/// coin is revealed.
const NO_SALT: &str = "a coin without a salt cannot be revealed";

/// `Z_0` to `Z_32`: the empty subtree of each height in the coin tree.
fn zeros() -> [[u8; 32]; TREE_DEPTH + 1] {
    let mut z = [[0u8; 32]; TREE_DEPTH + 1];
    z[0] = empty_leaf();
    for level in 0..TREE_DEPTH {
        z[level + 1] = tree_node(Tree::Coin, level as u8, &z[level], &z[level]);
    }
    z
}

/// The nodes of height `to` above `nodes` of height `from`, filled to the
/// right with empty subtrees.
fn climb(mut nodes: Vec<[u8; 32]>, from: usize, to: usize, z: &[[u8; 32]]) -> Vec<[u8; 32]> {
    for level in from..to {
        nodes = nodes
            .chunks(2)
            .map(|pair| tree_node(Tree::Coin, level as u8, &pair[0], pair.get(1).unwrap_or(&z[level])))
            .collect();
    }
    nodes
}

/// The root of the coin tree holding exactly `leaves` from position 0.
fn tree_root(leaves: &[[u8; 32]], z: &[[u8; 32]]) -> [u8; 32] {
    climb(leaves.to_vec(), 0, TREE_DEPTH, z).first().copied().unwrap_or(z[TREE_DEPTH])
}

/// The 32 siblings of `position` in the tree holding exactly `leaves`.
fn witness(leaves: &[[u8; 32]], position: usize, z: &[[u8; 32]]) -> [[u8; 32]; TREE_DEPTH] {
    let mut path = [[0u8; 32]; TREE_DEPTH];
    let mut nodes = leaves.to_vec();
    let mut index = position;
    for (level, sibling) in path.iter_mut().enumerate() {
        *sibling = *nodes.get(index ^ 1).unwrap_or(&z[level]);
        nodes = climb(nodes, level, level + 1, z);
        index >>= 1;
    }
    path
}

/// The envelope of the ordinary reveal (spec 07, section 3, with spec 10,
/// section 4.1): type `0x50`, version `0x0002`, chain identifier, marker,
/// root, remainder, recipient, amount out, fee, the proof zero-padded to
/// [`PROOF_FIELD_BYTES`], then the 380-byte remainder note and the 16-byte
/// remainder tag.
fn encode_envelope(chain_id: u64, tx: &CoinRevealV2, proof: &Proof) -> Result<Vec<u8>, String> {
    let bytes = proof.as_bytes();
    if bytes.len() > PROOF_FIELD_BYTES {
        return Err(format!(
            "the proof has {} bytes, more than the {PROOF_FIELD_BYTES} the transaction carries; prove again",
            bytes.len()
        ));
    }
    let mut out = Vec::with_capacity(ENVELOPE_BYTES);
    out.push(TYPE_BYTE);
    out.extend_from_slice(&TX_VERSION);
    out.extend_from_slice(&chain_id.to_be_bytes());
    for field in [&tx.marker[..], &tx.root, &tx.remainder, &tx.recipient, &tx.out, &tx.fee] {
        out.extend_from_slice(field);
    }
    out.extend_from_slice(bytes);
    out.resize(1 + HEAD_BYTES + PROOF_FIELD_BYTES, 0);
    out.extend_from_slice(&tx.remainder_note);
    out.extend_from_slice(&tx.remainder_tag);
    debug_assert_eq!(out.len(), ENVELOPE_BYTES);
    Ok(out)
}

/// The fields of an ordinary reveal's envelope, checked as a node checks
/// them at decoding: the length and type byte, version `0x0002`, the chain
/// identifier and amounts of at most 2^96 - 1 wei. Returns the public
/// fields and the proof field. A version 1 envelope is refused.
fn decode_envelope<'a>(chain_id: u64, envelope: &'a [u8]) -> Result<(CoinRevealV2, &'a [u8]), String> {
    if envelope.len() != ENVELOPE_BYTES || envelope[0] != TYPE_BYTE {
        return Err(String::from("not a private transaction of the expected size"));
    }
    let mut tx = Input { bytes: &envelope[1..], at: 0 };
    if tx.array::<2>()? != TX_VERSION {
        return Err(String::from("unknown transaction version"));
    }
    if tx.u64()? != chain_id {
        return Err(String::from("wrong chain identifier"));
    }
    let marker = tx.array()?;
    let root = tx.array()?;
    let remainder = tx.array()?;
    let recipient = tx.array()?;
    let out: [u8; 32] = tx.array()?;
    let fee: [u8; 32] = tx.array()?;
    amount(out)?;
    amount(fee)?;
    let field = tx.take(PROOF_FIELD_BYTES)?;
    let remainder_note = tx.array()?;
    let remainder_tag: [u8; REMAINDER_TAG_BYTES] = tx.array()?;
    tx.end()?;
    if remainder_tag == [0; REMAINDER_TAG_BYTES] {
        return Err(String::from("the remainder's lookup tag is zero"));
    }
    Ok((CoinRevealV2 { root, marker, remainder, remainder_note, recipient, out, fee, remainder_tag }, field))
}

/// The output of a decoded envelope: transaction hash (32), marker (32),
/// root (32), remainder (32), recipient (20), amount out (32), fee (32),
/// remainder note (380), remainder tag (16).
fn decoded_out(envelope: &[u8], tx: &CoinRevealV2) -> Vec<u8> {
    let mut result = keccak256(envelope).to_vec();
    for field in [
        &tx.marker[..],
        &tx.root,
        &tx.remainder,
        &tx.recipient,
        &tx.out,
        &tx.fee,
        &tx.remainder_note,
        &tx.remainder_tag,
    ] {
        result.extend_from_slice(field);
    }
    result
}

/// Allocate `len` bytes the caller may write into; freed with
/// [`ghost_free`].
#[unsafe(no_mangle)]
pub extern "C" fn ghost_alloc(len: usize) -> *mut u8 {
    let mut buf = Vec::<u8>::with_capacity(len);
    let ptr = buf.as_mut_ptr();
    core::mem::forget(buf);
    ptr
}

/// Free a buffer from [`ghost_alloc`].
///
/// # Safety
/// `ptr` and `len` must come from one [`ghost_alloc`] call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghost_free(ptr: *mut u8, len: usize) {
    drop(unsafe { Vec::from_raw_parts(ptr, 0, len) });
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_out_ptr() -> *const u8 {
    unsafe { OUT.as_ptr() }
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_out_len() -> usize {
    unsafe { OUT.len() }
}

/// Overwrite the last result with zeros and drop it.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_clear() {
    unsafe {
        wipe(&mut OUT);
        OUT = Vec::new();
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_error_ptr() -> *const u8 {
    unsafe { ERROR.as_ptr() }
}

#[unsafe(no_mangle)]
pub extern "C" fn ghost_error_len() -> usize {
    unsafe { ERROR.len() }
}

/// A new key in the client library's default format, 24 words. Input: a
/// 32-byte seed. Output: the 24 words separated by single spaces.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_new_key(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let mut rng = rng(input.array()?);
        let key = PhantomKey::generate_default(&mut rng);
        let words = key.format_words().ok_or_else(|| String::from("the new key has no words"))?;
        Ok(words.as_str().as_bytes().to_vec())
    })
}

/// Checks a typed key, words or its 21 digit groups, with its check; digits
/// of any other count, such as the 12 or 24 groups of the old digit keys, are
/// refused. Input: the text. Output: the format code (1: `0x20`, the only
/// one) and the number of groups of its digit view (1: 21).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_check_key(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let text = core::str::from_utf8(input.rest()).map_err(|_| String::from("the text is not UTF-8"))?;
        let format = key(text)?.key_format();
        Ok(vec![format.code(), format.groups() as u8])
    })
}

/// A key's digit view: 21 groups of four digits separated by single spaces.
/// Input: the key text, words or digits. Output: the groups.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_key_digits(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let text = core::str::from_utf8(input.rest()).map_err(|_| String::from("the text is not UTF-8"))?;
        Ok(key(text)?.format_groups().as_str().as_bytes().to_vec())
    })
}

/// The commit of a key's first coin. Input: commit version (1: 2, the only
/// one; any other is refused), chain identifier (8), amount word (32), seed
/// (32), key text. Output: `C` (32), marker (32), then the commit payload:
/// `0x0003`, `F`, a fresh salt drawn from the seed's generator and the
/// 380-byte note of number 0, which carries that salt and the empty capsule,
/// then the key's lookup tag of number 0 (446 bytes).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_commit(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        if input.u8()? != 2 {
            return Err(String::from("unknown commit version"));
        }
        let chain_id = input.u64()?;
        let value = amount(input.array()?)?;
        let mut rng = rng(input.array()?);
        let key = key(input.text()?)?;
        if value.wei() == 0 {
            return Err(String::from("a commit holds at least 1 wei"));
        }
        let commit = key.salted_coin_commit(0, value, Rule::EMPTY, &mut rng).map_err(|e| e.to_string())?;
        let salt = commit.salt;
        let note = encrypt_note(
            &key.note_key(),
            chain_id,
            &commit.commitment,
            &NoteContents::salted_coin(0, value, Rule::EMPTY, salt),
            &Capsule::empty(),
            &mut rng,
        );
        let mut out = Vec::with_capacity(64 + SALTED_COMMIT_PAYLOAD_BYTES);
        out.extend_from_slice(commit.commitment.as_bytes());
        out.extend_from_slice(commit.marker.as_bytes());
        out.extend_from_slice(&salted_commit_data(&commit.fingerprint, &salt, &note, &ghost_client::lookup::lookup_tag(&key.note_key(), 0)));
        Ok(out)
    })
}

/// Restores a key's coins in one coin tree. Input: chain identifier (8), the
/// tree's index (4), key text, leaf count (4) and that many leaves with their
/// notes (32 + 380 each, from position 0), salt count (4, the leaf count) and
/// the salt read beside each leaf (1 + 16 each: 0 and zeros for a leaf served
/// without one), marker count (4) and that many spent markers (32 each).
/// Output: the number found (4), then per coin: number (8), amount word (32),
/// tree index (4), position (4), `C` (32), marker (32), spent (1), its salt
/// (1 + 16: 0 and zeros for a coin found without one, which [`ghost_prove`]
/// refuses). More leaves than one tree holds is an error.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_restore(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let chain_id = input.u64()?;
        let tree_index = input.u32()?;
        let key = key(input.text()?)?;
        // The count is a u32, so every position fits.
        let leaves = (0..=u32::MAX).zip(input.leaf_records()?.leaves()?);
        let spent = input.record_slice::<32>()?;
        input.end()?;
        Ok(found_out(&key, chain_id, tree_index, leaves, spent))
    })
}

/// Write matches in input order without retaining a second list of coins.
fn found_out(
    key: &PhantomKey,
    chain_id: u64,
    tree_index: u32,
    leaves: impl Iterator<Item = (u32, TreeLeaf)>,
    spent: &[[u8; 32]],
) -> Vec<u8> {
    let spent: BTreeSet<_> = spent.iter().collect();
    let mut out = vec![0; 4];
    let mut count = 0u32;
    // The wire response contains only matches, just like Restored::found.
    for coin in scan_coin_notes(key, chain_id, tree_index, leaves).filter_map(Result::ok) {
        coin_out(&mut out, &coin, spent.contains(coin.marker.as_bytes()));
        count += 1;
    }
    out[..4].copy_from_slice(&count.to_be_bytes());
    out
}

/// One coin restore found, as [`found_out`] writes it.
fn coin_out(out: &mut Vec<u8>, coin: &ghost_client::FoundCoin, spent: bool) {
    out.extend_from_slice(&coin.number.to_be_bytes());
    out.extend_from_slice(&coin.amount.to_bytes());
    out.extend_from_slice(&coin.tree_index.to_be_bytes());
    out.extend_from_slice(&coin.position.to_be_bytes());
    out.extend_from_slice(coin.commitment.as_bytes());
    out.extend_from_slice(coin.marker.as_bytes());
    out.push(u8::from(spent));
    push_salt(out, Some(&coin.salt));
}

/// Restores a key's coins from some leaves of one coin tree, each with its
/// position, such as the note buckets of the key's own lookup tags. Input:
/// chain identifier (8), the tree's index (4), key text, leaf count (4) and
/// that many records of position (4), leaf and note (32 + 380) and the salt
/// read beside the leaf (1 + 16), marker count (4) and that many spent
/// markers (32 each). Output: as [`ghost_restore`]'s, the coins in the order
/// of the records.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_restore_at(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let chain_id = input.u64()?;
        let tree_index = input.u32()?;
        let key = key(input.text()?)?;
        let records = input.record_slice::<BUCKET_RECORD_BYTES>()?;
        for record in records {
            salt_of(record.last_chunk().expect("salt record"))?;
        }
        let spent = input.record_slice::<32>()?;
        input.end()?;
        let leaves = records.iter().map(|record| {
            let position = u32::from_be_bytes(record[..4].try_into().expect("4 bytes"));
            let leaf = &record[4..4 + LEAF_RECORD_BYTES];
            (position, leaf_record(leaf, record.last_chunk().expect("salt record")))
        });
        Ok(found_out(&key, chain_id, tree_index, leaves, spent))
    })
}

/// The prefix bits of a note bucket of a coin tree (spec 01, section 8):
/// `clamp(floor(log2(n / 4096)), 0, 24)`. Input: the tree's leaf count `n`
/// (8). Output: the bits (4).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_bucket_bits(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| Ok(bucket_bits(input.u64()?).to_be_bytes().to_vec()))
}

/// The lookup tags of a key's commitment numbers `first` to `first + count -
/// 1` under its note key (spec 01, section 9). Input: key text, `first` (8),
/// `count` (4, at most 4,096). Output: each tag (3), in number order.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_note_tags(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let key = key(input.text()?)?;
        let first = input.u64()?;
        let count = input.u32()?;
        if count > MAX_NOTE_TAGS {
            return Err(format!("at most {MAX_NOTE_TAGS} lookup tags are computed at once"));
        }
        let note_key = key.note_key();
        let mut out = Vec::with_capacity(count as usize * LOOKUP_TAG_BYTES);
        for i in 0..u64::from(count) {
            let number = first.checked_add(i).ok_or_else(|| String::from("a commitment number is above 2^64 - 1"))?;
            out.extend_from_slice(&lookup_tag(&note_key, number));
        }
        Ok(out)
    })
}

/// Checks fetched tree data against a header root (spec 05, section 8,
/// items 1 and 2). Input: the page-root list (count, 32 each), the leaves
/// (count, 32 each, from position 0), the header's coin root (32). Output:
/// nothing.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_tree_check(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let page_roots = input.records::<32>()?;
        let leaves = input.records::<32>()?;
        let header_root: [u8; 32] = input.array()?;
        let z = zeros();
        if leaves.len().div_ceil(PAGE_LEAVES) != page_roots.len() {
            return Err(format!(
                "{} leaves do not fill the {} pages of the page-root list",
                leaves.len(),
                page_roots.len()
            ));
        }
        let computed = climb(leaves, 0, PAGE_LEVELS, &z);
        if let Some(page) = computed.iter().zip(&page_roots).position(|(a, b)| a != b) {
            return Err(format!("page {page} does not match its page root"));
        }
        let root = climb(page_roots, PAGE_LEVELS, TREE_DEPTH, &z).first().copied().unwrap_or(z[TREE_DEPTH]);
        if root != header_root {
            return Err(String::from("the page-root list does not give the header's coin root"));
        }
        Ok(Vec::new())
    })
}

/// The tree root and the page roots of some leaves. Input: the leaves
/// (count, 32 each, from position 0). Output: the root (32), then each page
/// root (32).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_tree_roots(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let leaves = input.records::<32>()?;
        let z = zeros();
        let mut out = tree_root(&leaves, &z).to_vec();
        for page in climb(leaves, 0, PAGE_LEVELS, &z) {
            out.extend_from_slice(&page);
        }
        Ok(out)
    })
}

/// The root after each number of leaves from `from` to `to`. Input: from
/// (4), to (4), the leaves (count, 32 each). Output: `to - from + 1` roots.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_prefix_roots(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let from = input.count()?;
        let to = input.count()?;
        let leaves = input.record_slice::<32>()?;
        if from > to || to > leaves.len() {
            return Err(String::from("the prefix range is outside the leaves"));
        }
        let mut tree = CoinPrefixes::new(leaves);
        let mut out = Vec::with_capacity((to - from + 1) * 32);
        for count in from..=to {
            let root = tree.root_at(count).ok_or("the prefix range is outside the tree")?;
            out.extend_from_slice(&root);
        }
        Ok(out)
    })
}

/// Find the last leaf counts for two headers in the same tree. Input: the
/// two roots (32 each) and the leaves (count, 32 each). Output: two u32s,
/// each zero for absent or one plus the count (including an empty prefix).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_coin_prefix_counts(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let roots = [input.array()?, input.array()?];
        let leaves = input.record_slice::<32>()?;
        let mut out = Vec::with_capacity(8);
        for count in CoinPrefixes::counts_for_roots(leaves, &roots) {
            let encoded = u32::try_from(count.map_or(0, |n| n + 1)).map_err(|_| "coin count too large")?;
            out.extend_from_slice(&encoded.to_be_bytes());
        }
        Ok(out)
    })
}

/// Check the coin roots at the counts from checked block receipts. Input:
/// the leaves (count, 32 each), then the distinct block boundaries (count,
/// then a 4-byte leaf count and 32-byte header root each). Quiet blocks
/// sharing a boundary must have the same root, checked by the caller.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_check_coin_prefixes(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let leaves = input.record_slice::<32>()?;
        let points = input.record_slice::<36>()?;
        let mut tree = CoinPrefixes::new(leaves);
        let mut previous = None;
        for point in points {
            let count = u32::from_be_bytes(point[..4].try_into().expect("four bytes")) as usize;
            if previous.is_some_and(|last| last >= count) {
                return Err(String::from("the coin tree counts are not increasing"));
            }
            let root = tree.root_at(count).ok_or("the coin tree count is outside the leaves")?;
            if root != point[4..] {
                return Err(format!("the coin root after {count} leaves differs from its header"));
            }
            previous = Some(count);
        }
        if previous != Some(leaves.len()) {
            return Err(String::from("the last block does not account for the whole coin tree"));
        }
        Ok(Vec::new())
    })
}

/// Whether the tree-state rule of spec 02, section 8 picks the candidate: a
/// root at least SETTLE_DEPTH below the tip, above the leaf's block, and not
/// that block's root. Input: tip (8), the leaf's block height (8) and coin
/// root (32), the candidate's height (8) and coin root (32). Output: 1 if it
/// is a root to prove against, 0 to wait.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_choose_tree_state(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let tip = input.u64()?;
        let leaf_block = HeaderRoot { height: input.u64()?, root: input.array()? };
        let candidate = HeaderRoot { height: input.u64()?, root: input.array()? };
        let chosen = matches!(
            choose_tree_state(&[candidate], tip, &leaf_block, None),
            TreeStateChoice::Settled(header) if header == candidate
        );
        Ok(vec![u8::from(chosen)])
    })
}

/// A recovered path is borrowed from the private input buffer only for
/// this operation. Even the last position of a full tree fits in a u32.
enum ProofTree<'a> {
    Leaves(Vec<[u8; 32]>),
    Path(&'a [[u8; 32]; TREE_DEPTH]),
}

/// Builds, proves and checks a partial reveal or a claim to a new key.
///
/// Input: chain identifier (8), domain (32), kind (1: 0 partial, 1 claim,
/// 2 decoy partial, 3 decoy claim, add 4 for a path), root (32), recipient (20), amount out
/// (32), fee (32), the coin's number (8), amount word (32), position (4) and
/// salt (1 + 16: 1 and the salt), the leaves of the tree under the root
/// (count, 32 each) or exactly 32 siblings (32 each, leaf first),
/// seed (32), zero-knowledge randomness (32), the key text,
/// then for a claim the new key's text.
///
/// The coin is proved as salted and its remainder is salted under a fresh
/// salt (the client library does both). A salt record that says the coin has
/// no salt, for a decoy too, is refused before any proof work.
///
/// A decoy does the same work for a key and a new key made from the seed:
/// its coin replaces the leaf at the position (the last one, from the
/// caller), the root is that tree's, and the given root and key texts are
/// not used. Its coin is salted under a salt drawn from the seed, so the
/// work mirrors the coin's. The app
/// proves a decoy when it has no coin to prove, so the
/// time before its next request does not depend on whether it found one.
/// A real reveal refused before its proof (its coin not under the root, a
/// key that does not parse, amounts that do not balance) proves a decoy too
/// before it returns the refusal, so neither does it depend on whether the
/// proof could be made.
///
/// Output: transaction hash (32), the spent marker (32), the remainder's `C`
/// (32), number (8) and amount word (32), then the envelope.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_prove(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let chain_id = input.u64()?;
        let params = params(chain_id, input.array()?);
        let (claim, decoy, has_path) = match input.u8()? {
            kind @ 0..=7 => (kind & 1 == 1, kind & 2 == 2, kind & 4 == 4),
            _ => return Err(String::from("unknown reveal kind")),
        };
        let root = input.array()?;
        let recipient = input.array()?;
        let out = amount(input.array()?)?;
        let mut terms = RevealTerms { root, recipient, fee: amount(input.array()?)? };
        let number = input.u64()?;
        let value = amount(input.array()?)?;
        let position = input.u32()?;
        let salt = salt_of(&input.array()?)?;
        let mut tree = if has_path {
            let siblings = input.take(TREE_DEPTH * 32)?.as_chunks::<32>().0;
            ProofTree::Path(siblings.try_into().expect("one sibling for each level"))
        } else {
            ProofTree::Leaves(input.records::<32>()?)
        };
        let mut rng = rng(input.array()?);
        let zk: [u8; 32] = input.array()?;
        let key_text = input.text()?;
        let new_key_text = if claim { Some(input.text()?) } else { None };
        input.end()?;
        let salt = salt.ok_or_else(|| String::from(NO_SALT))?;

        let z = zeros();
        // A real reveal refused before its proof is made is not refused at
        // once: a decoy is proved, checked and encoded in its place and only
        // then is the refusal returned, so the time this call takes does not
        // depend on whether the reveal could be made.
        let mut refused = None;
        let mut built = None;
        if !decoy {
            match real_coin(key_text, new_key_text, number, value, position, salt, &tree, &terms, &z) {
                Ok((key, new_key, coin)) => match prove_coin(&params, &key, &coin, new_key.as_ref(), &terms, out, &mut rng, zk) {
                    Ok(made) => built = Some(made),
                    Err(e) => refused = Some(e),
                },
                Err(e) => refused = Some(e),
            }
        }
        let built = match built {
            Some(made) => made,
            None => {
                // In place of a refused reveal, the coin the app gives a
                // decoy: the fee plus 1 wei, and 1 wei out for a partial.
                let (number, value, out) = match refused {
                    Some(_) => {
                        let spare = if claim { 1 } else { 2 };
                        (0, terms.fee.wei().saturating_add(spare), spare - 1)
                    }
                    None => (number, value.wei(), out.wei()),
                };
                let made = Amount::new(value).and_then(|value| Ok((value, Amount::new(out)?))).map_err(|e| e.to_string()).and_then(
                    |(value, out)| {
                        let (key, new_key, coin) =
                            decoy_coin(claim, number, value, position, &mut tree, &mut terms, &mut rng, &z)?;
                        prove_coin(&params, &key, &coin, new_key.as_ref(), &terms, out, &mut rng, zk)
                    },
                );
                if let Some(refusal) = refused {
                    if let Ok(made) = made {
                        let _ = verify_made(&params, &made);
                        let _ = encode_envelope(chain_id, &made.reveal, &made.proof);
                    }
                    return Err(refusal);
                }
                made?
            }
        };
        verify_made(&params, &built).map_err(|e| format!("the proof did not verify in the worker: {e}"))?;
        let envelope = encode_envelope(chain_id, &built.reveal, &built.proof)?;

        let mut result = Vec::with_capacity(136 + envelope.len());
        result.extend_from_slice(&keccak256(&envelope));
        result.extend_from_slice(&built.reveal.marker);
        result.extend_from_slice(built.remainder.commitment.as_bytes());
        result.extend_from_slice(&built.remainder.number.to_be_bytes());
        result.extend_from_slice(&built.remainder.amount.to_bytes());
        result.extend_from_slice(&envelope);
        Ok(result)
    })
}

/// The key, the new key of a claim and the coin of a real reveal, if the
/// coin is the leaf at `position` of the tree under `terms.root`.
#[allow(clippy::too_many_arguments)]
fn real_coin(
    key_text: &str,
    new_key_text: Option<&str>,
    number: u64,
    value: Amount,
    position: u32,
    salt: Salt,
    tree: &ProofTree<'_>,
    terms: &RevealTerms,
    z: &[[u8; 32]],
) -> Result<(PhantomKey, Option<PhantomKey>, OwnedCoin), String> {
    let key = key(key_text)?;
    let new_key = new_key_text.map(key_for_claim).transpose()?;
    let commit = key.coin_commit_with_salt(number, value, Rule::EMPTY, salt).map_err(|e| e.to_string())?;
    let leaf = commit.commitment.as_bytes();
    let missing = || String::from("the coin is not in the tree under the chosen root");
    let path = match tree {
        ProofTree::Leaves(leaves) => {
            let index = position as usize;
            if leaves.get(index) != Some(leaf) || tree_root(leaves, z) != terms.root {
                return Err(missing());
            }
            witness(leaves, index, z)
        }
        ProofTree::Path(path) => {
            if merkle_root(Tree::Coin, leaf, position, path) != terms.root {
                return Err(missing());
            }
            **path
        }
    };
    let coin = OwnedCoin { number, amount: value, rule: Rule::EMPTY, salt, position, path };
    Ok((key, new_key, coin))
}

/// A decoy's throwaway key (and new key for a claim) and coin, salted under a
/// salt drawn from `rng`: the coin replaces the leaf at `position` (or the
/// last), and `terms.root` becomes that tree's root.
#[allow(clippy::too_many_arguments)]
fn decoy_coin(
    claim: bool,
    number: u64,
    value: Amount,
    position: u32,
    tree: &mut ProofTree<'_>,
    terms: &mut RevealTerms,
    rng: &mut StdRng,
    z: &[[u8; 32]],
) -> Result<(PhantomKey, Option<PhantomKey>, OwnedCoin), String> {
    let key = PhantomKey::generate_default(rng);
    let new_key = claim.then(|| PhantomKey::generate_default(rng));
    let commit = key.salted_coin_commit(number, value, Rule::EMPTY, rng).map_err(|e| e.to_string())?;
    let leaf = commit.commitment.as_bytes();
    let (position, path) = match tree {
        ProofTree::Leaves(leaves) => {
            if leaves.is_empty() {
                leaves.push(z[0]);
            }
            let index = (position as usize).min(leaves.len() - 1);
            leaves[index] = *leaf;
            terms.root = tree_root(leaves, z);
            (index as u32, witness(leaves, index, z))
        }
        ProofTree::Path(path) => {
            terms.root = merkle_root(Tree::Coin, leaf, position, path);
            (position, **path)
        }
    };
    let coin = OwnedCoin { number, amount: value, rule: Rule::EMPTY, salt: commit.salt, position, path };
    Ok((key, new_key, coin))
}

/// A partial reveal of `coin`, or with `new_key` a claim to it.
#[allow(clippy::too_many_arguments)]
fn prove_coin(
    params: &ChainParams,
    key: &PhantomKey,
    coin: &OwnedCoin,
    new_key: Option<&PhantomKey>,
    terms: &RevealTerms,
    out: Amount,
    rng: &mut StdRng,
    zk: [u8; 32],
) -> Result<ghost_client::BuiltReveal, String> {
    match new_key {
        None => partial_reveal(params, key, coin, terms, out, rng, zk),
        Some(new_key) => claim_to_new_key(params, key, coin, new_key, terms, out, rng, zk),
    }
    .map_err(|e| e.to_string())
}

fn key_for_claim(text: &str) -> Result<PhantomKey, String> {
    PhantomKey::parse(text).map_err(|e| format!("the new key is not valid: {e}"))
}

/// Decodes an ordinary reveal's envelope and verifies its proof, as a
/// version 2 node would at decoding (spec 07, section 3; spec 10, section
/// 4) and step 9 of admission: statement S1 version 2. A version 1 envelope
/// is refused. Input: chain identifier (8), domain (32), the envelope.
/// Output: that of [`decoded_out`], the remainder note 380 bytes.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_decode_envelope(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let chain_id = input.u64()?;
        let params = params(chain_id, input.array()?);
        let envelope = input.rest();
        let (reveal, field) = decode_envelope(chain_id, envelope)?;
        verify_any(&params, &reveal, field).map_err(|e| format!("the proof does not verify: {e}"))?;
        Ok(decoded_out(envelope, &reveal))
    })
}

/// The commitment the node computes from a commit: `C = K(tag, COIN_V2, F,
/// v)`. Input: `F` (32), amount word (32), the commit's version (1: 2, the
/// only one; any other is refused). Output: `C` (32).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_coin_commitment(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let fingerprint = input.array()?;
        let value = amount(input.array()?)?.to_bytes();
        match input.u8()? {
            2 => Ok(ghost_proofs::coin_commitment_v2(&fingerprint, &value).to_vec()),
            _ => Err(String::from("unknown commit version")),
        }
    })
}

/// Keccak-256 of the input, for transaction hashes.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_keccak256(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| Ok(keccak256(input.rest()).to_vec()))
}

/// Constants the JavaScript side checks it agrees with: the envelope length
/// (4) and the commit payload length the app sends (4, version 2).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_constants(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |_| {
        let mut out = (ENVELOPE_BYTES as u32).to_be_bytes().to_vec();
        out.extend_from_slice(&(SALTED_COMMIT_PAYLOAD_BYTES as u32).to_be_bytes());
        Ok(out)
    })
}

/// A 256-bit word as a `u128`, refused above 2^128 - 1 (fees and values of an
/// account transaction).
fn wide(word: [u8; 32]) -> Result<u128, String> {
    if word[..16].iter().any(|&byte| byte != 0) {
        return Err(String::from("a fee or value is above 2^128 - 1 wei"));
    }
    Ok(u128::from_be_bytes(word[16..].try_into().expect("16 bytes")))
}

fn word_of(v: u128) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[16..].copy_from_slice(&v.to_be_bytes());
    out
}

fn wallet_seed(text: &str) -> Result<WalletSeed, String> {
    WalletSeed::from_words(text).map_err(|e| format!("not a valid wallet seed: {e}"))
}

/// A new wallet seed (spec 09, section 9). Input: 32 random bytes of entropy.
/// Rejection-samples if the entropy collides with Phantom Key words so every
/// returned 24-word seed round-trips through `WalletSeed::from_words`.
/// Output: its 24 words separated by spaces.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_wallet_new(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let mut bytes = input.array::<32>()?;
        let seed = WalletSeed::from_entropy(bytes);
        wipe(&mut bytes);
        Ok(seed.to_words().as_str().as_bytes().to_vec())
    })
}

/// An account of a wallet seed. Input: the words (text), the account index
/// (4). Output: the address (20), then the ML-DSA-44 public key (1,312).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_wallet_account(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let seed = wallet_seed(input.text()?)?;
        let account = seed.account(input.u32()?);
        let mut out = account.address().to_vec();
        out.extend_from_slice(account.public_key());
        Ok(out)
    })
}

/// Signs an account transaction (type 0x52) with account `index` of a wallet
/// seed, hedged. Input: the words (text), index (4), chain identifier (8),
/// genesis hash (32), nonce (8), max priority fee word (32), max fee word
/// (32), gas limit (8), destination kind (1: 1 for an address, 0 for a
/// contract creation) and the address (20, present only for kind 1), value
/// word (32), data (4-byte length and bytes), 32 random bytes. Output: the
/// transaction hash (32), the sender (20), then the envelope.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_wallet_sign(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let seed = wallet_seed(input.text()?)?;
        let account = seed.account(input.u32()?);
        drop(seed);
        let (genesis, tx, mut rng) = account_tx(input)?;
        Ok(signed_out(account.sign(&tx, &genesis, &mut rng)))
    })
}

/// The rescue-key account (scheme 0x0003, spec 09, section 5.1) of a wallet
/// seed. Input: the words (text), the account index (4). Output: the address
/// (20), then the public key (1,344: the ML-DSA-44 key, then the SLH-DSA key).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_wallet_rescue_account(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let seed = wallet_seed(input.text()?)?;
        let account = seed.rescue_account(input.u32()?);
        let mut out = account.address().to_vec();
        out.extend_from_slice(account.public_key());
        Ok(out)
    })
}

/// Signs an account transaction with rescue-key account `index` of a wallet
/// seed, scheme 0x0003, with its ML-DSA-44 key. Input and output as
/// [`ghost_wallet_sign`].
#[unsafe(no_mangle)]
pub extern "C" fn ghost_wallet_sign_rescue_key(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let seed = wallet_seed(input.text()?)?;
        let account = seed.rescue_account(input.u32()?);
        drop(seed);
        let (genesis, tx, mut rng) = account_tx(input)?;
        Ok(signed_out(account.sign(&tx, &genesis, &mut rng)))
    })
}

/// Signs an account transaction with rescue-key account `index` of a wallet
/// seed, scheme 0x0004, with its SLH-DSA key only: nothing of ML-DSA signs
/// (spec 09, section 5.3). Input and output as [`ghost_wallet_sign`].
#[unsafe(no_mangle)]
pub extern "C" fn ghost_wallet_sign_rescue(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let seed = wallet_seed(input.text()?)?;
        let account = seed.rescue_account(input.u32()?);
        drop(seed);
        let (genesis, tx, mut rng) = account_tx(input)?;
        Ok(signed_out(account.sign_rescue(&tx, &genesis, &mut rng)))
    })
}

/// The public payment fields shared by the signing and verification calls.
/// The wallet was asked for an empty access list.
fn account_fields(input: &mut Input) -> Result<([u8; 32], AccountTx), String> {
    let chain_id = input.u64()?;
    let genesis = input.array::<32>()?;
    let nonce = input.u64()?;
    let max_priority_fee_per_gas = wide(input.array()?)?;
    let max_fee_per_gas = wide(input.array()?)?;
    let gas_limit = input.u64()?;
    let to = match input.u8()? {
        0 => None,
        1 => Some(input.array::<20>()?),
        _ => return Err(String::from("unknown destination kind")),
    };
    let value = wide(input.array()?)?;
    let n = input.count()?;
    let data = input.take(n)?.to_vec();
    if max_priority_fee_per_gas > max_fee_per_gas {
        return Err(String::from("the priority fee is above the fee cap"));
    }
    let tx = AccountTx {
        chain_id,
        nonce,
        max_priority_fee_per_gas,
        max_fee_per_gas,
        gas_limit,
        to,
        value,
        data,
        access_list: Vec::new(),
    };
    Ok((genesis, tx))
}

fn account_tx(input: &mut Input) -> Result<([u8; 32], AccountTx, StdRng), String> {
    let (genesis, tx) = account_fields(input)?;
    Ok((genesis, tx, rng(input.array()?)))
}

/// Check the returned signature and the exact payment requested by the
/// page, including the empty access list. Input is the public fields of
/// [`ghost_wallet_sign`] without the words, index or seed, followed by the
/// connected address (20) and signed bytes. Return the verified hash (32).
/// No account key or bearer key is needed for this check.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_verify_commit_payment(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let (genesis, expected) = account_fields(input)?;
        let sender = input.array::<20>()?;
        if expected.to.is_none()
            || expected.value == 0
            || Amount::new(expected.value).is_err()
            || expected.data.len() != SALTED_COMMIT_DATA_BYTES
            || !expected.data.starts_with(&SALTED_COMMIT_FORMAT_VERSION)
        {
            return Err(String::from("invalid coin commit request"));
        }
        let checked = verify_envelope(input.rest(), expected.chain_id, &genesis).map_err(|e| e.to_string())?;
        if checked.sender != sender || checked.tx != expected {
            return Err(String::from("the signed payment differs from the requested commit"));
        }
        Ok(checked.hash.to_vec())
    })
}

/// The output of the signing calls: the hash (32), the sender (20), then the
/// envelope.
fn signed_out(signed: ghost_client::account::SignedAccountTx) -> Vec<u8> {
    let mut out = Vec::with_capacity(52 + signed.envelope.len());
    out.extend_from_slice(&signed.hash);
    out.extend_from_slice(&signed.sender);
    out.extend_from_slice(&signed.envelope);
    out
}

/// Decodes and checks an account transaction as the node's signer does
/// (for the test's stand-in node). Input: chain identifier (8), genesis hash
/// (32), the envelope. Output: hash (32), sender (20), nonce (8), gas limit
/// (8), max priority fee word (32), max fee word (32), destination kind (1)
/// and address (20, zeros for a creation), value word (32), then the data.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_account_tx_verify(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let chain_id = input.u64()?;
        let genesis = input.array::<32>()?;
        let checked = verify_envelope(input.rest(), chain_id, &genesis).map_err(|e| e.to_string())?;
        let tx = &checked.tx;
        let mut out = Vec::new();
        out.extend_from_slice(&checked.hash);
        out.extend_from_slice(&checked.sender);
        out.extend_from_slice(&tx.nonce.to_be_bytes());
        out.extend_from_slice(&tx.gas_limit.to_be_bytes());
        out.extend_from_slice(&word_of(tx.max_priority_fee_per_gas));
        out.extend_from_slice(&word_of(tx.max_fee_per_gas));
        out.push(u8::from(tx.to.is_some()));
        out.extend_from_slice(&tx.to.unwrap_or([0; 20]));
        out.extend_from_slice(&word_of(tx.value));
        out.extend_from_slice(&tx.data);
        Ok(out)
    })
}

/// Why [`ghost_chain_add`] stopped at a header: its RLP does not hash to the
/// hash the endpoint returned with it.
const REFUSED_HASH: u8 = 1;
/// The header passes every check but is more than the future drift ahead of
/// the page's clock.
const REFUSED_AHEAD: u8 = 2;
/// The header fails the chain's check: it does not decode, its parent is not
/// held, its number or timestamp is wrong, it does not carry the required
/// difficulty, or its seal is not valid.
const REFUSED_CHECK: u8 = 3;

fn chain() -> Result<&'static mut HeaderChain, String> {
    // SAFETY: one thread; see the module documentation.
    unsafe { CHAIN.as_mut() }.ok_or_else(|| String::from("the page holds no header chain yet"))
}

/// The best chain's tip: height (8), hash (32), total work (32).
fn best_of(chain: &HeaderChain, out: &mut Vec<u8>) {
    out.extend_from_slice(&chain.best_height().to_be_bytes());
    out.extend_from_slice(&chain.best_hash());
    out.extend_from_slice(&chain.best_total_work().to_be_bytes());
}

/// Starts the page's header chain, replacing any chain held before. Input:
/// the chain constants (block time, half-life, start difficulty, minimum
/// difficulty, future drift; 8 each), the start's kind (1: 0 genesis, 1 a
/// pinned header), then for genesis the genesis header's RLP; for a pinned
/// header its height (8), the total work up to it (32), the genesis
/// timestamp (8), the key blocks below it (count, then height (8) and hash
/// (32) each) and its RLP. Output: the start's hash (32).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_chain_start(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let params = ChainConstants {
            block_time: input.u64()?,
            half_life: input.u64()?,
            start_difficulty: input.u64()?,
            min_difficulty: input.u64()?,
            future_drift: input.u64()?,
        };
        let started = match input.u8()? {
            0 => HeaderChain::from_genesis(input.rest(), params),
            1 => {
                let height = input.u64()?;
                let total_work = U256::from_be_bytes(&input.array::<32>()?).expect("32 bytes fit");
                let genesis_timestamp = input.u64()?;
                let key_blocks = input
                    .records::<40>()?
                    .into_iter()
                    .map(|record| {
                        let height = u64::from_be_bytes(record[..8].try_into().expect("8 bytes"));
                        (height, record[8..].try_into().expect("32 bytes"))
                    })
                    .collect();
                let header = input.rest().to_vec();
                HeaderChain::from_pinned(PinnedStart { header, height, total_work, genesis_timestamp, key_blocks }, params)
            }
            _ => return Err(String::from("unknown kind of start")),
        };
        let chain = started.map_err(|e| format!("the start header is refused: {e}"))?;
        let hash = chain.start_hash().to_vec();
        // SAFETY: one thread; see the module documentation. A new chain
        // starts with no checked receipts.
        unsafe {
            CHAIN = Some(chain);
            COIN_ANCESTOR = None;
            coin_history::clear();
            RECEIPTS.clear();
        }
        Ok(hash)
    })
}

/// Adds headers to the page's chain, in order, stopping at the first one
/// refused. Input: the page's clock in Unix seconds (8), the number of
/// headers (4), then per header the hash the endpoint returned with it (32)
/// and its RLP (4-byte length and bytes). Output: how many were adopted
/// (4), then 0, or 1 and the refused header's number (8, 0 if it does not
/// decode), why (1: [`REFUSED_HASH`], [`REFUSED_AHEAD`] or
/// [`REFUSED_CHECK`]) and the reason (text); then the best chain's tip
/// (height, hash, total work) and how many headers left the best chain in
/// reorganisations (8).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_chain_add(ptr: *const u8, len: usize) -> u32 {
    add_headers(ptr, len, HeaderChain::add_parsed_headers)
}

/// Adds headers the page checked in full in an earlier session and read back
/// from its own storage, with every check of [`ghost_chain_add`] but the
/// RandomX seal (`HeaderChain::add_saved_header`). Input and output as
/// [`ghost_chain_add`]'s.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_chain_add_saved(ptr: *const u8, len: usize) -> u32 {
    add_headers(ptr, len, |chain, headers, now| {
        let mut added = Vec::new();
        for header in headers {
            match chain.add_saved_parsed_header(header, now) {
                Ok(outcome) => added.push(outcome),
                Err(error) => return (added, Some(error)),
            }
        }
        (added, None)
    })
}

fn claimed_header<'a>(input: &mut Input<'a>) -> Result<([u8; 32], &'a [u8]), String> {
    let claimed = input.array()?;
    let n = input.count()?;
    Ok((claimed, input.take(n)?))
}

fn add_headers(
    ptr: *const u8,
    len: usize,
    add: fn(&mut HeaderChain, &[ParsedHeader<'_>], u64) -> (Vec<Added>, Option<ChainError>),
) -> u32 {
    run(ptr, len, |input| {
        let now = input.u64()?;
        let count = input.count()?;
        let chain = chain()?;
        let mut adopted = 0u32;
        let mut refused = None;
        let mut removed = 0u64;
        let mut headers = Vec::with_capacity(8);
        while (adopted as usize) < count {
            headers.clear();
            // Look ahead only in this small group. A decoding or framing
            // error must not mask an earlier failure of a seal or chain rule.
            let mut truncated = None;
            for _ in 0..(count - adopted as usize).min(8) {
                let (claimed, header) = match claimed_header(input) {
                    Ok(pair) => pair,
                    Err(e) => {
                        truncated = Some(e);
                        break;
                    }
                };
                let parsed = match ParsedHeader::parse(header) {
                    Ok(parsed) => parsed,
                    Err(e) => {
                        refused = Some((0, REFUSED_CHECK, ChainError::Header(e).to_string()));
                        break;
                    }
                };
                let fields = parsed.fields();
                if fields.hash != claimed {
                    refused = Some((fields.number, REFUSED_HASH, String::from("the header does not hash to the block hash returned")));
                    break;
                }
                headers.push(parsed);
            }
            let (accepted, failure) = add(chain, &headers, now);
            if let Some(e) = failure {
                let why = if e == ChainError::TooFarAhead { REFUSED_AHEAD } else { REFUSED_CHECK };
                refused = Some((headers[accepted.len()].fields().number, why, e.to_string()));
            }
            for outcome in accepted {
                if let Added::Reorganised { removed: gone, .. } = outcome {
                    removed += gone;
                }
                adopted += 1;
            }
            if refused.is_some() {
                input.rest();
                break;
            }
            if let Some(e) = truncated {
                return Err(e);
            }
        }
        let mut out = adopted.to_be_bytes().to_vec();
        match refused {
            None => out.push(0),
            Some((number, why, reason)) => {
                out.push(1);
                out.extend_from_slice(&number.to_be_bytes());
                out.push(why);
                out.extend_from_slice(&(reason.len() as u32).to_be_bytes());
                out.extend_from_slice(reason.as_bytes());
            }
        }
        best_of(chain, &mut out);
        out.extend_from_slice(&removed.to_be_bytes());
        Ok(out)
    })
}

/// The page's chain as seen from one header. Input: a header hash (32), and
/// a height range `from` (8) to `to` (8). Output: the best chain's tip
/// (height, hash, total work), whether the header is held (1), its total
/// work (32, zero if not held), its confirmations on the best chain (8, 0
/// when it is not on it), then the best chain's hash at each height from
/// `from` to `to` (none when `from > to`). Refused when the best chain holds
/// no header at one of those heights.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_chain_view(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let hash = input.array::<32>()?;
        let from = input.u64()?;
        let to = input.u64()?;
        let chain = chain()?;
        let mut out = Vec::new();
        best_of(chain, &mut out);
        out.push(u8::from(chain.contains(&hash)));
        out.extend_from_slice(&chain.total_work(&hash).unwrap_or(U256::ZERO).to_be_bytes());
        out.extend_from_slice(&chain.confirmations(&hash).unwrap_or(0).to_be_bytes());
        if from <= to {
            let missing = |height: u64| format!("the best chain holds no header at height {height}");
            chain.best_hash_at(from).ok_or_else(|| missing(from))?;
            chain.best_hash_at(to).ok_or_else(|| missing(to))?;
            // Both ends belong to this contiguous branch. Copy its checked
            // hashes in order without re-decoding headers or reversing a copy.
            for height in from..=to {
                out.extend_from_slice(&chain.best_hash_at(height).expect("held range"));
            }
        }
        Ok(out)
    })
}

/// Reads a list of byte strings: a count (4), then each as a 4-byte length
/// and its bytes.
fn byte_strings<'a>(input: &mut Input<'a>) -> Result<Vec<&'a [u8]>, String> {
    byte_strings_up_to(input, usize::MAX)
}

fn byte_strings_up_to<'a>(input: &mut Input<'a>, limit: usize) -> Result<Vec<&'a [u8]>, String> {
    let count = input.count()?;
    if count > limit {
        return Err(String::from("too many entries in the block evidence"));
    }
    let mut out = Vec::new();
    for _ in 0..count {
        let n = input.count()?;
        out.push(input.take(n)?);
    }
    Ok(out)
}

// A counted account proof followed by all 36 counted slot proofs, each
// with at most one hashed node per nibble and a terminal leaf.
fn coin_paths<'a>(input: &mut Input<'a>) -> Result<(Vec<&'a [u8]>, Vec<Vec<&'a [u8]>>), String> {
    let account = byte_strings_up_to(input, 65)?;
    let slots = (0..36).map(|_| byte_strings_up_to(input, 65)).collect::<Result<_, _>>()?;
    Ok((account, slots))
}

/// Check the recipient before requesting a key. The two trie paths must
/// prove absence at the exact header selected by the wallet.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_guard_recipient(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let policy: [u8; 20] = input.array()?;
        let recipient = input.array()?;
        if policy == recipient {
            return Err(ghost_client::guard::GuardError::InvalidPayout.to_string());
        }
        ghost_client::guard::instr_for(&recipient).map_err(|e| e.to_string())?;
        if input.at < input.bytes.len() {
            let anchor = input.array()?;
            let account = byte_strings_up_to(input, 65)?;
            let flag = byte_strings_up_to(input, 65)?;
            ghost_client::guard::check_payout_proof(chain()?, anchor, &recipient, &account, &flag)
                .map_err(|e| e.to_string())?;
        }
        Ok(vec![1])
    })
}

/// Compare all cumulative coin roots with their initial values at an
/// exact selected header. Input is height (8) and block hash (32).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_pristine_coins(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let empty = chain()?.pristine_coins(input.u64()?, input.array()?).map_err(|e| e.to_string())?;
        Ok(vec![u8::from(empty)])
    })
}

/// A backwards path from the selected start or a checked parent.
/// Input is its height, hash and a bounded list of descending headers.
/// Output is the final ancestor's height and hash, then whether its
/// three coin roots are all initial.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_coin_ancestor(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let height = input.u64()?;
        let hash = input.array()?;
        let headers = byte_strings_up_to(input, CoinAncestor::MAX_HEADERS)?;
        input.end()?;
        // SAFETY: only the main worker touches this cursor. No reference
        // survives the check or is held when replacing the cursor.
        let previous = unsafe { COIN_ANCESTOR.as_ref() };
        let checked = chain()?.coin_ancestor(height, hash, previous, &headers).map_err(|e| e.to_string())?;
        let mut out = checked.height().to_be_bytes().to_vec();
        out.extend_from_slice(&checked.hash());
        out.push(u8::from(checked.pristine()));
        // SAFETY: the exclusive caller has finished reading the old one.
        unsafe { COIN_ANCESTOR = Some(checked) };
        Ok(out)
    })
}

/// Authenticate the public coin frontier against the indicated selected
/// header. Input is height (8), block hash (32) and coin account and slot
/// paths. Output is the checked tree index and count (8 each).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_coin_state(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let height = input.u64()?;
        let hash = input.array()?;
        let (account, slots) = coin_paths(input)?;
        let proof = CoinStateProof { account: &account, slots: &slots };
        let (tree, count) = proof.check(chain()?, height, hash).map_err(|e| e.to_string())?;
        Ok([tree.to_be_bytes(), count.to_be_bytes()].concat())
    })
}

/// Confirm a locally approved coin action on the page's selected chain.
/// Input is the network id (8), genesis, expected transaction hash and
/// commitment (32 each), height (8), block hash (32), then two counted
/// lists of length-prefixed bytes in block order. With the parent paths
/// appended, also check the complete coin tree transition and report that
/// check in the output. Both formats start with tree and position (4 each).
#[unsafe(no_mangle)]
pub extern "C" fn ghost_confirm_coin(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let action = CoinAction {
            chain_id: input.u64()?,
            genesis: input.array()?,
            transaction_hash: input.array()?,
            commitment: input.array()?,
        };
        let height = input.u64()?;
        let hash = input.array()?;
        let transactions = byte_strings_up_to(input, 4096)?;
        let receipts = byte_strings_up_to(input, 4096)?;
        let with_state = input.at < input.bytes.len();
        let checked = if with_state {
            let (account, slots) = coin_paths(input)?;
            let proof = CoinStateProof { account: &account, slots: &slots };
            action.confirm_with_state(chain()?, height, hash, &transactions, &receipts, &proof)
        } else {
            action.confirm(chain()?, height, hash, &transactions, &receipts)
        };
        let append = checked.map_err(|err| format!("the transaction is not confirmed in block {height}: {err}"))?;
        let mut out = [append.tree_index.to_be_bytes(), append.position.to_be_bytes()].concat();
        if with_state {
            out.push(1);
        }
        Ok(out)
    })
}

/// The receipts root of a block's receipts, each its consensus encoding (the
/// type byte, then the RLP, for a typed receipt). Input: the receipts
/// (count, then a 4-byte length and the bytes of each). Output: the root
/// (32). The stand-in nodes compute their headers' `receiptsRoot` with it.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_receipts_root(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| Ok(receipts_root(&byte_strings(input)?).to_vec()))
}

/// Checks blocks' receipts against their headers' `receiptsRoot` and keeps
/// the coin tree records of each, by block hash, for
/// [`ghost_receipts_check`]. Input: the number of blocks (4), then per block
/// its header's RLP (4-byte length and bytes; the page passes the header its
/// chain holds) and its receipts (count, then a 4-byte length and the
/// consensus encoding of each, in block order). Refused at the first block
/// whose header does not decode, whose receipts do not give its
/// `receiptsRoot`, or one of whose coin tree logs is not exactly the node's
/// layout; the blocks before it are kept. Output: nothing.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_receipts_add(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let count = input.count()?;
        for _ in 0..count {
            let n = input.count()?;
            let header = input.take(n)?;
            let receipts = byte_strings(input)?;
            let (fields, root) = receipt_header(header).map_err(|e| format!("a block header does not decode: {e:?}"))?;
            let checked = check_block_receipts(&receipts, &root)
                .map_err(|e| format!("the receipts of block {}: {e}", fields.number))?;
            let roots = ghost_client::HeaderRoots::from_header(header)
                .map_err(|e| format!("a block header does not decode: {e:?}"))?;
            let block = ReceiptBlock {
                number: fields.number,
                parent: fields.parent_hash,
                marker_root: roots.coin_marker_root,
                checked,
            };
            // SAFETY: one thread; see the module documentation.
            unsafe { RECEIPTS.insert(fields.hash, block) };
        }
        Ok(Vec::new())
    })
}

/// Check a complete spend history before opening any note. Input is
/// a counted list of hashes from the proved empty boundary through the
/// selected tip. Each header and receipt set comes from the same checked
/// block, including through the checkpoint and across tree rollovers.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_check_coin_spends(ptr: *const u8, len: usize) -> u32 {
    run(ptr, len, |input| {
        let hashes = input.record_slice::<32>()?;
        let chain = chain()?;
        let start = chain.start_hash();
        let first = hashes.first().ok_or("missing coin history")?;
        if hashes.last() != Some(&chain.best_hash()) || !hashes.contains(&start) {
            return Err(String::from("the coin history is not on the selected chain"));
        }
        // SAFETY: the exclusive worker does not change the public receipts
        // or the ancestor cursor during the check.
        let (receipts, ancestor) = unsafe { (&RECEIPTS, COIN_ANCESTOR.as_ref()) };
        let at = receipts.get(first).ok_or("missing initial coin receipts")?.number;
        let empty = if *first == start {
            chain.pristine_coins(at, start).map_err(|e| e.to_string())?
        } else {
            ancestor.is_some_and(|a| a.height() == at && a.hash() == *first && a.pristine())
        };
        if !empty {
            return Err(String::from("the coin history lacks a checked empty start"));
        }
        let mut markers = ghost_client::CoinMarkerSet::new();
        let mut last: Option<(u64, [u8; 32])> = None;
        for hash in hashes {
            let block = receipts.get(hash).ok_or("missing coin receipts")?;
            if let Some((height, parent)) = last {
                if height.checked_add(1) != Some(block.number) || parent != block.parent {
                    return Err(String::from("the coin receipts do not form a continuous chain"));
                }
            }
            last = Some((block.number, *hash));
            for record in block.checked.records() {
                if let Some(marker) = record.marker() {
                    let leaf = record.appended();
                    let index = ghost_client::global_position(u64::from(leaf.tree_index), leaf.position)
                        .ok_or("the spent marker names an invalid coin position")?;
                    markers.insert(*marker.as_bytes(), Some(index)).map_err(|e| e.to_string())?;
                }
            }
            if markers.root() != block.marker_root {
                return Err(format!("the spent markers differ from the header of block {}", block.number));
            }
        }
        Ok(Vec::new())
    })
}

/// Checks a scan's downloaded coin tree and spent markers against the
/// receipts of its blocks (spec 05, section 8, item 5 and "Marker status").
///
/// Input: the hashes of the scan's blocks, from the start of the page's
/// header chain to the tip in chain order (count, 32 each), each one's
/// receipts already checked by [`ghost_receipts_add`]; whether that start
/// is genesis (1); the leaf count of the start block (4); the leaves from
/// that position to the tip's last, with their notes (count, 32 + 380 each,
/// a version 2 reveal's note as it is, a version 1 reveal's 156-byte note
/// zero-padded)
/// and the salt read beside each (count, 1 + 16 each: 0 and zeros for none);
/// how many of the blocks, from the first, are up to the block the markers
/// were read at (4); the spent markers read there (count, 32 each).
///
/// The blocks must each follow the one before. The leaves, notes and salts
/// must be exactly those the receipts appended from the start's leaf count
/// on, none missing, repeated, reordered or invented. The markers must be
/// exactly those of the reveal receipts of those blocks, in order: the whole
/// list when the chain starts at genesis, and its last ones when it starts at
/// a pinned header, whose earlier markers no header of the chain covers.
/// Output: nothing.
#[unsafe(no_mangle)]
pub extern "C" fn ghost_receipts_check(ptr: *const u8, len: usize) -> u32 {
    receipts_check(ptr, len, false)
}

/// As [`ghost_receipts_check`], preceded by a four-byte tree index. After
/// rollover the caller supplies the contiguous span for each tree. The
/// complete history is linked and checked by [`ghost_check_coin_spends`].
#[unsafe(no_mangle)]
pub extern "C" fn ghost_receipts_check_tree(ptr: *const u8, len: usize) -> u32 {
    receipts_check(ptr, len, true)
}

fn receipts_check(ptr: *const u8, len: usize, indexed: bool) -> u32 {
    run(ptr, len, |input| {
        let tree_index = if indexed { input.u32()? } else { 0 };
        let hashes = input.record_slice::<32>()?;
        let from_genesis = match input.u8()? {
            0 => false,
            1 => true,
            _ => return Err(String::from("unknown kind of start")),
        };
        let start = input.u32()?;
        let run = input.leaf_records()?;
        let marker_blocks = input.count()?;
        let markers = input.record_slice::<32>()?;
        if hashes.is_empty() || marker_blocks == 0 || marker_blocks > hashes.len() {
            return Err(String::from("the blocks do not cover the scan"));
        }
        let mut blocks = Vec::with_capacity(hashes.len());
        let mut last: Option<(u64, [u8; 32])> = None;
        // SAFETY: one caller, no mutation or reentry during this scan.
        // The references never leave the call.
        let receipts = unsafe { &RECEIPTS };
        for hash in hashes {
            let block = receipts.get(hash)
                .ok_or_else(|| String::from("the receipts of a block of the scan have not been checked"))?;
            if let Some((number, parent)) = last {
                if block.parent != parent || number.checked_add(1) != Some(block.number) {
                    return Err(format!("block {} does not follow block {number}", block.number));
                }
            }
            last = Some((block.number, *hash));
            blocks.push(&block.checked);
        }
        check_leaves_iter(&blocks, tree_index, start, run.leaves()?).map_err(|e| e.to_string())?;
        let up_to = &blocks[..marker_blocks];
        let listed = if from_genesis {
            markers
        } else {
            let held = up_to.iter().flat_map(|b| b.records()).filter(|r| r.marker().is_some()).count();
            if markers.len() < held {
                return Err(ReceiptError::MarkerMissing { index: markers.len() }.to_string());
            }
            &markers[markers.len() - held..]
        };
        check_markers_iter(up_to.iter().copied(), listed.iter().copied().map(Marker::from_bytes))
            .map_err(|e| e.to_string())?;
        Ok(Vec::new())
    })
}

/// Ghost Guard (spec 10, sections 3.1, 12 and 13), over the client library's
/// `guard` module: the commit, restore, the normal spend, the transfer, the
/// words-only spend, the cancel, the release and the warnings, each with the
/// client library's refusals.
///
/// The two Guard secrets never come from a Phantom Key. The guard secret is
/// derived from the wallet seed's words and an index
/// (`GuardSecret::from_seed`); the stop root is the 32 bytes the stop card
/// gives (`StopRoot::from_bytes`), passed in by the caller. A stop root is
/// given as a kind byte, 0 for none and 1 followed by its 32 bytes, so a call
/// made with the words alone can say so and be refused by name. The Guard
/// address, its code hash and the selectors of its entry points are not final
/// (spec 10, section 15, item 4): every call takes them.
///
/// The coin a spend uses is read from the tree data the caller passes, the
/// leaves with their notes and the salt beside each, as restore reads it: the
/// leaf at the given position must be a Guard coin of the key, of this policy.
mod guard {
    use super::*;
    use ghost_client::guard::{
        CANCEL_CALLDATA_BYTES, GuardWarning, RELEASE_CALLDATA_BYTES, SLOT_WORDS, action_cost, hand_over_warning,
        slot_cost_warning,
    };
    use ghost_client::{
        CancelTerms, ChainHead, EscrowSlot, FoundCoin, GuardChain, GuardPolicy, GuardRule, GuardSecret, RemainderRule,
        StopRoot, TreeRoom, guard_cancel, guard_commit, guard_release, guard_spend, guard_transfer, restore_guard_coins,
        words_only_spend,
    };
    use ghost_proofs::{PolicyReveal, verify_know_action, verify_policy_reveal};

    /// The type byte of a policy reveal (spec 10, section 5.1).
    pub const POLICY_TYPE_BYTE: u8 = 0x53;
    /// The version of a policy reveal: `0x0001`.
    pub const POLICY_VERSION: [u8; 2] = [0x00, 0x01];
    /// The envelope of an ordinary version 2 reveal: the type byte, version,
    /// chain identifier, marker, root, remainder, recipient, amount out, fee,
    /// the proof field and the 380-byte remainder note (spec 10, section
    /// 4.1), the one envelope of [`encode_envelope`].
    pub const ORDINARY_ENVELOPE_BYTES: usize = ENVELOPE_BYTES;
    /// The envelope of a policy reveal (spec 10, section 5.1).
    pub const POLICY_ENVELOPE_BYTES: usize = 1 + 350 + PROOF_FIELD_BYTES + NOTE_BYTES;
    const _: () = assert!(ORDINARY_ENVELOPE_BYTES == 1_638_987);
    const _: () = assert!(POLICY_ENVELOPE_BYTES == 1_639_131);

    /// The warning flags [`ghost_guard_check`] and [`ghost_guard_restore`]
    /// write: a coin handed over as words alone stays under the giver's stop
    /// key; the coin is not larger than the cost of a cancel; that cost is
    /// unknown.
    const WARN_HANDED_OVER: u8 = 1;
    const WARN_SLOT_TOO_SMALL: u8 = 2;
    const WARN_COST_UNKNOWN: u8 = 4;

    /// How [`ghost_guard_restore`] names a coin's rule: the empty rule, a
    /// Guard rule of the policy, any other rule.
    const RULE_EMPTY: u8 = 0;
    const RULE_GUARD: u8 = 1;
    const RULE_OTHER: u8 = 2;

    fn guard_error(error: ghost_client::GuardError) -> String {
        error.to_string()
    }

    /// The Guard policy: its address (20) and code hash (32).
    fn policy(input: &mut Input) -> Result<GuardPolicy, String> {
        let address = input.array()?;
        let codehash = input.array()?;
        GuardPolicy::new(address, codehash).map_err(guard_error)
    }

    /// The guard secret of a wallet seed: its words (text) and the index (4).
    fn secret(input: &mut Input) -> Result<GuardSecret, String> {
        let seed = wallet_seed(input.text()?)?;
        Ok(GuardSecret::from_seed(&seed, input.u32()?))
    }

    /// A stop root as the caller gives it: 0 for none, or 1 and the 32 bytes
    /// the stop card holds.
    fn stop_root(input: &mut Input) -> Result<Option<StopRoot>, String> {
        match input.u8()? {
            0 => Ok(None),
            1 => {
                let mut bytes = input.array::<32>()?;
                let root = StopRoot::from_bytes(bytes).map_err(guard_error);
                wipe(&mut bytes);
                root.map(Some)
            }
            _ => Err(String::from("unknown stop root kind")),
        }
    }

    /// The tree room: the leaves the coin tree holds (8) and the most leaves
    /// one block can add (8).
    fn room(input: &mut Input) -> Result<TreeRoom, String> {
        Ok(TreeRoom { filled_leaves: input.u64()?, leaves_per_block: input.u64()? })
    }

    fn chain(input: &mut Input) -> Result<GuardChain, String> {
        Ok(GuardChain { chain_id: input.u64()?, domain: input.array()? })
    }

    /// The leaves with their notes (count, 412 each, from position 0) and the
    /// salt beside each (count, 17 each).
    fn tree_leaves(input: &mut Input) -> Result<Vec<TreeLeaf>, String> {
        Ok(input.leaf_records()?.leaves()?.collect())
    }

    /// The Guard coin of `key` at `position` of the tree of `leaves`, as
    /// restore reads it, with its rule and the tree's root.
    fn guard_coin(
        key: &PhantomKey,
        chain_id: u64,
        policy: &GuardPolicy,
        leaves: &[TreeLeaf],
        position: u32,
    ) -> Result<(OwnedCoin, GuardRule, [u8; 32]), String> {
        let index = position as usize;
        let leaf = leaves.get(index).ok_or_else(|| String::from("the coin is not in the tree under the chosen root"))?;
        let restored = restore_coins_at(key, chain_id, 0, &[(position, leaf.clone())], &[]).map_err(|e| e.to_string())?;
        let coin = restored
            .found
            .first()
            .ok_or_else(|| String::from("the leaf at the position is not a coin of this key"))?;
        let rule = GuardRule::of_coin(policy, coin).map_err(guard_error)?;
        let commitments: Vec<[u8; 32]> = leaves.iter().map(|leaf| *leaf.commitment.as_bytes()).collect();
        let z = zeros();
        let root = tree_root(&commitments, &z);
        Ok((coin.owned(witness(&commitments, index, &z)), rule, root))
    }

    /// Writes the proof into its zero-padded field.
    fn push_proof(out: &mut Vec<u8>, proof: &Proof) -> Result<(), String> {
        let bytes = proof.as_bytes();
        if bytes.len() > PROOF_FIELD_BYTES {
            return Err(format!(
                "the proof has {} bytes, more than the {PROOF_FIELD_BYTES} the transaction carries; prove again",
                bytes.len()
            ));
        }
        out.extend_from_slice(bytes);
        out.resize(out.len() + PROOF_FIELD_BYTES - bytes.len(), 0);
        Ok(())
    }

    /// The envelope of an ordinary version 2 reveal (spec 10, section 4.1):
    /// the wallet's own reveal envelope, whichever case the proof opens.
    pub fn ordinary_envelope(chain_id: u64, tx: &CoinRevealV2, proof: &Proof) -> Result<Vec<u8>, String> {
        encode_envelope(chain_id, tx, proof)
    }

    /// The envelope of a policy reveal (spec 10, section 5.1).
    pub fn policy_envelope(chain_id: u64, tx: &PolicyReveal, proof: &Proof) -> Result<Vec<u8>, String> {
        let mut out = Vec::with_capacity(POLICY_ENVELOPE_BYTES);
        out.push(POLICY_TYPE_BYTE);
        out.extend_from_slice(&POLICY_VERSION);
        out.extend_from_slice(&chain_id.to_be_bytes());
        for field in [&tx.marker[..], &tx.root, &tx.remainder, &tx.out, &tx.fee, &tx.policy_address] {
            out.extend_from_slice(field);
        }
        for field in [&tx.policy_codehash, &tx.params_hash, &tx.action_tag, &tx.action_salt, &tx.instr] {
            out.extend_from_slice(field);
        }
        push_proof(&mut out, proof)?;
        out.extend_from_slice(&tx.remainder_note);
        debug_assert_eq!(out.len(), POLICY_ENVELOPE_BYTES);
        Ok(out)
    }

    /// The warning flags of a coin of `value` at `base_fee`.
    fn cost_flags(value: Amount, base_fee: u128) -> ([u8; 32], u8) {
        let cost = action_cost(base_fee);
        let warning = slot_cost_warning(value, cost.unwrap_or(0));
        let flag = match warning {
            Some(GuardWarning::SlotNotAboveActionCost) => WARN_SLOT_TOO_SMALL,
            Some(GuardWarning::ActionCostUnknown) => WARN_COST_UNKNOWN,
            _ => 0,
        };
        (word_of(cost.unwrap_or(0)), flag)
    }

    /// What a wallet checks before it shows a Guard commit or a words-only
    /// spend. Input: the policy (20 + 32), the coin's amount word (32; for a
    /// words-only spend, what goes to the slot), the base fee word (32), and
    /// the tree room (1: 0 for none, or 1 and the leaves held (8) and the
    /// most leaves per block (8)). Refuses a reserved Guard address or a zero
    /// code hash, a zero amount, and a tree within the hold of full or whose
    /// room cannot be checked. Output: the action cost word (32, zero when it
    /// is unknown) and the warning flags (1): 1, a coin handed over as words
    /// alone stays under the giver's stop key (always, for a Guard coin); 2,
    /// the coin is not larger than the cost of a cancel; 4, that cost is
    /// unknown.
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_guard_check(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            policy(input)?;
            let value = amount(input.array()?)?;
            let base_fee = wide(input.array()?)?;
            let room = match input.u8()? {
                0 => None,
                1 => Some(room(input)?),
                _ => return Err(String::from("unknown tree room kind")),
            };
            if value.wei() == 0 {
                return Err(String::from("a Guard coin holds at least 1 wei"));
            }
            if let Some(room) = room {
                room.check().map_err(guard_error)?;
            }
            let (cost, flag) = cost_flags(value, base_fee);
            let mut out = cost.to_vec();
            out.push(WARN_HANDED_OVER | flag);
            Ok(out)
        })
    }

    /// A Guard commit: number 0 of a key, its fingerprint holding a new Guard
    /// rule under a fresh action salt, the rule's capsule in its note. Input:
    /// chain identifier (8), the policy (20 + 32), the wallet seed's words
    /// (text) and the guard secret's index (4), the stop root (1 + 32), the
    /// amount word (32), the tree room (8 + 8), seed (32), the key text.
    /// Refuses as the client library does (a tree within the hold of full)
    /// and a commit with no stop root or of zero wei. Output: `C` (32),
    /// marker (32), the rule (32), then the commit payload (446).
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_guard_commit(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let chain_id = input.u64()?;
            let policy = policy(input)?;
            let secret = secret(input)?;
            let stop = stop_root(input)?;
            let value = amount(input.array()?)?;
            let room = room(input)?;
            let mut rng = rng(input.array()?);
            let key = key(input.text()?)?;
            let stop = stop.ok_or_else(|| String::from("a Guard commit needs the stop root from the stop card"))?;
            if value.wei() == 0 {
                return Err(String::from("a commit holds at least 1 wei"));
            }
            let rule = GuardRule::new(&policy, &secret, &stop, &mut rng).map_err(guard_error)?;
            let commit = guard_commit(&key, chain_id, value, &rule, &room, &mut rng).map_err(guard_error)?;
            let mut out = Vec::with_capacity(96 + SALTED_COMMIT_PAYLOAD_BYTES);
            out.extend_from_slice(commit.commit.commitment.as_bytes());
            out.extend_from_slice(commit.commit.marker.as_bytes());
            out.extend_from_slice(commit.rule.rule().as_bytes());
            out.extend_from_slice(&commit.data);
            Ok(out)
        })
    }

    /// Restores a key's coins in one coin tree, as [`ghost_restore`], and
    /// names the Guard coins of the policy by their capsules: a committed
    /// Guard coin, a spend's Guard remainder and the coin a cancel
    /// re-committed to a new key. Input: chain identifier (8), the tree's
    /// index (4), the policy (20 + 32), key text, the leaves with their notes
    /// (count, 412 each), the salts (count, 17 each), the spent markers
    /// (count, 32 each). Output: the number found (4), then per coin the
    /// fields of [`ghost_restore`], its warning flags (1: 1 when the coin has
    /// a rule, so that handed over as words alone it stays under the giver's
    /// stop key), its rule's kind (1: 0 empty, 1 Guard, 2 another rule), the
    /// rule (32), and for a Guard coin its override hash, action tag and
    /// action salt (32 each).
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_guard_restore(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let chain_id = input.u64()?;
            let tree_index = input.u32()?;
            let policy = policy(input)?;
            let key = key(input.text()?)?;
            let leaves = tree_leaves(input)?;
            let spent: Vec<Marker> = input.records::<32>()?.into_iter().map(Marker::from_bytes).collect();
            let restored =
                restore_guard_coins(&key, chain_id, tree_index, &leaves, &spent, &policy).map_err(|e| e.to_string())?;
            let found: &[FoundCoin] = &restored.restored.found;
            let mut out = (found.len() as u32).to_be_bytes().to_vec();
            for coin in found {
                coin_out(&mut out, coin, spent.contains(&coin.marker));
                out.push(if hand_over_warning(coin).is_some() { WARN_HANDED_OVER } else { 0 });
                let guard = restored.guard.iter().find(|g| g.coin.commitment == coin.commitment && g.coin.position == coin.position);
                match guard {
                    Some(g) => {
                        out.push(RULE_GUARD);
                        out.extend_from_slice(g.rule.rule().as_bytes());
                        out.extend_from_slice(g.rule.override_hash());
                        out.extend_from_slice(g.rule.action_tag());
                        out.extend_from_slice(g.rule.action_salt().as_bytes());
                    }
                    None => {
                        out.push(if coin.rule.is_empty() { RULE_EMPTY } else { RULE_OTHER });
                        out.extend_from_slice(coin.rule.as_bytes());
                    }
                }
            }
            Ok(out)
        })
    }

    /// The output of a built ordinary reveal: transaction hash (32), the
    /// spent marker (32), the remainder's `C` (32), number (8), amount word
    /// (32) and rule (32), then the envelope.
    fn ordinary_out(chain: &GuardChain, built: &ghost_client::BuiltGuardSpend) -> Result<Vec<u8>, String> {
        verify_coin_reveal_v2(&chain.ordinary_params(), &built.reveal, &built.proof)
            .map_err(|e| format!("the proof did not verify in the worker: {e}"))?;
        let envelope = ordinary_envelope(chain.chain_id, &built.reveal, &built.proof)?;
        let mut out = Vec::with_capacity(168 + envelope.len());
        out.extend_from_slice(&keccak256(&envelope));
        out.extend_from_slice(&built.reveal.marker);
        out.extend_from_slice(built.remainder.commitment.as_bytes());
        out.extend_from_slice(&built.remainder.number.to_be_bytes());
        out.extend_from_slice(&built.remainder.amount.to_bytes());
        out.extend_from_slice(built.remainder.rule.as_bytes());
        out.extend_from_slice(&envelope);
        Ok(out)
    }

    /// The normal spend of a Guard coin: the ordinary class with the
    /// override, which needs the guard secret. Input: chain identifier (8),
    /// domain (32), the policy (20 + 32), the wallet seed's words (text) and
    /// the guard secret's index (4), key text, the tree under the root (the
    /// leaves with their notes and salts, as [`ghost_guard_restore`]), the
    /// coin's position (4), recipient (20), amount out (32), fee (32), the
    /// remainder's rule (1: 0 the empty rule; 1 a new Guard rule, then the
    /// stop root (1 + 32) and the tree room (8 + 8)), seed (32),
    /// zero-knowledge randomness (32). Refuses as the client library does: a
    /// leaf that is not a Guard coin of the key and policy, a guard secret
    /// that does not open its override, amounts that do not balance, a Guard
    /// remainder with no stop root or a tree within the hold of full. Output:
    /// that of [`ordinary_out`].
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_guard_spend(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let chain = chain(input)?;
            let policy = policy(input)?;
            let secret = secret(input)?;
            let key = key(input.text()?)?;
            let leaves = tree_leaves(input)?;
            let position = input.u32()?;
            let recipient = input.array()?;
            let out = amount(input.array()?)?;
            let fee = amount(input.array()?)?;
            let remainder = remainder_choice(input)?;
            let mut rng = rng(input.array()?);
            let zk = input.array()?;
            let (coin, rule, root) = guard_coin(&key, chain.chain_id, &policy, &leaves, position)?;
            let remainder_rule = remainder.into_rule(&policy, &secret, &mut rng)?;
            let terms = RevealTerms { root, recipient, fee };
            let built = guard_spend(&chain, &key, &coin, &rule, &secret, &terms, out, remainder_rule, &mut rng, zk)
                .map_err(guard_error)?;
            ordinary_out(&chain, &built)
        })
    }

    /// The rule the remainder of a normal spend takes, as read from the input.
    enum RemainderChoice {
        Empty,
        Guard(Option<StopRoot>, TreeRoom),
    }

    fn remainder_choice(input: &mut Input) -> Result<RemainderChoice, String> {
        match input.u8()? {
            0 => Ok(RemainderChoice::Empty),
            1 => {
                let stop = stop_root(input)?;
                Ok(RemainderChoice::Guard(stop, room(input)?))
            }
            _ => Err(String::from("unknown remainder rule kind")),
        }
    }

    impl RemainderChoice {
        /// The remainder's rule: a new Guard rule of the owner's guard secret
        /// and stop root draws a fresh action salt.
        fn into_rule(self, policy: &GuardPolicy, secret: &GuardSecret, rng: &mut StdRng) -> Result<RemainderRule, String> {
            match self {
                Self::Empty => Ok(RemainderRule::Empty),
                Self::Guard(stop, room) => {
                    let stop = stop.ok_or_else(|| String::from("a Guard remainder needs the stop root from the stop card"))?;
                    let rule = GuardRule::new(policy, secret, &stop, rng).map_err(guard_error)?;
                    Ok(RemainderRule::Guard { rule, room })
                }
            }
        }
    }

    /// A transfer of a Guard coin to a new key: the ordinary class with the
    /// override, the remainder going to the new key's number 0 with the
    /// receiver's own Guard rule (its capsule fields) or the empty rule.
    /// Input: as [`ghost_guard_spend`] with the new key's text after the key
    /// text, and in place of the remainder's rule the receiver's (1: 0 the
    /// empty rule; 1 the receiver's override hash, action tag and action salt
    /// (32 each) and the tree room (8 + 8)). Output: that of
    /// [`ordinary_out`].
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_guard_transfer(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let chain = chain(input)?;
            let policy = policy(input)?;
            let secret = secret(input)?;
            let key = key(input.text()?)?;
            let new_key = key_for_claim(input.text()?)?;
            let leaves = tree_leaves(input)?;
            let position = input.u32()?;
            let recipient = input.array()?;
            let out = amount(input.array()?)?;
            let fee = amount(input.array()?)?;
            let receiver_rule = match input.u8()? {
                0 => RemainderRule::Empty,
                1 => {
                    let capsule = Capsule::policy(
                        *policy.address(),
                        *policy.codehash(),
                        &[],
                        input.array()?,
                        input.array()?,
                        input.array()?,
                    )
                    .map_err(|e| e.to_string())?;
                    let rule = GuardRule::from_capsule(&policy, &capsule).map_err(guard_error)?;
                    RemainderRule::Guard { rule, room: room(input)? }
                }
                _ => return Err(String::from("unknown remainder rule kind")),
            };
            let mut rng = rng(input.array()?);
            let zk = input.array()?;
            let (coin, rule, root) = guard_coin(&key, chain.chain_id, &policy, &leaves, position)?;
            let terms = RevealTerms { root, recipient, fee };
            let built = guard_transfer(
                &chain,
                &key,
                &coin,
                &rule,
                &secret,
                &new_key,
                &terms,
                out,
                receiver_rule,
                &mut rng,
                zk,
            )
            .map_err(guard_error)?;
            ordinary_out(&chain, &built)
        })
    }

    /// The words-only spend of a Guard coin: the policy class, `v - fee` into
    /// Guard's escrow slot with the recipient in `instr`. It takes the key's
    /// words and the chain data only: no wallet seed, no guard secret, no stop
    /// root. Input: chain identifier (8), domain (32), the policy (20 + 32),
    /// key text, the tree under the root (as [`ghost_guard_spend`]), the
    /// coin's position (4), fee (32), recipient (20), seed (32),
    /// zero-knowledge randomness (32). Output: transaction hash (32), the
    /// spent marker (32), the zero-value remainder's `C` (32), number (8),
    /// amount word (32), the amount the slot opens with (32), then the
    /// envelope (type `0x53`).
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_guard_words_only_spend(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let chain = chain(input)?;
            let policy = policy(input)?;
            let key = key(input.text()?)?;
            let leaves = tree_leaves(input)?;
            let position = input.u32()?;
            let fee = amount(input.array()?)?;
            let recipient: [u8; 20] = input.array()?;
            let mut rng = rng(input.array()?);
            let zk = input.array()?;
            let (coin, rule, root) = guard_coin(&key, chain.chain_id, &policy, &leaves, position)?;
            let built = words_only_spend(&chain, &key, &coin, &rule, root, fee, &recipient, &mut rng, zk)
                .map_err(guard_error)?;
            verify_policy_reveal(&chain.policy_params(), &built.reveal, &built.proof)
                .map_err(|e| format!("the proof did not verify in the worker: {e}"))?;
            let envelope = policy_envelope(chain.chain_id, &built.reveal, &built.proof)?;
            let mut out = Vec::with_capacity(168 + envelope.len());
            out.extend_from_slice(&keccak256(&envelope));
            out.extend_from_slice(&built.reveal.marker);
            out.extend_from_slice(built.remainder.commitment.as_bytes());
            out.extend_from_slice(&built.remainder.number.to_be_bytes());
            out.extend_from_slice(&built.remainder.amount.to_bytes());
            out.extend_from_slice(&built.reveal.out);
            out.extend_from_slice(&envelope);
            Ok(out)
        })
    }

    /// The fifteen 32-byte words of `slot(marker)` (spec 10, section 7.2).
    fn slot(input: &mut Input) -> Result<EscrowSlot, String> {
        let mut words = [[0u8; 32]; SLOT_WORDS];
        for word in words.iter_mut() {
            *word = input.array()?;
        }
        EscrowSlot::from_words(&words).map_err(guard_error)
    }

    /// The cancel of a words-only spend by the stop card: a policy action
    /// (type `0x54`) that re-commits `remaining - debit` to a new key under a
    /// new Guard rule with a fresh action salt. It needs the stop root that
    /// opens the slot's action tag; the words alone cannot cancel. Input:
    /// chain identifier (8), domain (32), the policy (20 + 32), the slot's
    /// marker (32), the slot's fifteen words (32 each), the stop root (1 +
    /// 32), the wallet seed's words (text) and the guard secret's index (4)
    /// for the new coin's rule, the new key's text, the debit word (32), the
    /// expiry (8), the base fee word (32; the action cost is `G_ACTION` times
    /// it), the head's height (8), the cancel selector (4), seed (32),
    /// zero-knowledge randomness (32). Refuses a cancel with no stop root and
    /// as the client library does. Output: the new coin's `C` (32), marker
    /// (32), amount word (32) and rule (32), the ABI-encoded calldata (516), then the
    /// envelope.
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_guard_cancel(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let chain = chain(input)?;
            let policy = policy(input)?;
            let marker = Marker::from_bytes(input.array()?);
            let slot = slot(input)?;
            let stop = stop_root(input)?;
            let secret = secret(input)?;
            let new_key = key_for_claim(input.text()?)?;
            let debit = amount(input.array()?)?;
            let expiry = input.u64()?;
            let base_fee = wide(input.array()?)?;
            let head_height = input.u64()?;
            let selector = input.array()?;
            let mut rng = rng(input.array()?);
            let zk = input.array()?;
            let stop = stop.ok_or_else(|| String::from("a cancel needs the stop root from the stop card: the words alone cannot cancel"))?;
            let action_cost = action_cost(base_fee).ok_or_else(|| guard_error(ghost_client::GuardError::ActionCostUnknown))?;
            let terms = CancelTerms { debit, expiry, action_cost, head_height, selector };
            let built = guard_cancel(&chain, &policy, &marker, &slot, &stop, &secret, &new_key, &terms, &mut rng, zk)
                .map_err(guard_error)?;
            verify_know_action(&chain.action_params(), &built.statement, &built.proof)
                .map_err(|e| format!("the proof did not verify in the worker: {e}"))?;
            let envelope = built.envelope();
            let mut out = Vec::with_capacity(128 + CANCEL_CALLDATA_BYTES + envelope.len());
            out.extend_from_slice(built.new_coin.commitment.as_bytes());
            out.extend_from_slice(built.new_coin.marker.as_bytes());
            out.extend_from_slice(&built.new_coin.amount.to_bytes());
            out.extend_from_slice(built.new_coin.rule.as_bytes());
            out.extend_from_slice(&built.calldata);
            out.extend_from_slice(&envelope);
            Ok(out)
        })
    }

    /// The release of a Guard slot after the hold. Input: the policy (20 +
    /// 32), the slot's marker (32), its fifteen words (32 each), the head's
    /// height (8) and timestamp (8), the release selector (4). Refuses as
    /// the client library does. Output: the Guard address (20), then the
    /// calldata (36).
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_guard_release(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let policy = policy(input)?;
            let marker = Marker::from_bytes(input.array()?);
            let slot = slot(input)?;
            let head = ChainHead { height: input.u64()?, timestamp: input.u64()? };
            let selector = input.array()?;
            let call = guard_release(&policy, &marker, &slot, &head, selector).map_err(guard_error)?;
            let mut out = call.to.to_vec();
            out.extend_from_slice(&call.data);
            debug_assert_eq!(call.data.len(), RELEASE_CALLDATA_BYTES);
            Ok(out)
        })
    }
}

/// The Poseidon2 reveal: the version 2 coin reveal of the ordinary class
/// (spec 10, section 4) at the proofs crate's scale configuration,
/// `prove_coin_reveal_v2_scale` and `verify_coin_reveal_v2_scale`. The
/// statement, its public fields and their Keccak-256 hashes are those of the
/// shipped reveal; the proof's commitments and transcript are Poseidon2 over
/// BabyBear, its challenges from the degree-8 extension, with 96 queries.
///
/// These calls are for measuring that prover and verifier where the page
/// runs (a browser, a phone). No transaction carries such a proof yet (it is
/// larger than [`PROOF_FIELD_BYTES`]), so there is no envelope: the proof is
/// its bytes. Both calls pass the caller's values to the native functions
/// as they are and refuse exactly what those refuse, with their messages;
/// the only refusals of their own are inputs that do not parse.
mod poseidon2_reveal {
    use super::*;
    use ghost_proofs::{
        CoinRevealV2, CoinRevealV2Request, InputRule, NOTE_V3_BYTES, PROTOCOL_VERSION_2, PolicyRule,
        SaltedCoinOpening, SaltedCoinRemainder, prove_coin_reveal_v2_scale, verify_coin_reveal_v2_scale,
    };

    const _: () = assert!(NOTE_V3_BYTES == NOTE_BYTES);

    /// The chain constants of a version 2 reveal: protocol version 2.
    fn ordinary_params(chain_id: u64, domain: [u8; 32]) -> ChainParams {
        ChainParams { chain_id: chain_id.to_be_bytes(), version: PROTOCOL_VERSION_2, domain }
    }

    /// The public fields of a reveal, in the order both calls write and read
    /// them: root, marker, remainder (32 each), recipient (20), amount out
    /// and fee (32 each), the remainder note (380), the remainder tag (16).
    fn read_reveal(input: &mut Input) -> Result<CoinRevealV2, String> {
        Ok(CoinRevealV2 {
            root: input.array()?,
            marker: input.array()?,
            remainder: input.array()?,
            recipient: input.array()?,
            out: input.array()?,
            fee: input.array()?,
            remainder_note: input.array()?,
            remainder_tag: input.array()?,
        })
    }

    fn push_reveal(out: &mut Vec<u8>, tx: &CoinRevealV2) {
        for field in [
            &tx.root[..],
            &tx.marker,
            &tx.remainder,
            &tx.recipient,
            &tx.out,
            &tx.fee,
            &tx.remainder_note,
            &tx.remainder_tag,
        ] {
            out.extend_from_slice(field);
        }
    }

    /// Proves a version 2 coin reveal with the Poseidon2 parameters.
    ///
    /// Input: chain identifier (8), domain (32); the coin: `s`, `r`, `b` (32
    /// each), salt (16), amount word (32), position (4); how its rule is
    /// opened: the switch (1: 0 a plain coin, 1 the override), the rule's
    /// policy address (20), code hash, params hash, override hash, action
    /// tag and action salt (32 each), the override secret (32); the
    /// remainder: `s`, `r`, `b` (32 each), salt (16), amount word (32); the
    /// remainder's rule (32); root (32), recipient (20), amount out (32), fee
    /// (32), the remainder note (380), the remainder tag (16); the leaves of the tree under the root
    /// (count, 32 each, from position 0), from which the coin's path is
    /// read; zero-knowledge randomness (32).
    ///
    /// Refuses as `prove_coin_reveal_v2_scale` does, before any proving: a
    /// switch other than 0 or 1, the override of a rule with a zero override
    /// hash or with a wrong secret, an amount word above 2^96 - 1, a
    /// remainder with the coin's blinding, amounts that do not balance, and
    /// a coin that is not the leaf at its position under the root.
    ///
    /// Output: the public fields of the reveal (as [`read_reveal`] reads
    /// them), then the proof.
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_poseidon2_reveal_prove(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let params = ordinary_params(input.u64()?, input.array()?);
            let mut opening = SaltedCoinOpening {
                s: input.array()?,
                r: input.array()?,
                b: input.array()?,
                salt: input.array()?,
                v: input.array()?,
                position: input.u32()?,
                path: [[0u8; 32]; TREE_DEPTH],
            };
            let mut spend = InputRule {
                use_override: input.u8()?,
                rule: PolicyRule {
                    policy_address: input.array()?,
                    policy_codehash: input.array()?,
                    params_hash: input.array()?,
                    override_hash: input.array()?,
                    action_tag: input.array()?,
                    action_salt: input.array()?,
                },
                override_secret: input.array()?,
            };
            let mut remainder = SaltedCoinRemainder {
                s: input.array()?,
                r: input.array()?,
                b: input.array()?,
                salt: input.array()?,
                v: input.array()?,
            };
            let remainder_rule: [u8; 32] = input.array()?;
            let request = CoinRevealV2Request {
                root: input.array()?,
                recipient: input.array()?,
                out: input.array()?,
                fee: input.array()?,
                remainder_note: input.array()?,
                remainder_tag: input.array()?,
            };
            let leaves = input.records::<32>()?;
            let zk: [u8; 32] = input.array()?;
            opening.path = witness(&leaves, opening.position as usize, &zeros());

            let proved =
                prove_coin_reveal_v2_scale(&params, &opening, &spend, &remainder, &remainder_rule, &request, zk);
            for secret in [&mut opening.s, &mut opening.r, &mut opening.b, &mut spend.override_secret] {
                wipe(secret);
            }
            for secret in [&mut remainder.s, &mut remainder.r, &mut remainder.b] {
                wipe(secret);
            }
            wipe(&mut opening.salt);
            wipe(&mut remainder.salt);
            let (tx, proof) = proved.map_err(|e| e.to_string())?;

            let mut out = Vec::with_capacity(32 * 5 + 20 + NOTE_BYTES + 16 + proof.as_bytes().len());
            push_reveal(&mut out, &tx);
            out.extend_from_slice(proof.as_bytes());
            Ok(out)
        })
    }

    /// Verifies a version 2 coin reveal's Poseidon2 proof against the
    /// verifier's own chain constants and the reveal's public fields.
    ///
    /// Input: chain identifier (8), domain (32), the public fields of the
    /// reveal (as [`read_reveal`] reads them), then the proof. Refuses as
    /// `verify_coin_reveal_v2_scale` does: an amount out or fee above
    /// 2^96 - 1 before the proof is looked at, then a proof that does not
    /// decode, has the wrong shape or bytes after its end, or does not
    /// verify. Output: nothing.
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_poseidon2_reveal_verify(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let params = ordinary_params(input.u64()?, input.array()?);
            let tx = read_reveal(input)?;
            let proof = Proof::from_bytes(input.rest().to_vec());
            verify_coin_reveal_v2_scale(&params, &tx, &proof).map_err(|e| e.to_string())?;
            Ok(Vec::new())
        })
    }
}

/// The threaded build (feature `threads`, built by `../build.sh` with the
/// nightly toolchain, `+atomics,+bulk-memory,+mutable-globals` and a shared,
/// imported memory) uses a rayon pool for proving and seal verification.
/// Its threads are Web Workers the page starts (`../src/threads.mjs`).
///
/// The worker that calls the exports joins the pool as thread 0. For every
/// other thread the page has already started a Web Worker on the same module
/// and memory, given it a stack and thread-local storage from
/// [`threads::ghost_thread_memory`]; [`threads::ghost_threads_start`] hands
/// it its rayon thread through the page's `ghost.ghost_thread_spawn` import,
/// and that worker runs it with [`threads::ghost_thread_run`]. A proof is the
/// same statement and the same configuration as on one thread; only the work
/// is shared.
#[cfg(feature = "threads")]
mod threads {
    #[cfg(all(target_arch = "wasm32", not(target_feature = "atomics")))]
    compile_error!("the threads feature needs a shared memory: build with +atomics (webapp/build.sh)");

    use std::alloc::{Layout, alloc_zeroed};

    use rayon::{ThreadBuilder, ThreadPoolBuilder};

    use super::ERROR;

    #[link(wasm_import_module = "ghost")]
    unsafe extern "C" {
        /// Hands rayon thread `index` (1 and up) to the Web Worker the page
        /// started for it; 0 when the worker took it.
        fn ghost_thread_spawn(index: usize, thread: *mut ThreadBuilder) -> u32;
    }

    /// Starts the global pool with `count` threads, this one included.
    /// Once only: a second call fails.
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_threads_start(count: usize) -> u32 {
        let built = ThreadPoolBuilder::new()
            .num_threads(count)
            .use_current_thread()
            .spawn_handler(|thread| {
                let index = thread.index();
                let thread = Box::into_raw(Box::new(thread));
                // SAFETY: the import only passes the pointer on to
                // `ghost_thread_run` in the thread's worker.
                if unsafe { ghost_thread_spawn(index, thread) } == 0 {
                    Ok(())
                } else {
                    // SAFETY: the page refused it, so nothing else holds it.
                    drop(unsafe { Box::from_raw(thread) });
                    Err(std::io::Error::other("the page could not start a prover thread"))
                }
            })
            .build_global();
        match built {
            Ok(()) => 0,
            Err(err) => {
                // SAFETY: only the calling worker touches ERROR.
                unsafe { ERROR = format!("the prover threads did not start: {err}") };
                1
            }
        }
    }

    /// Runs rayon thread `thread` in the calling Web Worker. It never returns:
    /// the pool lives as long as the page's worker.
    ///
    /// # Safety
    /// `thread` must come from `ghost_thread_spawn`, once, and the calling
    /// instance must have its own stack and thread-local storage.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ghost_thread_run(thread: *mut ThreadBuilder) {
        // SAFETY: see above.
        unsafe { Box::from_raw(thread) }.run();
    }

    /// Zeroed memory for a thread's stack or thread-local storage, never
    /// freed (the threads never end); null when the layout is not valid or
    /// the memory is full.
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_thread_memory(size: usize, align: usize) -> *mut u8 {
        match Layout::from_size_align(size.max(1), align.max(1)) {
            // SAFETY: the layout's size is not zero.
            Ok(layout) => unsafe { alloc_zeroed(layout) },
            Err(_) => std::ptr::null_mut(),
        }
    }
}

/// The test-depth reveal, only with the `test-tree-depth` feature: a reveal
/// against the root of a coin tree of [`test_depth::TEST_DEPTH_LEVELS`]
/// levels, as the test node of spec 05, RT-1 Part B builds them (ghost-node's
/// `ghosttreetest14` tag), for the tests and scripts/recovery-blackout.sh.
///
/// The STARK is made for 32 levels only, and that node checks a reveal with
/// its stub verifier (spec 05, RT-8 Part B; ghost-node's
/// `core/ghostpriv/ghostprivtest`), which takes exactly
/// `K("ghost/test-proof/v1", binding digest)` in the first 32 bytes of the
/// proof field and zeros after. So the reveal is built as a real one is (the
/// same marker, remainder, note and envelope) and carries that stub, never a
/// proof that claims to be real. The module the page ships is built without
/// the feature and has none of this; it is the last item of this file, so that
/// module's source is the same with or without it.
#[cfg(feature = "test-tree-depth")]
mod test_depth {
    use super::*;
    use ghost_proofs::{coin_reveal_v2_binding, tagged};

    /// Levels of the test node's coin trees: 16,384 leaves each.
    pub const TEST_DEPTH_LEVELS: usize = 14;
    /// The tag of the test node's stub proof.
    const TEST_PROOF_TAG: &str = "ghost/test-proof/v1";

    /// `K("ghost/test-proof/v1", binding digest)`, the digest of a version 2
    /// ordinary reveal (spec 10, section 4.2).
    fn stub(params: &ChainParams, reveal: &CoinRevealV2) -> [u8; 32] {
        tagged(TEST_PROOF_TAG, &[&coin_reveal_v2_binding(params, reveal)])
    }

    /// Whether a proof field is the stub of `reveal`: the stub in its first
    /// 32 bytes and zeros after.
    fn is_stub_proof(params: &ChainParams, reveal: &CoinRevealV2, field: &[u8]) -> bool {
        field.len() == PROOF_FIELD_BYTES
            && field[32..].iter().all(|&byte| byte == 0)
            && field[..32] == stub(params, reveal)
    }

    /// Levels of the coin trees this module's test-depth reveal is made for.
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_test_depth_levels() -> u32 {
        TEST_DEPTH_LEVELS as u32
    }

    /// Builds a partial reveal or a claim against the root of a tree of
    /// [`TEST_DEPTH_LEVELS`] levels, with the stub proof in its proof field.
    /// Input and output: those of [`ghost_prove`], kind 0 (partial) or 1
    /// (claim) only, the leaves those of the 14-level tree under the root;
    /// the zero-knowledge randomness is read and not used. Nothing is proved
    /// in place of a refused reveal: a test node needs no decoy.
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_prove_test_depth(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let chain_id = input.u64()?;
            let params = params(chain_id, input.array()?);
            let claim = match input.u8()? {
                0 => false,
                1 => true,
                _ => return Err(String::from("a test-depth reveal is a partial reveal or a claim")),
            };
            let root: [u8; 32] = input.array()?;
            let recipient = input.array()?;
            let out = amount(input.array()?)?;
            let fee = amount(input.array()?)?;
            let number = input.u64()?;
            let value = amount(input.array()?)?;
            let position = input.u32()? as usize;
            let salt = salt_of(&input.array()?)?;
            let leaves = input.records::<32>()?;
            let mut rng = rng(input.array()?);
            let _zk: [u8; 32] = input.array()?;
            let key = key(input.text()?)?;
            let new_key = if claim { Some(key_for_claim(input.text()?)?) } else { None };
            let salt = salt.ok_or_else(|| String::from(NO_SALT))?;

            // The coin must be the leaf at its position of the 14-level tree
            // under the root.
            let z = zeros();
            let commit = key.coin_commit_with_salt(number, value, Rule::EMPTY, salt).map_err(|e| e.to_string())?;
            let held = leaves.len() <= 1 << TEST_DEPTH_LEVELS
                && leaves.get(position) == Some(commit.commitment.as_bytes())
                && climb(leaves, 0, TEST_DEPTH_LEVELS, &z).first().copied().unwrap_or(z[TEST_DEPTH_LEVELS]) == root;
            if !held {
                return Err(String::from("the coin is not in the 14-level tree under the chosen root"));
            }

            // The remainder, as the client library builds it: the same key's
            // next number for a partial reveal, the new key's number 0 for a
            // claim, salted under a fresh salt.
            let holder = match &new_key {
                Some(new_key) if new_key.key_bytes().as_bytes() == key.key_bytes().as_bytes() => {
                    return Err(String::from("a claim must go to a new key"));
                }
                Some(new_key) => new_key,
                None => &key,
            };
            let next = if claim {
                0
            } else {
                number.checked_add(1).ok_or_else(|| String::from("the key has no commitment number left"))?
            };
            let left = value
                .wei()
                .checked_sub(out.wei())
                .and_then(|wei| wei.checked_sub(fee.wei()))
                .and_then(|wei| Amount::new(wei).ok())
                .ok_or_else(|| String::from("the amounts do not balance: out and fee are more than the coin holds"))?;
            let remainder_salt = Salt::random(&mut rng);
            let remainder =
                holder.coin_commit_with_salt(next, left, Rule::EMPTY, remainder_salt).map_err(|e| e.to_string())?;
            // Its note is note version 3 with the empty rule's capsule, 380
            // bytes, as the version 2 reveal binds it.
            let contents = NoteContents::salted_coin(next, left, Rule::EMPTY, remainder_salt);
            let remainder_note = encrypt_note(
                &holder.note_key(),
                chain_id,
                &remainder.commitment,
                &contents,
                &Capsule::empty(),
                &mut rng,
            );

            let reveal = CoinRevealV2 {
                root,
                marker: *commit.marker.as_bytes(),
                remainder: *remainder.commitment.as_bytes(),
                remainder_note,
                recipient,
                out: out.to_bytes(),
                fee: fee.to_bytes(),
                remainder_tag: ghost_client::lookup::lookup_tag(&holder.note_key(), next),
            };
            let proof = Proof::from_bytes(stub(&params, &reveal).to_vec());
            let envelope = encode_envelope(chain_id, &reveal, &proof)?;

            let mut result = Vec::with_capacity(136 + envelope.len());
            result.extend_from_slice(&keccak256(&envelope));
            result.extend_from_slice(&reveal.marker);
            result.extend_from_slice(&reveal.remainder);
            result.extend_from_slice(&next.to_be_bytes());
            result.extend_from_slice(&left.to_bytes());
            result.extend_from_slice(&envelope);
            Ok(result)
        })
    }

    /// [`ghost_decode_envelope`] as the test node decodes a reveal: the same
    /// input, checks and output, and a proof field that is the stub of the
    /// reveal's binding digest is taken as its verifier takes it; any other
    /// proof is verified as a STARK. The tests' stand-in node uses it for a
    /// test-depth reveal.
    #[unsafe(no_mangle)]
    pub extern "C" fn ghost_decode_envelope_test_depth(ptr: *const u8, len: usize) -> u32 {
        run(ptr, len, |input| {
            let chain_id = input.u64()?;
            let params = params(chain_id, input.array()?);
            let envelope = input.rest();
            let (reveal, field) = decode_envelope(chain_id, envelope)?;
            if !is_stub_proof(&params, &reveal, field) {
                verify_any(&params, &reveal, field).map_err(|e| format!("the proof does not verify: {e}"))?;
            }
            Ok(decoded_out(envelope, &reveal))
        })
    }
}
