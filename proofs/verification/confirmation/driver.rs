// Offline confirmation fixture. The two confirmation modules are unmodified.
// Header selection, local envelope approval and digests are test observations.
extern crate self as ghost_proofs;

use account::verify_envelope;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt;

type Hash = [u8; 32];
type ChainParams = u8;
type AccessListEntry = ();
pub type CoinSpendError = ();
pub type DataError = ();

const ID: u64 = 7;
const GENESIS: Hash = [11; 32];
const INCLUDED: Hash = [40; 32];
const SENDER: [u8; 20] = [3; 20];
const SCHEME: u16 = 1;
const RESCUE_PUBLIC_KEY_BYTES: usize = 1344;
const SLH_DSA_SIGNATURE_BYTES: usize = 7856;
// SIGNATURE_LIMITS

// PROTOCOL
// SETTLE
// PROOF
// TAG_WIDTH
// NOTES
// REVEAL_TYPE
// REVEAL_VERSION
// MAXIMUM
// COIN_ENTRY
// DATA_ENTRY
// SALT
// ACCOUNT

mod spend {
    use super::*;
    // SPEND
}
use spend::COIN_REVEAL_BYTES;

mod data_wire {
    use super::*;
    // WIRE
}
use data_wire::{DATA_REVEAL_BYTES, DATA_REVEAL_TX_TYPE};

mod commit {
    use super::*;
    // PAYLOAD

    pub fn salted_coin_commitment(f: &Fingerprint, amount: Amount) -> Commitment {
        let mut key = f.0.to_vec();
        key.extend(amount.to_bytes());
        Commitment::from_bytes(hash::k("coin", &key))
    }

    pub fn salted_data_commitment(f: &Fingerprint) -> Commitment {
        Commitment::from_bytes(hash::k("data", &f.0))
    }
}
use commit::{SALTED_COMMIT_DATA_BYTES, SALTED_COMMIT_FORMAT_VERSION};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bytes<const N: usize>([u8; N]);

impl<const N: usize> Bytes<N> {
    fn from_bytes(bytes: [u8; N]) -> Self {
        Self(bytes)
    }
    fn as_bytes(&self) -> &[u8; N] {
        &self.0
    }
}
type Fingerprint = Bytes<32>;
type Salt = Bytes<SALT_BYTES>;
type Commitment = Bytes<32>;
type Marker = Bytes<32>;

mod hash {
    use super::*;

    // Opaque tokens distinguish the complete ordered bytes in one trial.
    thread_local! {
        static TOKENS: RefCell<BTreeMap<(String, Vec<u8>),Hash>> = const { RefCell::new(BTreeMap::new()) };
    }

    pub fn clear() {
        TOKENS.with_borrow_mut(BTreeMap::clear);
    }

    pub fn k(tag: &str, bytes: &[u8]) -> Hash {
        TOKENS.with_borrow_mut(|table| {
            let mut token = [250; 32];
            token[..8].copy_from_slice(&(table.len() as u64).to_be_bytes());
            *table.entry((tag.to_owned(), bytes.to_vec())).or_insert(token)
        })
    }

    pub fn keccak256(bytes: &[u8]) -> Hash {
        k("tx", bytes)
    }
}

fn receipts_root<T: AsRef<[u8]>>(rows: &[T]) -> Hash {
    let names: Vec<u8> = rows.iter().flat_map(|r| hash::k("item", r.as_ref())).collect();
    hash::k("list", &names)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptError {
    Receipt { receipt: usize, reason: &'static str },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AccountTxError {
    Length,
}
macro_rules! display_error {
    ($name:ty) => {
        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{self:?}")
            }
        }
        impl std::error::Error for $name {}
    };
}
display_error!(ReceiptError);
display_error!(AccountTxError);

mod receipts {
    use super::*;
    use hash::k;
    // RECEIPT
}
use receipts::{AppendedLeaf, CoinRecord};

mod seal {
    // HEADER
}

mod header_sample {
    use super::*;
    // NETWORK
}
use header_sample::Network;

struct Tail {
    network: Network,
    tip_height: u64,
    leaf_count: u64,
    parent_hash: Option<Hash>,
    headers: Vec<Vec<u8>>,
    hashes: Vec<Hash>,
}

pub struct ProvenChain {
    tail: Tail,
}

impl ProvenChain {
    // SAMPLED
}

struct Held {
    rlp: Vec<u8>,
}
pub struct HeaderChain {
    start_height: u64,
    best: Vec<Hash>,
    headers: BTreeMap<Hash, Held>,
}

impl HeaderChain {
    // HELD
}

mod account {
    use super::*;
    // ACCOUNT_TYPE
    #[derive(Clone)]
    pub struct Signed {
        pub tx: AccountTx,
        pub sender: [u8; 20],
        pub scheme: u16,
        pub hash: Hash,
    }

    thread_local! {
        pub static APPROVED: RefCell<Option<(Vec<u8>, Signed)>> = const { RefCell::new(None) };
    }

    pub fn verify_envelope(bytes: &[u8], id: u64, genesis: &Hash) -> Result<Signed, AccountTxError> {
        APPROVED.with_borrow(|value| {
            let (input, signed) = value.as_ref().ok_or(AccountTxError::Length)?;
            if input != bytes || id != signed.tx.chain_id || *genesis != GENESIS {
                return Err(AccountTxError::Length);
            }
            Ok(signed.clone())
        })
    }
}

// FUNDING
impl CommitFunding {
    // VERIFY
}

pub struct FoundData;
pub struct RecoveredCoin;
pub struct BuiltCoinReveal(Vec<u8>);
pub struct BuiltDataReveal(Vec<u8>);

impl BuiltCoinReveal {
    fn encode_for(&self, _: &ProvenChain, _: &RecoveredCoin) -> Result<Vec<u8>, CoinSpendError> {
        Ok(self.0.clone())
    }
}
impl BuiltDataReveal {
    fn encode_for(&self, _: &ProvenChain, _: &FoundData) -> Result<Vec<u8>, DataError> {
        Ok(self.0.clone())
    }
}

mod confirmation;
pub use confirmation::{CoinAction, ConfirmationError, Inclusion, PendingReveal};

// Encode fixture fields independently of the production RLP reader.
fn framed(bytes: &[u8], base: u8) -> Vec<u8> {
    let mut out = Vec::new();
    if base == 0x80 && bytes.len() == 1 && bytes[0] < 0x80 {
        return bytes.to_vec();
    }
    if bytes.len() < 56 {
        out.push(base + bytes.len() as u8);
    } else if bytes.len() < 256 {
        out.extend([base + 56, bytes.len() as u8]);
    } else {
        out.push(base + 57);
        out.extend(u16::try_from(bytes.len()).unwrap().to_be_bytes());
    }
    out.extend(bytes);
    out
}
fn field(bytes: &[u8]) -> Vec<u8> {
    framed(bytes, 0x80)
}
fn list(items: &[Vec<u8>]) -> Vec<u8> {
    framed(&items.concat(), 0xc0)
}

fn header(tx: Hash, receipts: Hash) -> Vec<u8> {
    let zero = field(&[0; 32]);
    let mut items = vec![zero; 23];
    items[2] = field(&[0; 20]);
    items[4] = field(&tx);
    items[5] = field(&receipts);
    items[6] = field(&[0; 256]);
    for (i, n) in [(7, 1), (8, 5), (9, 70), (10, 1), (11, 4), (15, 1)] {
        items[i] = field(&[n]);
    }
    items[12] = field(&[]);
    items[14] = field(&[0; 8]);
    list(&items)
}

fn receipt(kind: u8, status: u8, logs: &[Vec<u8>]) -> Vec<u8> {
    let success = if status == 0 { field(&[]) } else { field(&[status]) };
    let mut out = vec![kind];
    out.extend(list(&[success, field(&[1]), field(&[0; 256]), list(logs)]));
    out
}

fn log(account: &[u8], topics: &[Hash], data: &[u8]) -> Vec<u8> {
    list(&[
        field(account),
        list(&topics.iter().map(|x| field(x)).collect::<Vec<_>>()),
        field(data),
    ])
}

const TREE: u32 = 0x01020304;
const POSITION: u32 = 0x05060708;
const MARKER: Hash = [17; 32];
const LEAF: Hash = [51; 32];
const NOTE: [u8; 380] = [67; 380];
const PARTY: [u8; 20] = [71; 20];
const SALT_WORD: [u8; 16] = [31; 16];

struct Input {
    bytes: Vec<u8>,
    account: [u8; 20],
    topics: Vec<Hash>,
    data: Vec<u8>,
    leaf: Hash,
    funding: Option<CommitFunding>,
}

fn funding(flavor: u8, change: u8) -> Input {
    let coin = flavor == 3;
    let value = match (coin, change) {
        (true, 46) => 0,
        (false, 46) => DATA_RESERVE_WEI - 1,
        (true, _) => 50,
        (false, _) => DATA_RESERVE_WEI,
    };
    let to = if change == 49 {
        Some([5; 20])
    } else if coin {
        Some(COIN_COMMIT_ENTRY)
    } else {
        Some(DATA_COMMIT_ENTRY)
    };
    let mut payload = vec![0, 3];
    payload.extend([20; 32]);
    payload.extend(SALT_WORD);
    payload.extend(NOTE);
    payload.extend([9; 16]);
    if change == 24 {
        payload[1] = 2;
    }
    if change == 25 {
        payload.pop();
    }
    let mut bytes = vec![0x52, flavor];
    bytes.extend(&payload);
    let tx = AccountTx {
        chain_id: ID,
        nonce: 3,
        max_priority_fee_per_gas: 1,
        max_fee_per_gas: 2,
        gas_limit: 290000,
        to,
        value,
        data: payload,
        access_list: Vec::new(),
    };
    let mut signed = account::Signed {
        tx: tx.clone(),
        sender: SENDER,
        scheme: SCHEME,
        hash: hash::keccak256(&bytes),
    };
    match change {
        41 => signed.sender[0] += 1,
        42 => signed.scheme += 1,
        43 => signed.tx.nonce += 1,
        45 => signed.hash = [22; 32],
        _ => {}
    }
    account::APPROVED.with_borrow_mut(|stored| *stored = (change != 44).then_some((bytes.clone(), signed)));
    let terms = CommitFundingTerms {
        chain_id: ID,
        genesis_hash: GENESIS,
        sender: SENDER,
        scheme: SCHEME,
        nonce: 3,
        max_priority_fee_per_gas: 1,
        max_fee_per_gas: 2,
        debit_limit: value + 580000,
    };
    let funding = Some(CommitFunding {
        tx,
        terms,
        max_debit: value + 580000,
    });
    let id = Fingerprint::from_bytes([20; 32]);
    let amount = Amount::new(value).unwrap();
    let (account, tag, leaf) = if coin {
        (
            receipts::COIN_TREE_ACCOUNT,
            receipts::TAG_COMMIT_RECEIPT,
            commit::salted_coin_commitment(&id, amount),
        )
    } else {
        (
            receipts::DATA_TREE_ACCOUNT,
            receipts::TAG_DATA_COMMIT_RECEIPT,
            commit::salted_data_commitment(&id),
        )
    };
    let mut data = TREE.to_be_bytes().to_vec();
    data.extend(POSITION.to_be_bytes());
    data.extend(leaf.as_bytes());
    if coin {
        data.extend(amount.to_bytes());
    }
    data.extend(NOTE);
    data.extend(SALT_WORD);
    Input {
        bytes,
        account,
        topics: vec![hash::k(tag, &[])],
        data,
        leaf: *leaf.as_bytes(),
        funding,
    }
}

fn reveal(flavor: u8, change: u8) -> Input {
    let coin = flavor == 0;
    let mut bytes = if coin { vec![0; 1_638_987] } else { vec![0; 1_638_747] };
    bytes[0] = if coin { 0x50 } else { 0x51 };
    bytes[2] = if coin { 2 } else { 1 };
    bytes[3..11].copy_from_slice(&ID.to_be_bytes());
    bytes[11..43].copy_from_slice(&MARKER);
    bytes[43..75].fill(23);
    bytes[107..127].copy_from_slice(&PARTY);
    let mut data = Vec::new();
    let (account, tag) = if coin {
        bytes[75..107].copy_from_slice(&LEAF);
        bytes[158] = 9;
        bytes[1_638_591..1_638_971].copy_from_slice(&NOTE);
        data.extend(TREE.to_be_bytes());
        data.extend(POSITION.to_be_bytes());
        data.extend(LEAF);
        data.extend(NOTE);
        data.extend(PARTY);
        data.extend([0; 31]);
        data.push(9);
        (receipts::COIN_TREE_ACCOUNT, receipts::TAG_REVEAL_RECEIPT)
    } else {
        bytes[106] = if change == 28 { 3 } else { flavor };
        data.push(bytes[106]);
        data.extend(PARTY);
        (receipts::DATA_TREE_ACCOUNT, receipts::TAG_DATA_REVEAL_RECEIPT)
    };
    match change {
        24 => bytes[2] = 9,
        25 => {
            bytes.pop();
        }
        26 => bytes[if coin { 107 } else { 75 }] ^= 1,
        27 => bytes[158] ^= 1,
        29 => bytes[10] ^= 1,
        47 => bytes[0] = 0x53,
        _ => {}
    }
    Input {
        bytes,
        account,
        topics: vec![hash::k(tag, &[]), MARKER],
        data,
        leaf: LEAF,
        funding: None,
    }
}

fn effect(input: &Input, flavor: u8, change: u8) -> Vec<u8> {
    let mut account = input.account;
    let mut topics = input.topics.clone();
    let mut data = input.data.clone();
    let coin = flavor == 0;
    let signed = flavor >= 3;
    match change {
        13 => account[0] ^= 1,
        14 => topics[0][0] ^= 1,
        16 => topics.push([0; 32]),
        19 => {
            data.pop();
        }
        20 if signed => data[8] ^= 1,
        20 => topics[1][0] ^= 1,
        21 => {
            data[if coin {
                8
            } else if signed {
                40
            } else {
                0
            }] ^= 1
        }
        22 => {
            data[if coin {
                40
            } else if signed {
                100
            } else {
                1
            }] ^= 1
        }
        26 if signed => *data.last_mut().unwrap() ^= 1,
        _ => {}
    }
    let mut logs = vec![log(&account, &topics, &data)];
    if change == 12 {
        logs.clear();
    }
    if change == 15 {
        logs.push(log(&SENDER, &[], &[]));
    }
    let kind = if change == 11 { 0x54 } else { input.bytes[0] };
    let status = match change {
        10 => 0,
        17 => 2,
        _ => 1,
    };
    let mut bytes = receipt(kind, status, &logs);
    if change == 18 {
        bytes.resize(1025, 0);
    }
    bytes
}

fn sampled(header: &[u8], first: u64, hashes: &[u8], parent: Option<Hash>, network: Network) -> ProvenChain {
    let leaf_count = first + hashes.len() as u64;
    ProvenChain {
        tail: Tail {
            network,
            tip_height: leaf_count - 1,
            leaf_count,
            parent_hash: parent,
            hashes: hashes.iter().map(|&n| [n; 32]).collect(),
            headers: vec![header.to_vec(); hashes.len()],
        },
    }
}

fn network() -> Network {
    Network {
        genesis: GENESIS,
        params: 1,
    }
}

fn best_chain(header: &[u8], change: u8) -> HeaderChain {
    let mut best = vec![GENESIS, [14; 32], [15; 32], [16; 32], [17; 32], INCLUDED];
    match change {
        33 => best[5] = [90; 32],
        34 => best[0] = [90; 32],
        35 => {
            best.drain(..5);
        }
        _ => {}
    }
    let mut headers = BTreeMap::new();
    if change != 36 {
        headers.insert(INCLUDED, Held { rlp: header.to_vec() });
    }
    HeaderChain {
        start_height: if change == 35 { 5 } else { 0 },
        best,
        headers,
    }
}

fn code(e: ConfirmationError) -> u64 {
    use ConfirmationError::*;
    match e {
        Network => 1,
        Block => 2,
        Body => 3,
        Transactions => 4,
        Receipts => 5,
        Transaction => 6,
        Funding(_) => 7,
        Receipt(_) => 8,
        Effect => 9,
        CoinTree => unreachable!(),
    }
}

fn tracked(input: &Input, flavor: u8, branch: &ProvenChain) -> PendingReveal {
    let (bytes, pending) = if flavor == 0 {
        BuiltCoinReveal(input.bytes.clone())
            .encode_tracked(branch, &RecoveredCoin)
            .unwrap()
    } else {
        BuiltDataReveal(input.bytes.clone())
            .encode_tracked(branch, &FoundData)
            .unwrap()
    };
    assert_eq!(bytes, input.bytes);
    assert_eq!(pending.transaction_hash(), hash::keccak256(&bytes));
    pending
}

fn locate(item: &AppendedLeaf, input: &Input) {
    assert_eq!((item.tree_index, item.position), (TREE, POSITION));
    assert_eq!(item.leaf.as_bytes(), &input.leaf);
    assert_eq!(item.note, NOTE);
    assert_eq!(item.salt.map(|s| s.0), input.funding.is_some().then_some(SALT_WORD));
}

fn trial(flavor: u8, slot: usize, change: u8) {
    hash::clear();
    let input = if flavor >= 3 {
        funding(flavor, change)
    } else {
        reveal(flavor, change)
    };
    let expected = hash::keccak256(&input.bytes);
    let mut txs = vec![vec![0x52, 10]; 3];
    let mut logs = vec![receipt(0x52, 1, &[]); 3];
    txs[slot] = input.bytes.clone();
    logs[slot] = effect(&input, flavor, change);
    let adjacent = (slot + 1) % 3;
    match change {
        1 => {
            logs.pop();
        }
        2 => txs[slot].clear(),
        3 => logs[slot].clear(),
        7 => *txs[slot].last_mut().unwrap() ^= 1,
        8 => txs[adjacent] = input.bytes.clone(),
        9 => logs.swap(slot, adjacent),
        51 => {
            txs.clear();
            logs.clear();
        }
        _ => {}
    }
    let mut root_t = receipts_root(&txs);
    let mut root_r = receipts_root(&logs);
    if matches!(change, 5 | 39) {
        root_t[0] ^= 1;
    }
    if matches!(change, 6 | 39) {
        root_r[0] ^= 1;
    }
    let mut header = header(root_t, root_r);
    if change == 4 {
        header.pop();
    }
    let mut net = network();
    if change == 30 {
        net.params += 1;
    }
    if change == 31 {
        net.genesis[0] ^= 1;
    }
    let approval = sampled(&header, 5, &[40], None, network());
    let selected = if change == 32 {
        sampled(&header, 6, &[41, 42], Some(INCLUDED), net)
    } else {
        sampled(&header, 5, &[40, 41, 42], None, net)
    };
    let height = if change == 38 { 0 } else { 5 };
    let result = if let Some(request) = &input.funding {
        request
            .confirm(&selected, height, expected, &txs, &logs)
            .map(|confirmed| {
                locate(confirmed.appended(), &input);
                confirmed.inclusion()
            })
    } else {
        tracked(&input, flavor, &approval).confirm(&selected, height, &txs, &logs)
    };
    let (check, index) = match result {
        Ok(item) => {
            assert_eq!(item.transaction_hash(), expected);
            assert_eq!(item.block_hash(), INCLUDED);
            assert_eq!(item.height(), 5);
            (0, item.transaction_index() + 1)
        }
        Err(e) => (code(e), 0),
    };
    let action = CoinAction {
        chain_id: ID,
        genesis: GENESIS,
        transaction_hash: expected,
        commitment: if change == 37 { [42; 32] } else { input.leaf },
    };
    let branch = best_chain(&header, change);
    let full = match action.confirm(&branch, height, INCLUDED, &txs, &logs) {
        Ok(append) => {
            locate(&append, &input);
            0
        }
        Err(e) => code(e),
    };
    println!("[{flavor},{slot},{change},{check},{index},{full}],");
}

fn recheck() {
    hash::clear();
    let input = reveal(0, 0);
    let txs = [input.bytes.clone()];
    let logs = [effect(&input, 0, 0)];
    let header = header(receipts_root(&txs), receipts_root(&logs));
    let chain = sampled(&header, 5, &[40], None, network());
    // A changed decoder can refuse the initial inclusion. Record that error
    // for each recheck so the comparison observes it without a panic.
    let entry = tracked(&input, 0, &chain).confirm(&chain, 5, &txs, &logs);
    let mut other = network();
    other.params += 1;
    println!("def rechecks : List (List Nat) := [");
    for (first, path, parent, net) in [
        (5, &[40][..], None, network()),
        (5, &[40, 41], None, network()),
        (5, &[40, 41, 42], None, network()),
        (4, &[39], None, network()),
        (4, &[39, 55, 56, 57], None, network()),
        (6, &[41, 42, 43], Some(INCLUDED), network()),
        (5, &[40, 41, 42], None, other),
        (5, &[40, 64], None, network()),
        (4, &[39, 40, 64, 65], None, network()),
    ] {
        let next = sampled(&header, first, path, parent, net);
        let block = next.hash_at(5).map_or(0, |h| h[0]);
        let held = u8::from(next.header_at(5).is_some());
        let tip = next.tip_height();
        let (err, depth, yes) = match &entry {
            Err(e) => (code(e.clone()), 0, 0),
            Ok(entry) => match (entry.depth_at(&next), entry.settled_at(&next)) {
                (Ok(d), Ok(settled)) => (0, d, u8::from(settled)),
                (Err(e), Err(s)) => {
                    assert_eq!(e, s);
                    (code(e), 0, 0)
                }
                _ => unreachable!(),
            },
        };
        println!("[{},{tip},{held},{block},{err},{depth},{yes}],", net.params);
    }
    println!("]");
}

struct Once<'a> {
    data: &'a [u8],
    used: Cell<bool>,
}
impl AsRef<[u8]> for Once<'_> {
    fn as_ref(&self) -> &[u8] {
        assert!(!self.used.replace(true));
        self.data
    }
}

fn limits() {
    let unit = vec![4; 16384];
    let extra = vec![5; 16385];
    let blank = header([0; 32], [0; 32]);
    println!("def budgets : List (List Nat) := [");
    for (count, tbytes, rbytes) in [
        (0, 0, 0),
        (1, 1, 1),
        (4097, 4097, 4097),
        (4096, 67108864, 4096),
        (4096, 67108865, 4096),
        (4096, 4096, 67108864),
        (4096, 4096, 67108865),
    ] {
        hash::clear();
        let rows = |n: usize| {
            let mut parts = if n == count {
                vec![&unit[..1]; count]
            } else {
                vec![unit.as_slice(); count]
            };
            if n > 67108864 {
                parts[0] = &extra;
            }
            parts
        };
        let failed = confirmation::check_pair(&blank, [99; 32], &rows(tbytes), &rows(rbytes))
            .err()
            .expect("the header has different roots");
        println!("[{count},{tbytes},{rbytes},{}],", code(failed));
    }
    println!("]");
    hash::clear();
    let input = reveal(1, 0);
    let ok = effect(&input, 1, 0);
    let other = receipt(0x52, 1, &[]);
    let mut txs = vec![&[0x52, 2][..]; 4096];
    let mut receipts = vec![other.as_slice(); 4096];
    println!("def endSlots : List Nat := [");
    for i in [0, 1, 127, 128, 255, 256, 4095] {
        txs[i] = &input.bytes;
        receipts[i] = &ok;
        let body = header(receipts_root(&txs), receipts_root(&receipts));
        let chain = sampled(&body, 5, &[40], None, network());
        let wrap = |data| Once {
            data,
            used: Cell::new(false),
        };
        let once_t = txs.iter().copied().map(wrap).collect::<Vec<_>>();
        let once_r = receipts.iter().copied().map(wrap).collect::<Vec<_>>();
        let found = tracked(&input, 1, &chain).confirm(&chain, 5, &once_t, &once_r);
        assert!(once_t.iter().chain(once_r.iter()).all(|item| item.used.get()));
        println!(
            "{},",
            found.map_or_else(|e| 10000 + code(e) as usize, |v| v.transaction_index())
        );
        txs[i] = &[0x52, 2];
        receipts[i] = &other;
    }
    println!("]");
}

mod layout {
    use super::*;
    // LIMITS
    // OFFSETS

    pub fn widths() {
        let fields = [
            MAX_ITEMS,
            MAX_LIST_BYTES,
            MAX_ENVELOPE,
            SALTED_COMMIT_DATA_BYTES,
            COIN_REVEAL_BYTES,
            DATA_REVEAL_BYTES,
            receipts::REVEAL_V2_LOG_BYTES,
            MARKER,
            WORD,
            ADDRESS,
            OUT,
            OUT_END,
            spend::NOTE_START,
            NOTE_BYTES,
            LOOKUP_TAG_BYTES,
        ];
        println!("def widths : List Nat := {fields:?}");
        let tags = [account::ACCOUNT_TX_TYPE, REVEAL_TX_TYPE, DATA_REVEAL_TX_TYPE];
        println!("def kinds : List Nat := {tags:?}");
        println!("def settle : Nat := {SETTLE_DEPTH}");
        println!("def reserve : Nat := {DATA_RESERVE_WEI}");
        println!("def maxAmount : Nat := {V_MAX}");
    }
}

fn main() {
    println!("namespace Ghost.Confirmation.Observed");
    layout::widths();
    println!("def cases : List (List Nat) := [");
    for flavor in 0..=4 {
        for slot in 0..=2 {
            trial(flavor, slot, 0);
        }
        for change in [
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 30, 31, 32, 33,
            34, 35, 36, 37, 38, 39, 51,
        ] {
            trial(flavor, 1, change);
        }
        if flavor < 3 {
            for change in [27, 29, 47] {
                trial(flavor, 2, change);
            }
            if flavor != 0 {
                trial(flavor, 2, 28);
            }
        } else {
            for change in [41, 42, 43, 44, 45, 46, 49] {
                trial(flavor, 0, change);
            }
        }
    }
    println!("]");
    recheck();
    limits();
    println!("end Ghost.Confirmation.Observed");
}
