//! Compile the staged production methods unchanged. Only their observations and
//! the surrounding containers are fixtures. No network, prover or digest library.
use std::cell::RefCell;
use std::fmt::{self, Debug};

type Word = [u8; 32];
type Commitment = Word;
type Network = u8;
mod header_sample {
    pub type Network = super::Network;
}
mod ghost_proofs {
    pub struct AbsenceWitness;
}

use ghost_proofs::AbsenceWitness;

struct Tail {
    network: Network,
    tip_hash: Word,
    tip_height: u64,
}
pub struct ProvenChain {
    tail: Tail,
    old: Option<Word>,
    quote: Result<Amount, FeeError>,
}
struct HeaderRoots {
    coin_tree_root: Word,
}
struct Field(Word);
impl Field {
    fn as_bytes(&self) -> &Word {
        &self.0
    }
}
pub struct Proof(Vec<u8>);
impl Proof {
    fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}
struct BuiltReveal {
    reveal: CoinRevealV2,
    proof: Proof,
}
pub struct FoundCoin {
    commitment: Word,
    tree_index: u32,
    position: u32,
    marker: Field,
}
pub struct RecoveredCoin {
    coin: FoundCoin,
    tip: CheckedTip,
    chain_id: u64,
    status: CoinStatus,
}
pub struct DataCommit {
    marker: Field,
    content_fingerprint: Field,
}
pub struct FoundData {
    commit: DataCommit,
    tip: CheckedTip,
    chain_id: u64,
    root: Word,
    status: DataMarkerStatus,
}
pub enum CoinHistoryError {
    WrongContext,
}
pub enum DataMarkerError {
    WrongTip,
}
#[derive(Debug)]
pub enum CoinSpendError {
    WrongContext,
    Spent,
    Empty,
    Waiting,
    RecordMismatch,
    ProofSize,
    FeeRange,
    FeeHeader,
    FeeWindow,
    FeeCover,
}
#[derive(Debug)]
pub enum DataError {
    WrongTip,
    Spent,
    RecordMismatch,
    ProofSize,
    Fee,
    FeeRange,
    FeeHeader,
    FeeWindow,
    FeeCover,
}

include!("production.rs");

#[derive(Default)]
struct Calls {
    trace: Vec<String>,
    bytes: Option<Vec<u8>>,
}
thread_local! { static CALLS: RefCell<Calls> = RefCell::default(); }
impl ProvenChain {
    fn recovery_roots_at(&self, height: u64) -> Option<HeaderRoots> {
        CALLS.with_borrow_mut(|log| log.trace.push(format!(".ancestor {height}")));
        self.old.map(|coin_tree_root| HeaderRoots { coin_tree_root })
    }
}
impl FeeClass {
    fn quote(self, current: &ProvenChain, requested: Option<u128>) -> Result<Amount, FeeError> {
        let class = match self {
            Self::Coin => "coin",
            Self::Data => "data",
        };
        let amount = requested.expect("an explicit request").to_be_bytes();
        CALLS.with_borrow_mut(|log| log.trace.push(format!(".price .{class} {amount:?}")));
        current.quote
    }
}
fn keccak256(b: &[u8]) -> Word {
    // An arbitrary result. Compare the actual argument separately.
    CALLS.with_borrow_mut(|log| {
        log.trace.push(".track".into());
        log.bytes = Some(b.to_vec());
    });
    word(99)
}

const CHAIN: u64 = 0x0102_0304_0506_0708;
const FEE: u128 = 0x010203;
fn pattern<const N: usize>(seed: u8) -> [u8; N] {
    std::array::from_fn(|i| seed.wrapping_add(i as u8))
}
fn word(seed: u8) -> Word {
    pattern(seed)
}

fn proof(n: usize) -> Proof {
    let mut bytes = vec![37; n];
    if n > 0 {
        bytes[0] = 17;
        bytes[n - 1] = 89;
    }
    Proof(bytes)
}

// Construct a second frame by absolute offsets, independent of Rust append order.
fn expected(kind: u8, proof: &[u8]) -> Vec<u8> {
    let coin = kind == 0;
    let mut out = vec![0; if coin { 1_638_987 } else { 1_638_747 }];
    out[0] = if coin { 80 } else { 81 };
    out[2] = if coin { 2 } else { 1 };
    out[3..11].copy_from_slice(&CHAIN.to_be_bytes());
    out[11..43].copy_from_slice(&word(10));
    out[43..75].copy_from_slice(&word(11));
    out[175..191].copy_from_slice(&FEE.to_be_bytes());
    out[191..191 + proof.len()].copy_from_slice(proof);
    if coin {
        out[75..107].copy_from_slice(&word(12));
        out[107..127].copy_from_slice(&pattern::<20>(13));
        out[127..159].copy_from_slice(&word(14));
        out[1_638_591..1_638_971].copy_from_slice(&pattern::<380>(15));
        out[1_638_971..].copy_from_slice(&pattern::<16>(16));
    } else {
        out[106] = kind;
        out[107..127].copy_from_slice(&pattern::<20>(29));
        out[1_638_591..1_638_623].copy_from_slice(&word(18));
    }
    out
}

fn report<E: Debug>(kind: u8, id: u8, proof: &Proof, result: Result<(Vec<u8>, PendingReveal), E>) {
    let calls = CALLS.take();
    let (status, exact) = match result {
        Ok((bytes, pending)) => {
            let exact = proof.0.len() <= 1_638_400
                && bytes == expected(kind, &proof.0)
                && calls.bytes.as_ref() == Some(&bytes)
                && pending.hash == word(99)
                && pending.network == 3;
            ("none".to_owned(), exact)
        }
        Err(e) => {
            let mut name = format!("{e:?}");
            name[..1].make_ascii_lowercase();
            (format!("some .{name}"), calls.bytes.is_none())
        }
    };
    println!(
        "  ⟨{kind},{id},{},{status},[{}],{exact}⟩,",
        proof.0.len(),
        calls.trace.join(",")
    );
}

fn sample(kind: u8, id: u8) {
    let coin = kind == 0;
    let large = u64::MAX;
    let (height, tip_height) = match id {
        28 => (99, 100),
        29 => (0, 1),
        33 => (18, 100),
        34 => (large - 2, large),
        35 => (large - 1, large),
        36 => (0, 2),
        _ => (98, 100),
    };
    let tip = CheckedTip {
        network: 3,
        hash: word(if matches!(id, 7 | 19) { 8 } else { 9 }),
    };
    let now = ProvenChain {
        tail: Tail {
            network: 3,
            tip_hash: word(9),
            tip_height,
        },
        old: match id {
            30 | 32 => None,
            31 => Some(word(5)),
            _ => Some(word(11)),
        },
        quote: match id {
            13 => Err(FeeError::Amount),
            14 => Err(FeeError::Header),
            15 => Err(FeeError::Range),
            16 | 20 | 21 => Err(FeeError::Window),
            17 => Err(FeeError::Cover),
            24 if !coin => Ok(Amount(FEE + 1)),
            37 => Ok(Amount(FEE + 1)),
            _ => Ok(Amount(FEE)),
        },
    };
    let params = ChainParams {
        chain_id: CHAIN.to_be_bytes(),
        version: [0, if coin { 2 } else { 1 }],
        domain: word(123),
    };
    let network = if matches!(id, 6 | 18) { 4 } else { 3 };
    let chain_id = if id == 8 { CHAIN - 1 } else { CHAIN };
    let spent = matches!(id, 9 | 18 | 19);
    let marker = Field(word(if matches!(id, 10 | 20) { 4 } else { 10 }));
    let mut fee = Amount(FEE).to_bytes();
    if id == 11 {
        fee[0] = 1;
    }
    if id == 12 {
        fee[31] = 4;
    }
    let size = match id {
        1 => 0,
        2 => 1,
        3 => 1_638_399,
        4 => 1_638_400,
        5 | 20 | 21 => 1_638_401,
        _ => 43,
    };
    if coin {
        let record = RecoveredCoin {
            coin: FoundCoin {
                commitment: word(if id == 24 { 1 } else { 2 }),
                tree_index: 7,
                position: 31,
                marker,
            },
            tip,
            chain_id,
            status: match id {
                _ if spent => CoinStatus::Spent,
                22 => CoinStatus::Empty,
                23 => CoinStatus::Waiting,
                27..=31 | 33..=36 => CoinStatus::Settled(HeaderRoot { height, root: word(19) }),
                _ => CoinStatus::Settled(HeaderRoot { height, root: word(11) }),
            },
        };
        let reveal = CoinRevealV2 {
            root: word(11),
            marker: word(10),
            fee,
            remainder: word(12),
            recipient: pattern(13),
            out: word(14),
            remainder_note: pattern(15),
            remainder_tag: pattern(16),
        };
        let built = BuiltCoinReveal {
            params,
            network,
            commitment: word(2),
            tree: if id == 25 { 8 } else { 7 },
            position: if id == 26 { 32 } else { 31 },
            height,
            fee: Amount(FEE),
            built: BuiltReveal {
                reveal,
                proof: proof(size),
            },
        };
        report(kind, id, built.proof(), built.encode_tracked(&now, &record));
    } else {
        let record = FoundData {
            commit: DataCommit {
                marker,
                content_fingerprint: Field(word(if id == 22 { 3 } else { 18 })),
            },
            tip,
            chain_id,
            root: word(if id == 23 { 19 } else { 11 }),
            status: if spent {
                DataMarkerStatus::Spent { position: 1 }
            } else {
                DataMarkerStatus::Unspent {
                    witness: Box::new(AbsenceWitness),
                }
            },
        };
        let mut party = word(17);
        if id == 25 {
            party[..12].fill(0);
        }
        let statement = DataReveal {
            purpose: if kind == 1 {
                DataPurpose::Reveal
            } else {
                DataPurpose::Revoke
            },
            root: word(11),
            marker: word(10),
            party,
            fee,
            rule: word(42),
            cf: word(18),
        };
        let built = BuiltDataReveal {
            params,
            network,
            statement,
            proof: proof(size),
        };
        report(kind, id, &built.proof, built.encode_tracked(&now, &record));
    }
}

fn main() {
    println!("import EncodingFixtures\n\nnamespace Ghost.RevealEncoding.Fixture\n\ndef observations : List Row := [");
    for kind in 0..3 {
        for id in 0..if kind == 0 { 38 } else { 26 } {
            sample(kind, id);
        }
    }
    println!("]\n\nend Ghost.RevealEncoding.Fixture");
}
