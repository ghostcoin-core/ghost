// Only public native operands are exercised. A supplied opening and a
// response stand in for key-dependent operations and proof construction.
type LookupTag = [u8; LOOKUP_TAG_BYTES];

#[derive(Debug)]
pub enum CommitError {
    AmountTooLarge,
}
#[derive(Debug)]
pub enum ProofError {
    ConservationFails,
}
#[derive(Debug)]
pub enum RevealError {
    NumbersExhausted,
    WrongVersion,
    Proof(ProofError),
    Refused,
}
pub struct OwnedCoin {
    number: u64,
    amount: Amount,
}
struct Opening {
    commitment: Word,
    marker: Field,
}
struct Remainder {
    marker: Field,
}
struct Supply {
    id: u8,
    marker: Word,
    note: [u8; NOTE_BYTES],
    tag: LookupTag,
}

include!("payment.rs");

thread_local! {
    static INPUT: RefCell<Option<String>> = const {RefCell::new(None)};
}
fn event(name: &str) {
    CALLS.with_borrow_mut(|log| log.trace.push(name.to_owned()));
}
fn number<const N: usize>(n: u128) -> [u8; N] {
    let mut b = [0; N];
    b[N - 16..].copy_from_slice(&n.to_be_bytes());
    b
}
fn wei(bytes: &Word) -> u128 {
    assert_eq!(bytes[..16], [0; 16]);
    u128::from_be_bytes(bytes[16..].try_into().unwrap())
}
impl FoundCoin {
    fn owned(&self, _path: u8) -> OwnedCoin {
        OwnedCoin {
            number: self.number,
            amount: self.amount,
        }
    }
}
impl ProvenChain {
    fn expected_genesis_hash(&self) -> Word {
        event(".domain");
        number(123)
    }
}
impl Supply {
    fn open(&self) -> Result<Opening, ()> {
        event(".opening");
        if matches!(self.id, 18 | 34 | 35) {
            return Err(());
        }
        Ok(Opening {
            commitment: number(if self.id == 19 { 12 } else { 11 }),
            marker: Field(if matches!(self.id, 20 | 36) {
                number(16)
            } else {
                self.marker
            }),
        })
    }

    fn respond(
        &self,
        params: &ChainParams,
        req: CoinRevealV2Request,
        left: Amount,
        next: u64,
    ) -> Result<BuiltReveal, RevealError> {
        let row = format!(
            "some ⟨{:?},{:?},{:?},98,{:?},{:?},{},{},{},{}⟩",
            params.version,
            params.chain_id,
            params.domain,
            req.root,
            req.recipient,
            wei(&req.fee),
            wei(&req.out),
            left.wei(),
            next
        );
        assert!(INPUT.replace(Some(row)).is_none());
        if self.id == 42 {
            return Err(RevealError::Refused);
        }
        let reveal = CoinRevealV2 {
            root: req.root,
            marker: self.marker,
            remainder: number(33),
            remainder_note: req.remainder_note,
            recipient: req.recipient,
            out: req.out,
            fee: req.fee,
            remainder_tag: req.remainder_tag,
        };
        Ok(BuiltReveal {
            reveal,
            remainder: Remainder {
                marker: Field(number(if self.id == 44 { 0 } else { 81 })),
            },
            proof: proof(if self.id == 60 { 1_638_401 } else { 3 }),
        })
    }
}

fn reason(e: CoinSpendError) -> &'static str {
    match e {
        CoinSpendError::WrongContext => ".wrongContext",
        CoinSpendError::Spent => ".spent",
        CoinSpendError::Empty => ".empty",
        CoinSpendError::Waiting => ".waiting",
        CoinSpendError::FeeRange => ".feeRange",
        CoinSpendError::FeeHeader => ".feeHeader",
        CoinSpendError::FeeWindow => ".feeWindow",
        CoinSpendError::FeeCover => ".feeCover",
        CoinSpendError::RecordMismatch => ".recordMismatch",
        CoinSpendError::ProofSize => ".proofSize",
        CoinSpendError::WrongKey => ".wrongKey",
        CoinSpendError::Rule => ".rule",
        CoinSpendError::Recipient => ".recipient",
        CoinSpendError::Amount => ".amount",
        CoinSpendError::FeeLimit => ".feeLimit",
        CoinSpendError::ReservedField => ".reserved",
        CoinSpendError::Reveal(RevealError::NumbersExhausted) => ".numbers",
        CoinSpendError::Reveal(RevealError::Refused) => ".proof",
        CoinSpendError::Reveal(other) => panic!("unexpected arithmetic result {other:?}"),
    }
}
fn local_error(e: CoinSpendError) -> String {
    let name = reason(e);
    if matches!(
        name,
        ".wrongContext"
            | ".spent"
            | ".empty"
            | ".waiting"
            | ".feeRange"
            | ".feeHeader"
            | ".feeWindow"
            | ".feeCover"
    ) {
        format!("some (.chain {name})")
    } else {
        format!("some {name}")
    }
}

// Compare the complete packet against fixed absolute offsets. Check
// the actual tracking argument, tag, proof padding and receipt network.
fn retry(built: &BuiltCoinReveal, chain: &ProvenChain, record: &RecoveredCoin) -> String {
    CALLS.set(Calls::default());
    let answer = match built.encode_tracked(chain, record) {
        Err(e) => format!("some {}", reason(e)),
        Ok((bytes, pending)) => {
            let mut expected = vec![0; 1_638_987];
            let tx = built.statement();
            expected[0] = 80;
            expected[1..3].copy_from_slice(&built.params.version);
            expected[3..11].copy_from_slice(&built.params.chain_id);
            expected[11..43].copy_from_slice(&tx.marker);
            expected[43..75].copy_from_slice(&tx.root);
            expected[75..107].copy_from_slice(&tx.remainder);
            expected[107..127].copy_from_slice(&tx.recipient);
            expected[127..159].copy_from_slice(&tx.out);
            expected[159..191].copy_from_slice(&tx.fee);
            expected[191..194].copy_from_slice(&[17, 37, 89]);
            expected[1_638_591..1_638_971].copy_from_slice(&tx.remainder_note);
            expected[1_638_971..].copy_from_slice(&tx.remainder_tag);
            assert!(bytes == expected);
            assert_eq!(pending.hash, word(99));
            assert_eq!(pending.network, chain.network());
            CALLS.with_borrow(|log| assert_eq!(log.bytes.as_deref(), Some(bytes.as_slice())));
            "none".to_owned()
        }
    };
    let trace = CALLS.with_borrow(|log| log.trace.join(","));
    format!("some ⟨{answer},[{trace}]⟩")
}

fn sample(id: u8) {
    CALLS.set(Calls::default());
    let maximum = (1u128 << 96) - 1;
    let value = match id {
        2 => 12,
        3 | 4 => 11,
        9 | 37 | 38 => 10,
        10 => 9,
        12 => 0,
        31..=33 => maximum,
        62 => FEE + 313,
        _ => 1000,
    };
    let fee = match id {
        31 => 1,
        32 | 63 => 0,
        33 => maximum,
        62 => FEE,
        _ => 10,
    };
    let cap = if matches!(id, 11 | 37) {
        fee - 1
    } else if id == 1 {
        maximum
    } else {
        fee
    };
    let partial = match id {
        1 | 3 | 9 | 32 | 33 | 61 | 62 => None,
        2 | 4 => Some(1),
        5 | 39 | 40 => Some(0),
        6 => Some(990),
        7 => Some(989),
        8 => Some(991),
        31 => Some(maximum - 2),
        _ => Some(40),
    };
    let price = match id {
        26 => Err(FeeError::Amount),
        27 => Err(FeeError::Header),
        28 => Err(FeeError::Range),
        29 => Err(FeeError::Window),
        30 | 35 | 36 => Err(FeeError::Cover),
        _ => Ok(Amount(fee)),
    };
    let chain = ProvenChain {
        tail: Tail {
            network: 3,
            tip_hash: number(9),
            tip_height: 100,
        },
        quote: price,
        old: None,
    };
    let marker = number(if id == 21 { 0 } else { 15 });
    let amount = Amount(value);
    let coin = FoundCoin {
        number: match id {
            23 | 39 | 40 | 41 => u64::MAX,
            24 => u64::MAX - 1,
            _ => 2,
        },
        amount,
        commitment: number(11),
        tree_index: 1,
        position: 2,
        marker: Field(marker),
    };
    let chain_id = match id {
        64 => 0,
        65 => u64::MAX,
        _ => CHAIN,
    };
    let record = RecoveredCoin {
        coin,
        chain_id,
        path: if matches!(id, 25 | 41) {
            None
        } else {
            Some(Box::new(0))
        },
        tip: CheckedTip {
            network: if id == 15 { 4 } else { 3 },
            hash: number(if matches!(id, 16 | 34) { 7 } else { 9 }),
        },
        status: match id {
            12 => CoinStatus::Empty,
            13 | 34 | 35 => CoinStatus::Spent,
            14 => CoinStatus::Waiting,
            _ => CoinStatus::Settled(HeaderRoot {
                height: 98,
                root: number(21),
            }),
        },
    };
    let recipient = match id {
        22 | 37 | 38 | 39 => [0; 20],
        65 => [255; 20],
        _ => number(77),
    };
    let action = match partial {
        Some(n) => CoinSpend::Partial {
            recipient,
            amount: Amount(n),
        },
        None => CoinSpend::Full { recipient },
    };
    let terms = CoinSpendTerms {
        chain_id: if id == 17 { CHAIN + 1 } else { chain_id },
        max_fee: Amount(cap),
        action,
    };
    let supplied = Supply {
        id,
        marker,
        note: [77; 380],
        tag: if id == 43 { [0; 16] } else { [79; 16] },
    };
    let result = record.public_payment(&chain, terms, &supplied);
    let input = INPUT.take();
    let trace = CALLS.with_borrow(|log| log.trace.join(","));
    let mut before = String::from("none");
    let mut after = String::from("none");
    let mut submitted = String::from("none");
    match result {
        Err(e) if input.is_none() => before = local_error(e),
        Err(e) => after = local_error(e),
        Ok(built) => {
            assert_eq!(built.height, 98);
            let changed = matches!(id, 46..=49 | 61);
            let current = ProvenChain {
                tail: Tail {
                    network: if id == 51 { 4 } else { 3 },
                    tip_hash: number(16),
                    tip_height: if id == 49 { 99 } else { 101 },
                },
                old: match id {
                    46 | 49 | 61 => Some(number(21)),
                    48 => Some(number(5)),
                    _ => None,
                },
                quote: match id {
                    58 => Err(FeeError::Window),
                    59 => Ok(Amount(fee + 1)),
                    _ => Ok(Amount(fee)),
                },
            };
            let mut fresh = record;
            fresh.tip = CheckedTip {
                network: current.network(),
                hash: number(if id == 52 { 17 } else { 16 }),
            };
            fresh.status = if id == 50 {
                CoinStatus::Spent
            } else {
                CoinStatus::Settled(HeaderRoot {
                    height: if id == 49 { 97 } else { 99 },
                    root: number(if changed { 20 } else { 21 }),
                })
            };
            match id {
                53 => fresh.chain_id += 1,
                54 => fresh.coin.marker = Field(number(16)),
                55 => fresh.coin.commitment = number(12),
                56 => fresh.coin.position += 1,
                57 => fresh.coin.tree_index += 1,
                _ => (),
            }
            submitted = retry(&built, &current, &fresh);
        }
    }
    let frame = input.unwrap_or_else(|| "none".into());
    println!("def row{id} : Row := ⟨{id},⟨{before},[{trace}]⟩,{frame},{after},{submitted}⟩");
    println!("theorem check{id} : row{id} = Fixture.expect {id} := by decide");
    println!("#print axioms check{id}");
}

fn main() {
    // Check each concrete row separately so the Lean kernel can reclaim
    // temporary memory before the next normal form is evaluated.
    println!("import PayCases\nnamespace Ghost.CoinAdmission\n");
    for id in 0..66 {
        sample(id);
    }
    let names = |prefix: &str| {
        (0..66)
            .map(|id| format!("{prefix}{id}"))
            .collect::<Vec<_>>()
            .join(",")
    };
    println!("def observations := [{}]", names("row"));
    println!("theorem observedEach : observations = (List.range 66).map Fixture.expect := by");
    println!("  rw [show List.range 66 = [{}] by decide]", names(""));
    println!(
        "  simp only [observations,List.map_cons,List.map_nil,{}]",
        names("check")
    );
    println!(
        "#print axioms observedEach\n\ndef constructed : List (Nat × Option (List UInt8)) := ["
    );
    let high = 1u128 << 96;
    for n in [0, 1, high - 2, high - 1, high, high + 1, u128::MAX] {
        let output = Amount::new(n)
            .map(|v| format!("some {:?}", v.to_bytes()))
            .unwrap_or_else(|_| "none".to_owned());
        println!("  ({n},{output}),");
    }
    println!("]\n\nend Ghost.CoinAdmission");
}
