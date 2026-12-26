// The surrounding public types, encoder and trace come from the
// revealencoding fixture. Each external decision is provided explicitly.
include!("admission.rs");

pub struct Ownership(bool);
thread_local! {
    static ROOT: std::cell::Cell<Option<Word>> = const {std::cell::Cell::new(None)};
    static VALID: std::cell::Cell<bool> = const {std::cell::Cell::new(false)};
}

fn call(name: &str) {
    CALLS.with_borrow_mut(|log| log.trace.push(format!(".{name}")));
}
impl FoundData {
    fn matches_key(&self, verdict: &Ownership) -> bool {
        call("owner");
        verdict.0
    }
}
impl AbsenceWitness {
    fn root(&self) -> Option<Word> {
        call("witness");
        ROOT.get()
    }
}
impl HoldContext {
    fn check(&self) -> Result<(), ()> {
        call("context");
        VALID.get().then_some(()).ok_or(())
    }
}
impl ProvenChain {
    fn expected_genesis_hash(&self) -> Word {
        call("domain");
        word(123)
    }
}

fn reason(e: DataError) -> &'static str {
    match e {
        DataError::WrongTip => ".wrongTip",
        DataError::Spent => ".spent",
        DataError::WrongKey => ".wrongKey",
        DataError::Fee => ".fee",
        DataError::FeeHeader => ".feeHeader",
        DataError::FeeRange => ".feeRange",
        DataError::FeeWindow => ".feeWindow",
        DataError::FeeCover => ".feeCover",
        DataError::RecordMismatch => ".recordMismatch",
        DataError::Proof(()) => ".invalidContext",
        DataError::ProofSize => panic!("unexpected size in fixture"),
    }
}

// The returned proof statement is a supplied observation echoing the
// requested public fields. Check the actual packet by independent offsets.
fn dispatch(
    current: &ProvenChain,
    record: &FoundData,
    params: ChainParams,
    req: DataRevealRequest,
) -> &'static str {
    let statement = DataReveal {
        purpose: req.purpose,
        root: req.root,
        party: req.party,
        fee: req.fee,
        rule: req.rule,
        marker: *record.commit().marker.as_bytes(),
        cf: *record.commit().content_fingerprint.as_bytes(),
    };
    let built = BuiltDataReveal {
        params,
        statement,
        network: current.network(),
        proof: proof(3),
    };
    match built.encode_tracked(current, record) {
        Ok((bytes, pending)) => {
            let mut expected = vec![0; 1_638_747];
            expected[0] = 81;
            expected[1..3].copy_from_slice(&built.params.version);
            expected[3..11].copy_from_slice(&built.params.chain_id);
            expected[11..43].copy_from_slice(&word(10));
            expected[43..75].copy_from_slice(&req.root);
            expected[106] = match req.purpose {
                DataPurpose::Reveal => 1,
                DataPurpose::Revoke => 2,
            };
            expected[107..127].copy_from_slice(&req.party[12..]);
            expected[159..191].copy_from_slice(&req.fee);
            expected[191..194].copy_from_slice(&[17, 37, 89]);
            expected[1_638_591..1_638_623].copy_from_slice(&word(18));
            assert!(bytes == expected);
            assert_eq!(pending.network, current.network());
            assert_eq!(pending.hash, word(99));
            CALLS.with_borrow(|log| assert_eq!(log.bytes.as_deref(), Some(bytes.as_slice())));
            "none"
        }
        // The changed-byte-order control also reaches RecordMismatch.
        Err(DataError::Fee) => "(some .fee)",
        Err(DataError::RecordMismatch) => "(some .recordMismatch)",
        Err(other) => panic!("unexpected dispatch error {other:?}"),
    }
}

fn sample(kind: u8, id: u8) {
    CALLS.set(Calls::default());
    let holding = kind == 3;
    let amount = match id {
        1 => 1,
        2 => 250_000_000_000_000_000,
        3 | 10 | 11 | 18 => 0,
        4 => 250_000_000_000_000_001,
        5 => u128::MAX,
        _ => FEE,
    };
    let price = match id {
        13 => Err(FeeError::Amount),
        14 => Err(FeeError::Header),
        15 => Err(FeeError::Range),
        16 => Err(FeeError::Window),
        12 | 17 => Err(FeeError::Cover),
        24 => Ok(Amount(FEE + 1)),
        _ => Ok(Amount(amount)),
    };
    let current = ProvenChain {
        tail: Tail {
            network: 3,
            tip_hash: word(9),
            tip_height: 100,
        },
        old: None,
        quote: price,
    };
    let wrong_network = if holding { id == 10 } else { id == 8 };
    let stale = if holding {
        matches!(id, 11 | 13)
    } else {
        matches!(id, 7 | 10 | 23)
    };
    let spent = if holding {
        matches!(id, 12 | 13 | 14)
    } else {
        matches!(id, 9 | 10 | 11)
    };
    let owner = Ownership(if holding {
        !matches!(id, 9 | 14 | 17 | 19)
    } else {
        !matches!(id, 6 | 10 | 12 | 18 | 23)
    });
    let record = FoundData {
        commit: DataCommit {
            marker: Field(word(10)),
            content_fingerprint: Field(word(18)),
        },
        tip: CheckedTip {
            network: if wrong_network { 4 } else { 3 },
            hash: word(if stale { 8 } else { 9 }),
        },
        chain_id: match id {
            21 => 0,
            22 => u64::MAX,
            _ => CHAIN,
        },
        root: word(11),
        status: if spent {
            DataMarkerStatus::Spent { position: 1 }
        } else {
            DataMarkerStatus::Unspent {
                witness: Box::new(AbsenceWitness),
            }
        },
    };
    let mut request = "none".to_owned();
    let mut submitted = "none".to_owned();
    let mut pair = None;
    let result = if holding {
        VALID.set(!matches!(id, 1 | 13 | 15));
        ROOT.set(if matches!(id, 7 | 16 | 17) {
            None
        } else {
            Some(word(if id == 8 { 90 } else { 12 }))
        });
        let params = ChainParams {
            version: [0, if matches!(id, 3 | 16) { 2 } else { 1 }],
            chain_id: if id == 2 {
                (CHAIN - 1).to_be_bytes()
            } else {
                CHAIN.to_be_bytes()
            },
            domain: word(if id == 4 { 124 } else { 123 }),
        };
        let context = HoldContext {
            type_tag: [2, 2],
            root: word(if matches!(id, 5 | 15 | 18) { 8 } else { 11 }),
            marker_set_root: word(12),
            verifier: word(30),
            challenge: word(31),
            cf: word(if matches!(id, 6 | 18 | 19) { 9 } else { 18 }),
        };
        record.public_hold(&current, &owner, &params, &context)
    } else {
        let terms = DataRevealTerms {
            purpose: if kind == 1 {
                DataPurpose::Reveal
            } else {
                DataPurpose::Revoke
            },
            party: match id {
                19 => [0; 20],
                20 => [255; 20],
                _ => pattern(29),
            },
            fee: Amount(amount),
        };
        record
            .public_release(&current, &owner, terms)
            .map(|(params, r)| {
                let purpose = match r.purpose {
                    DataPurpose::Reveal => ".reveal",
                    DataPurpose::Revoke => ".revoke",
                };
                request = format!(
                    "some (⟨{:?},{:?},{:?}⟩,⟨{purpose},{:?},{:?},{:?},{:?}⟩)",
                    params.chain_id, params.version, params.domain, r.root, r.party, r.fee, r.rule
                );
                pair = Some((params, r));
            })
    };
    let error = result
        .err()
        .map_or("none".to_owned(), |e| format!("some {}", reason(e)));
    let calls = CALLS.with_borrow(|log| log.trace.join(",").replace(".price .data ", ".price "));
    if let Some((params, r)) = pair {
        submitted = format!("some {}", dispatch(&current, &record, params, r));
    }
    println!("  ⟨{kind},{id},⟨{error},[{calls}]⟩,{request},{submitted}⟩,");
}

fn main() {
    println!(
        "import AdmissionCases\nnamespace Ghost.DataAdmission\n\ndef observations : List Row := ["
    );
    for kind in 1..=3 {
        for id in 0..if kind == 3 { 20 } else { 25 } {
            sample(kind, id);
        }
    }
    println!("]\n\nend Ghost.DataAdmission");
}
