//! Deterministic functional observations. No key generation or signing.
//! The account RLP encoder, decoder and payment methods are production code.
//! The external cryptographic calls below return fixed fixture observations.
use std::cell::{Cell, RefCell};

mod slh_dsa {
    include!("sizes.rs");
}
mod hash {
    pub fn keccak256(_: &[u8]) -> [u8; 32] {
        [42; 32]
    }
}
mod decoded {
    use super::{Cell, slh_dsa};
    use core::fmt;
    include!("account.rs");
    thread_local! {
        pub static CALLER: Cell<u8> = const {Cell::new(2)};
        pub static VALID: Cell<bool> = const {Cell::new(true)};
    }
    fn account_address(_: u16, _: &[u8]) -> [u8; 20] {
        [CALLER.get(); 20]
    }
    fn signature_hash(genesis: &[u8; 32], _: &[u8; 32]) -> [u8; 32] {
        assert_eq!(*genesis, [1; 32]);
        [0; 32]
    }
    fn rescue_signature_verifies(_: &[u8], _: &[u8; 32], _: &[u8]) -> bool {
        VALID.get()
    }
    fn ml_dsa_signature_verifies(_: &[u8], _: &[u8; 32], _: &[u8]) -> bool {
        VALID.get()
    }
}

mod account {
    pub use super::decoded::{
        ACCOUNT_EXTRA_GAS, AccountTx, AccountTxError, RESCUE_PUBLIC_KEY_BYTES, SCHEME_ML_DSA_44, SCHEME_RESCUE,
        SCHEME_RESCUE_KEY, SIG_BYTE_GAS, SIGNATURE_BYTES, SLH_DSA_SIGNATURE_BYTES, VERIFY_GAS_ML_DSA_44,
        VerifiedAccountTx,
    };
    type Answer = Result<VerifiedAccountTx, AccountTxError>;
    type Call = (Vec<u8>, u64, [u8; 32], Answer);
    thread_local! {pub static TRACE: super::RefCell<Option<Call>> = const {super::RefCell::new(None)};}
    pub fn verify_envelope(bytes: &[u8], chain: u64, genesis: &[u8; 32]) -> Answer {
        let result = super::decoded::verify_envelope(bytes, chain, genesis);
        assert!(
            TRACE
                .replace(Some((bytes.to_vec(), chain, *genesis, result.clone())))
                .is_none()
        );
        result
    }
}

mod funding;
use account::{AccountTx, AccountTxError};
use funding::{CommitFunding, CommitFundingError, CommitFundingTerms};
type Commitment = [u8; 32];
include!("amount.rs");
include!("coin.rs");
include!("data.rs");
mod data_funding;
pub use data_funding::{DataFunding, DataFundingError, DataFundingTerms};

fn account_error(err: AccountTxError) -> String {
    use AccountTxError::*;
    match err {
        Type => ".kind".into(),
        Encoding(s) => format!("(.encoding {s:?})"),
        Scheme(s) => format!("(.scheme {s})"),
        Length => ".length".into(),
        ChainId => ".chain".into(),
        Signature => ".signature".into(),
    }
}
fn fault(err: CommitFundingError) -> String {
    use CommitFundingError::*;
    match err {
        Network => ".network".into(),
        Nonce => ".nonce".into(),
        Fee => ".fee".into(),
        Scheme => ".scheme".into(),
        DebitLimit => ".debit".into(),
        Envelope(e) => format!("(.envelope {})", account_error(e)),
        Mismatch => ".mismatch".into(),
    }
}

fn terms(scheme: u16) -> CommitFundingTerms {
    CommitFundingTerms {
        chain_id: 7,
        genesis_hash: [1; 32],
        sender: [2; 20],
        scheme,
        nonce: 23,
        max_priority_fee_per_gas: 3,
        max_fee_per_gas: 7,
        debit_limit: u128::MAX,
    }
}
fn frame(tx: &AccountTx, scheme: u16) -> Vec<u8> {
    let (k, s) = match scheme {
        1 => (1312, 2420),
        3 => (1344, 2420),
        4 => (1344, 7856),
        _ => (1, 1),
    };
    tx.envelope(scheme, &vec![11; k], &vec![12; s])
}

fn requests() {
    println!("def offers : List Offer := [");
    let offer = |data: bool, chain: u64, amount: u128, n: usize, t: CommitFundingTerms| {
        let mut payload = [0u8; SALTED_COMMIT_DATA_BYTES];
        payload[..n].fill(1);
        let result = if data {
            PreparedDataCommit {
                chain_id: chain,
                payload,
                leaf: [0; 32],
            }
            .funding(t)
        } else {
            PreparedCoinCommit {
                chain_id: chain,
                amount: Amount::new(amount).unwrap(),
                payload,
                leaf: [0; 32],
            }
            .funding(t)
        };
        let observed = match result {
            Err(e) => format!(".error {}", fault(e)),
            Ok(r) => {
                let tx = r.transaction();
                let mut to = [0; 20];
                to[..5].copy_from_slice(b"ghost");
                to[19] = if data { 7 } else { 5 };
                assert_eq!(r.genesis_hash(), &t.genesis_hash);
                assert_eq!(
                    tx,
                    &AccountTx {
                        chain_id: chain,
                        nonce: t.nonce,
                        max_priority_fee_per_gas: t.max_priority_fee_per_gas,
                        max_fee_per_gas: t.max_fee_per_gas,
                        gas_limit: tx.gas_limit,
                        to: Some(to),
                        value: if data { 250_000_000_000_000_000 } else { amount },
                        data: payload.to_vec(),
                        access_list: vec![]
                    }
                );
                let encoded = frame(tx, t.scheme);
                let signed = decoded::verify_envelope(&encoded, chain, &t.genesis_hash).unwrap();
                assert_eq!(signed.tx, *tx);
                assert_eq!(signed.scheme, t.scheme);
                assert_eq!(signed.sender, t.sender);
                format!(".ok ({},{},{})", tx.gas_limit, r.max_debit(), encoded.len())
            }
        };
        println!(
            "  ⟨{data},{chain},{amount},{n},⟨{},genesis {},payer,{},{},{},{},{}⟩,{observed}⟩,",
            t.chain_id,
            t.genesis_hash[0],
            t.scheme,
            t.nonce,
            t.max_priority_fee_per_gas,
            t.max_fee_per_gas,
            t.debit_limit
        );
    };
    for s in [1, 3, 4] {
        for n in [0, 1, 223, 445, 446] {
            offer(false, 7, V_MAX, n, terms(s));
            offer(true, 7, 0, n, terms(s));
        }
    }
    let t = terms(1);
    let high = CommitFundingTerms {
        chain_id: u64::MAX,
        nonce: u64::MAX - 1,
        ..t
    };
    offer(false, u64::MAX, V_MAX, 0, high);
    offer(
        false,
        0,
        1,
        0,
        CommitFundingTerms {
            chain_id: 0,
            nonce: 0,
            max_priority_fee_per_gas: 0,
            max_fee_per_gas: 0,
            debit_limit: 1,
            ..t
        },
    );
    for s in [0, 2, 5, u16::MAX] {
        offer(false, 7, 17, 5, terms(s));
    }
    let wrong = CommitFundingTerms {
        nonce: u64::MAX,
        max_priority_fee_per_gas: 8,
        debit_limit: 0,
        ..terms(2)
    };
    offer(true, 8, 0, 7, wrong);
    offer(
        true,
        7,
        0,
        7,
        CommitFundingTerms {
            genesis_hash: [0; 32],
            ..wrong
        },
    );
    offer(true, 7, 0, 7, wrong);
    offer(true, 7, 0, 7, CommitFundingTerms { nonce: 0, ..wrong });
    offer(
        true,
        7,
        0,
        7,
        CommitFundingTerms {
            nonce: 0,
            scheme: 4,
            ..wrong
        },
    );
    let gas = 285_528;
    let edge = 17 + gas * 7;
    for limit in [edge - 1, edge, edge + 1] {
        offer(
            false,
            7,
            17,
            0,
            CommitFundingTerms {
                debit_limit: limit,
                max_priority_fee_per_gas: 7,
                ..t
            },
        );
    }
    let cap = u128::MAX / gas;
    let room = u128::MAX % gas;
    assert!(room > 0);
    for (fee, value) in [(cap, room), (cap, room + 1), (cap + 1, 1), (u128::MAX, 1)] {
        offer(
            false,
            7,
            value,
            0,
            CommitFundingTerms {
                max_fee_per_gas: fee,
                ..t
            },
        );
    }
    println!("]\n");
}

fn main() {
    println!("import FundingReplay\n\nnamespace Ghost.Funding\n");
    println!("def amountCases : List (Nat × Option Nat) := [");
    for n in [0, 1, DATA_RESERVE_WEI, V_MAX - 1, V_MAX, V_MAX + 1, u128::MAX] {
        let answer = match Amount::new(n) {
            Ok(a) => format!("some {}", a.wei()),
            Err(CommitError::AmountTooLarge) => "none".into(),
            Err(_) => panic!("unexpected amount error"),
        };
        println!("  ({n},{answer}),");
    }
    println!("]\n");
    requests();
    responses();
    checked::backups();
    println!("end Ghost.Funding");
}

fn tx_text(tx: &AccountTx) -> String {
    let dest = tx.to.map_or("none".into(), |a| format!("some {a:?}"));
    let access = match tx.access_list.as_slice() {
        [] => "[]",
        [entry] if entry.address == [9; 20] && entry.storage_keys.is_empty() => "[(List.replicate 20 9,[])]",
        _ => panic!("unexpected fixture access list"),
    };
    assert_eq!(tx.data.len(), 446);
    let n = tx.data.iter().take_while(|&&x| x == 1).count();
    assert!(tx.data[n..].iter().all(|&x| x == 0));
    format!(
        "⟨{},{},{},{},{},{dest},{},offerPayload {n},{access}⟩",
        tx.chain_id, tx.nonce, tx.max_priority_fee_per_gas, tx.max_fee_per_gas, tx.gas_limit, tx.value
    )
}

fn responses() {
    use decoded::{CALLER, VALID};
    println!("def responses : List Response := [");
    for s in [1, 3, 4] {
        let t = terms(s);
        let payment = PreparedCoinCommit {
            chain_id: 7,
            amount: Amount::new(17).unwrap(),
            payload: [0; 446],
            leaf: [0; 32],
        }
        .funding(t)
        .unwrap();
        let base = payment.transaction();
        let check = |bytes: Vec<u8>| {
            let observed = match payment.verify(&bytes) {
                Ok(hash) => format!(".ok {hash:?}"),
                Err(e) => format!(".error {}", fault(e)),
            };
            let trace = match account::TRACE.take() {
                None => "none".into(),
                Some((arg, chain, genesis, answer)) => {
                    assert_eq!(arg, bytes);
                    let decoded = match answer {
                        Err(err) => format!(".error {}", account_error(err)),
                        Ok(a) => format!(".ok ⟨{},{},{:?},{:?}⟩", tx_text(&a.tx), a.scheme, a.sender, a.hash),
                    };
                    format!("some (⟨{chain},{genesis:?}⟩,{decoded})")
                }
            };
            println!("  ⟨{s},{},{trace},{observed}⟩,", bytes.len());
        };
        check(frame(base, s));
        VALID.set(false);
        check(frame(base, s));
        VALID.set(true);
        CALLER.set(3);
        check(frame(base, s));
        CALLER.set(2);
        check(frame(base, if s == 3 { 4 } else { 3 }));
        if s != 1 {
            continue;
        }
        for change in 0..10 {
            let mut tx = base.clone();
            match change {
                0 => tx.chain_id += 1,
                1 => tx.nonce += 1,
                2 => tx.max_priority_fee_per_gas += 1,
                3 => tx.max_fee_per_gas += 1,
                4 => tx.gas_limit += 1,
                5 => tx.to = None,
                6 => tx.to = Some([4; 20]),
                7 => tx.value += 1,
                8 => tx.data[0] = 1,
                _ => tx.access_list.push(decoded::AccessListEntry {
                    address: [9; 20],
                    storage_keys: vec![],
                }),
            }
            check(frame(&tx, s));
        }
        check(frame(base, 2));
        check(base.envelope(1, &[1; 3], &[2; 3]));
        check(vec![]);
        check(vec![0x52, 0xc0]);
        check(vec![0; 9902]);
        check(vec![0; 9903]);
    }
    println!("]\n");
}

mod reader {
    pub fn fingerprint(len: u64, mut reader: impl std::io::Read) -> Result<Option<u8>, ()> {
        assert_eq!(len, 3);
        let mut outcome = [0];
        reader.read_exact(&mut outcome).unwrap();
        match outcome[0] {
            0 => Err(()),
            1 => Ok(None),
            x => Ok(Some(x)),
        }
    }
}

mod checked {
    use super::*;
    type DataCopyError = u8;
    include!("data_error.rs");
    pub struct Content(pub Vec<u8>);
    impl Content {
        fn len(&self) -> usize {
            self.0.len()
        }
        fn fingerprint(&self) -> u8 {
            self.0[0]
        }
        fn as_bytes(&self) -> &[u8] {
            &self.0
        }
    }
    struct Note {
        content_length: u64,
        content_fingerprint: u8,
    }
    impl PreparedDataCommit {
        fn open_backup(&self, reentered: &str) -> Result<((), Note), DataBackupError> {
            if reentered == "ok" {
                Ok((
                    (),
                    Note {
                        content_length: 3,
                        content_fingerprint: 7,
                    },
                ))
            } else {
                Err(DataBackupError::Backup)
            }
        }
    }
    struct SavedCopy(u8);
    impl SavedCopy {
        fn read(bytes: &[u8], len: u64) -> Result<Self, DataCopyError> {
            assert_eq!(len, 3);
            if bytes[0] == 1 { Err(1) } else { Ok(Self(bytes[0])) }
        }
        fn open(&self, _: &(), chain: u64, same: impl FnOnce(&Content) -> bool) -> Result<(), DataCopyError> {
            assert_eq!(chain, 7);
            let file = Content(vec![7, 7, if self.0 == 2 { 8 } else { 7 }]);
            if same(&file) { Ok(()) } else { Err(2) }
        }
    }
    include!("data_backup.rs");

    fn outcome(result: Result<DataFunding, DataBackupError>, reference: &DataFunding) -> String {
        use DataBackupError::*;
        match result {
            Ok(p) => {
                assert_eq!(p.transaction(), reference.transaction());
                assert_eq!(p.max_debit(), reference.max_debit());
                assert_eq!(p.genesis_hash(), reference.genesis_hash());
                ".ok ()".into()
            }
            Err(e) => format!(
                ".error {}",
                match e {
                    Funding(e) => format!("(.funding {})", fault(e)),
                    Backup => ".backup".into(),
                    Content => ".content".into(),
                    Read => ".read".into(),
                    Copy(n) => format!("(.copy {n})"),
                }
            ),
        }
    }

    pub fn backups() {
        let data = PreparedDataCommit {
            chain_id: 7,
            payload: [0; 446],
            leaf: [0; 32],
        };
        let reference = data.funding(terms(3)).unwrap();
        let settings = [(false, false), (true, false), (true, true)];
        let options = |valid, open| (if valid { terms(3) } else { terms(2) }, if open { "ok" } else { "" });
        println!("def fileCases : List CheckedFile := [");
        for (valid, open) in settings {
            let (t, obs) = options(valid, open);
            for (len, digest, copy) in [
                (2, 8, 1),
                (3, 8, 1),
                (3, 8, 2),
                (3, 7, 1),
                (3, 7, 2),
                (3, 7, 3),
                (3, 7, 0),
            ] {
                let saved = [copy];
                let content = Content(vec![digest; len]);
                let result = data.checked_funding(obs, &content, (copy != 0).then_some(&saved), t);
                let copy = match copy {
                    0 => "none",
                    1 => "some ⟨some 1,none⟩",
                    2 => "some ⟨none,some 2⟩",
                    _ => "some ⟨none,none⟩",
                };
                println!(
                    "  ⟨{valid},{open},⟨{len},[{digest}]⟩,{copy},{}⟩,",
                    outcome(result, &reference)
                );
            }
        }
        println!("]\n\ndef readerCases : List CheckedReader := [");
        for (valid, open) in settings {
            let (t, obs) = options(valid, open);
            for code in [0, 1, 7, 8] {
                let result = data.checked_funding_from_reader(obs, &[code][..], t);
                let read = match code {
                    0 => ".error ()".into(),
                    1 => ".ok none".into(),
                    n => format!(".ok (some [{n}])"),
                };
                println!("  ⟨{valid},{open},{read},{}⟩,", outcome(result, &reference));
            }
        }
        println!("]\n");
    }
}
