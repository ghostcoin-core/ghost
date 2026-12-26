//! Public receipt fixtures. The root function records the exact ordered
//! input and supplies a label. Topic observations match fixtures.go.
use std::{cell::Cell, fmt::Write, fs};

macro_rules! field {
    ($name:ident, $size:expr) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct $name([u8; $size]);
        impl $name {
            pub fn from_bytes(b: [u8; $size]) -> Self {
                Self(b)
            }
        }
    };
}

field!(Salt, 16);
field!(Commitment, 32);
field!(Marker, 32);
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HeaderError;

include!("native.rs");

fn k(tag: &str, inputs: &[&[u8]]) -> [u8; 32] {
    assert!(inputs.is_empty());
    [match tag {
        "ghost/commit-receipt/v1" => 11,
        "ghost/reveal-receipt/v1" => 12,
        "ghost/policy-reveal-receipt/v1" => 13,
        _ => panic!("unexpected tag"),
    }; 32]
}

struct Once<'a> {
    raw: &'a [u8],
    accessed: Cell<bool>,
}

impl AsRef<[u8]> for Once<'_> {
    fn as_ref(&self) -> &[u8] {
        assert!(!self.accessed.replace(true), "second adapter read");
        self.raw
    }
}

thread_local! {
    static WANTED: std::cell::RefCell<Vec<Vec<u8>>> = const { std::cell::RefCell::new(Vec::new()) };
    static ROOTS: Cell<usize> = const { Cell::new(0) };
}

fn receipts_root<R: AsRef<[u8]>>(held: &[R]) -> [u8; 32] {
    ROOTS.set(ROOTS.get() + 1);
    WANTED.with_borrow(|expected| {
        assert_eq!(held.len(), expected.len());
        for (i, item) in held.iter().enumerate() {
            assert_eq!(item.as_ref(), expected[i]);
        }
    });
    [1; 32]
}

fn block(raw: &[Vec<u8>], matched: bool) -> Result<CheckedBlock, ReceiptError> {
    let held: Vec<_> = raw
        .iter()
        .map(|r| Once {
            raw: r,
            accessed: Cell::new(false),
        })
        .collect();
    ROOTS.set(0);
    WANTED.set(raw.to_vec());
    let out = check_block_receipts(&held, &[u8::from(matched); 32]);
    assert_eq!(ROOTS.get(), 1);
    assert!(held.iter().all(|item| item.accessed.replace(false)));
    ROOTS.set(0);
    let deferred = checked_coin_records(&held, &[u8::from(matched); 32]).map(|rows| CheckedBlock {
        records: rows.collect(),
    });
    assert_eq!(ROOTS.get(), 1);
    assert!(held.iter().all(|item| item.accessed.get()));
    assert_eq!(out, deferred);
    out
}

fn hex(s: &str) -> Vec<u8> {
    let raw = s.strip_prefix('x').unwrap();
    assert_eq!(raw.len() % 2, 0);
    (0..raw.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&raw[i..i + 2], 16).unwrap())
        .collect()
}

fn bytes(mut xs: &[u8]) -> String {
    let mut parts = Vec::new();
    let mut small = Vec::new();
    while let Some(&b) = xs.first() {
        let count = xs.iter().take_while(|&&x| x == b).count();
        if count < 8 {
            small.extend_from_slice(&xs[..count]);
        } else {
            if !small.is_empty() {
                parts.push(format!("{small:?}"));
                small.clear();
            }
            parts.push(format!("List.replicate {count} {b}"));
        }
        xs = &xs[count..];
    }
    if !small.is_empty() || parts.is_empty() {
        parts.push(format!("{small:?}"));
    }
    format!("({})", parts.join(" ++ "))
}

fn append(row: &AppendedLeaf) -> String {
    let salt = row
        .salt
        .as_ref()
        .map_or("none".into(), |s| format!("some {}", bytes(&s.0)));
    format!(
        "⟨{},{},{},{},{}⟩",
        row.tree_index,
        row.position,
        bytes(&row.leaf.0),
        bytes(&row.note),
        salt
    )
}

fn record(row: &CoinRecord) -> String {
    match row {
        CoinRecord::Commit { appended, v } => format!(".commit {} {}", append(appended), bytes(v)),
        CoinRecord::Reveal {
            remainder,
            marker,
            recipient,
            out,
        } => format!(
            ".reveal {} {} {} {}",
            append(remainder),
            bytes(&marker.0),
            bytes(recipient),
            bytes(out)
        ),
    }
}

fn records(block: &CheckedBlock) -> String {
    format!(
        "some [{}]",
        block
            .records()
            .iter()
            .map(record)
            .collect::<Vec<_>>()
            .join(",")
    )
}

fn main() {
    assert!(coin_record(&[], &[]).is_err());
    let input = fs::read_to_string("go.txt").unwrap();
    let mut out = String::new();
    let mut names = Vec::new();
    let mut successful = Vec::new();
    let mut first_missing = None;
    let mut summary = String::new();
    for (index, row) in input.lines().enumerate() {
        let fields: Vec<_> = row.split_whitespace().collect();
        let [label, destination, stop, wire] = fields.as_slice() else {
            panic!("fixture")
        };
        let stop: isize = stop.parse().unwrap();
        let address = match *destination {
            "coin" => COIN_TREE_ACCOUNT,
            "data" => DATA_TREE_ACCOUNT,
            _ => panic!("address"),
        };
        let raw = hex(wire);
        let mut visits = Vec::new();
        let read = read_receipt(index, &raw, &address, |log, success, topics, data| {
            let list = topics
                .iter()
                .map(|t| bytes(t))
                .collect::<Vec<_>>()
                .join(",");
            visits.push(format!(
                "⟨{log},{success},⟨{destination}Account,[{list}],{}⟩⟩",
                bytes(data)
            ));
            if log as isize == stop {
                Err(ReceiptError::CoinLog {
                    receipt: index,
                    log,
                    reason: "declined",
                })
            } else {
                Ok(())
            }
        });
        let verdict = match read {
            Ok(total) => format!(".done,some {total}"),
            Err(ReceiptError::Receipt { receipt, .. }) => {
                assert_eq!(receipt, index);
                ".malformed,none".to_owned()
            }
            Err(ReceiptError::CoinLog { receipt, log, .. }) => {
                assert_eq!(receipt, index);
                assert_eq!(log as isize, stop);
                ".refused,none".to_owned()
            }
            _ => panic!("read error"),
        };
        let single = std::slice::from_ref(&raw);
        assert_eq!(block(single, false), Err(ReceiptError::RootMismatch));
        let checked = block(single, true);
        let result = match checked {
            Ok(b) => {
                if matches!(*label, "payment" | "older" | "policy" | "empty") {
                    successful.push((index, raw.clone()));
                }
                records(&b)
            }
            Err(ReceiptError::CoinLog { receipt, .. } | ReceiptError::Receipt { receipt, .. }) => {
                assert_eq!(receipt, 0);
                first_missing.get_or_insert((index, raw.clone()));
                "none".into()
            }
            _ => panic!("block error"),
        };
        writeln!(
            &mut summary,
            "{label} {verdict} visits={} block={}",
            visits.len(),
            result != "none"
        )
        .unwrap();
        let refuse = if stop < 0 {
            "none".to_owned()
        } else {
            format!("(some {stop})")
        };
        let name = format!("native{index}");
        writeln!(&mut out, "def wire{index} : Bytes := {}", bytes(&raw)).unwrap();
        writeln!(&mut out,"theorem {name} :\n    observe {destination}Account {refuse} wire{index} = ({verdict},[{}]) ∧\n    one coinAccount knownTags wire{index} = {result} := by decide\n",visits.join(",")).unwrap();
        names.push(name);
    }
    assert_eq!(successful.len(), 4);
    let (index, refused) = first_missing.unwrap();
    for mode in 0..3 {
        let mut sample = successful.clone();
        if mode == 1 {
            sample.insert(1, (index, refused.clone()));
        }
        let held: Vec<_> = sample.iter().map(|(_, wire)| wire.clone()).collect();
        let wires = sample
            .iter()
            .map(|(i, _)| format!("wire{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let matched = mode != 2;
        let result = match block(&held, matched) {
            Ok(b) if mode == 0 => records(&b),
            Err(
                ReceiptError::CoinLog { receipt: 1, .. } | ReceiptError::Receipt { receipt: 1, .. },
            ) if mode == 1 => "none".into(),
            Err(ReceiptError::RootMismatch) if mode == 2 => "none".into(),
            _ => panic!("multi receipt result"),
        };
        let name = format!("batch{mode}");
        writeln!(
            &mut out,
            "theorem {name} : observedBlock {matched} [{wires}] = {result} := by decide"
        )
        .unwrap();
        names.push(name);
    }
    println!("import ReadFixtures\nnamespace Ghost.ReceiptRead\nopen HeaderParse\n\n{out}");
    for name in names {
        println!("#print axioms {name}");
    }
    println!("end Ghost.ReceiptRead");
    fs::write("summary.txt", summary).unwrap();
}
