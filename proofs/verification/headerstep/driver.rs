//! Synthetic headers and supplied observation labels for the unchanged transition.
use std::{
    cell::Cell,
    cmp::Ordering,
    collections::HashMap,
    sync::atomic::{AtomicUsize, Ordering as MemoryOrder},
};

include!("header.rs");
include!("chain.rs");

fn label(n: u64) -> [u8; 32] {
    let mut l = [0; 32];
    l[24..].copy_from_slice(&n.to_be_bytes());
    l
}
fn tag(raw: &[u8]) -> u8 {
    decode(raw).unwrap().value(raw, 2)[0]
}
fn keccak256(raw: &[u8]) -> [u8; 32] {
    label(u64::from(tag(raw)))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealError {
    Fixture,
}

struct SealKey([u8; 32]);

fn seed_height(height: u64) -> u64 {
    height / 10
}
fn required_difficulty(_: &ChainParams, _: u64, _: u64, time: u64) -> U256 {
    U256::from(if time == 50 { 10 } else { 1 })
}

thread_local! {static KEYS:Cell<usize>=const { Cell::new(0) };}
static CHECKS: AtomicUsize = AtomicUsize::new(0);

impl HeaderChain {
    fn key_block(&self, _: &[u8; 32], height: u64) -> Option<[u8; 32]> {
        assert!(self.pinned_keys.is_empty());
        KEYS.set(KEYS.get() + 1);
        (height != 40).then(|| label(seed_height(height)))
    }
    fn seal_key(&mut self, key: [u8; 32]) -> &SealKey {
        self.caches.clear();
        self.caches.push((key, SealKey(key)));
        &self.caches[0].1
    }
}

fn verify_seal(raw: &[u8], required: &[u8; 32], key: &SealKey) -> Result<(), SealError> {
    CHECKS.fetch_add(1, MemoryOrder::Relaxed);
    let fields = header_fields(raw).unwrap();
    assert_eq!(key.0, label(seed_height(fields.number)));
    assert_eq!(required, &label(if fields.timestamp == 50 { 10 } else { 1 }));
    if tag(raw) == 200 {
        Err(SealError::Fixture)
    } else {
        Ok(())
    }
}
fn encode(bytes: &[u8], list: bool) -> Vec<u8> {
    if !list && bytes.len() == 1 && bytes[0] < 128 {
        return bytes.to_vec();
    }
    let base = if list { 192 } else { 128 };
    let mut result = match bytes.len() {
        n @ 0..=55 => vec![base + n as u8],
        n @ 56..=255 => vec![base + 56, n as u8],
        n @ 256..=65535 => vec![base + 57, (n >> 8) as u8, n as u8],
        _ => unreachable!("small fixtures"),
    };
    result.extend_from_slice(bytes);
    result
}

fn runs(bytes: &[u8]) -> Vec<(u8, usize)> {
    bytes.chunk_by(|a, b| a == b).map(|s| (s[0], s.len())).collect()
}

fn lean_error(e: HeaderError) -> &'static str {
    match e {
        HeaderError::NonCanonicalRlp => ".rlp",
        HeaderError::TrailingBytes => ".trailing",
        HeaderError::ItemCount => ".itemCount",
        HeaderError::FieldSize => ".fieldSize",
        HeaderError::NonCanonicalInteger => ".nonCanonicalInteger",
        HeaderError::IntegerRange => ".integerRange",
    }
}

fn digits(n: u64) -> Vec<u8> {
    n.to_be_bytes().into_iter().skip_while(|b| *b == 0).collect()
}

#[derive(Clone, Copy)]
struct Proposal(u8, u8, u64, u64, u8);

impl Proposal {
    fn raw(self) -> Vec<u8> {
        let Self(id, parent, n, t, d) = self;
        let mut fields: Vec<_> = [
            32, 32, 20, 32, 32, 32, 256, 1, 1, 0, 0, 1, 0, 32, 8, 0, 32, 32, 32, 32, 32, 32, 32,
        ]
        .into_iter()
        .map(|len| vec![0; len])
        .collect();
        fields[0] = label(u64::from(parent)).to_vec();
        fields[2][0] = id;
        fields[7] = digits(u64::from(d));
        fields[8] = digits(n);
        fields[11] = digits(t);
        let body = fields.iter().flat_map(|v| encode(v, false)).collect::<Vec<_>>();
        encode(&body, true)
    }
    fn lean(self) -> String {
        let Self(id, parent, n, t, d) = self;
        format!("⟨{id},{parent},{n},{t},{d}⟩")
    }
}

struct Fixture {
    start: u64,
    work: U256,
    now: u64,
    headers: Vec<Proposal>,
}

impl Fixture {
    fn new(headers: Vec<Proposal>) -> Self {
        Self {
            start: 0,
            work: U256::from(2),
            now: 50,
            headers,
        }
    }
    fn chain(&self) -> HeaderChain {
        let root = label(1);
        let genesis = Held {
            rlp: vec![],
            parent: label(0),
            number: self.start,
            timestamp: 0,
            total_work: self.work,
        };
        HeaderChain {
            params: ChainParams {
                block_time: 1,
                half_life: 1,
                start_difficulty: 1,
                min_difficulty: 1,
                future_drift: 2,
            },
            genesis_timestamp: 0,
            headers: HashMap::from([(root, genesis)]),
            start_height: self.start,
            pinned_keys: HashMap::new(),
            best: vec![root],
            caches: vec![],
        }
    }
    fn sample(&self) -> (String, (usize, usize)) {
        let mut chain = self.chain();
        let raws = self.headers.iter().map(|h| h.raw()).collect::<Vec<_>>();
        let parsed = raws
            .iter()
            .map(|raw| ParsedHeader::parse(raw).unwrap())
            .collect::<Vec<_>>();
        for (p, expected) in parsed.iter().zip(&self.headers) {
            let Proposal(id, parent, n, t, d) = *expected;
            assert_eq!(p.fields.hash, label(u64::from(id)));
            assert_eq!(fee_fields(p.bytes), Some((0, 0, 0)));
            assert_eq!(execution_roots(p.bytes), Ok(([0; 32], [0; 32])));
            assert_eq!(p.fields.parent_hash, label(u64::from(parent)));
            assert_eq!((p.fields.number, p.fields.timestamp), (n, t));
            assert_eq!(p.fields.difficulty, digits(u64::from(d)));
        }
        KEYS.set(0);
        CHECKS.store(0, MemoryOrder::Relaxed);
        let (added, failure) = chain.add_parsed_headers(&parsed, self.now);
        let calls = (KEYS.get(), CHECKS.load(MemoryOrder::Relaxed));
        let mut held: Vec<_> = chain.headers.iter().collect();
        held.sort_by_key(|(id, _)| **id);
        for (id, h) in &held {
            if **id != label(1) {
                assert!(raws.contains(&h.rlp));
                assert_eq!(keccak256(&h.rlp), **id);
            }
        }
        let records = held
            .into_iter()
            .map(|(id, h)| {
                format!(
                    "⟨{},{},{},{},{}⟩",
                    id[31],
                    h.parent[31],
                    h.number,
                    h.timestamp,
                    work(h.total_work)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let route = chain.best.iter().map(|id| id[31]).collect::<Vec<_>>();
        let outcomes = added.into_iter().map(outcome).collect::<Vec<_>>().join(",");
        let error = failure.map_or_else(|| "none".into(), |e| format!("some ({})", fault(e)));
        let inputs = self.headers.iter().map(|h| h.lean()).collect::<Vec<_>>().join(",");
        let args = format!("⟨{},{},{},[{inputs}]⟩", self.start, work(self.work), self.now);
        let report = format!(
            "⟨[{outcomes}],{error},{route:?},{},[{records}]⟩",
            work(chain.best_total_work())
        );
        (format!("({args},{report})"), calls)
    }
}

fn work(w: U256) -> String {
    let [a, b, c, d] = w.0;
    if [b, c, d] == [0, 0, 0] {
        return a.to_string();
    }
    format!("({a}+{b}*2^64+{c}*2^128+{d}*2^192)")
}
fn outcome(a: Added) -> String {
    match a {
        Added::Extended => ".extended".into(),
        Added::SideBranch => ".sideBranch".into(),
        Added::AlreadyHeld => ".alreadyHeld".into(),
        Added::Reorganised { removed, added } => format!(".reorganised {removed} {added}"),
    }
}
fn fault(e: ChainError) -> String {
    match e {
        ChainError::Header(h) => format!(".header {}", lean_error(h)),
        ChainError::Seal(_) => ".seal 1".into(),
        _ => {
            let mut name = format!("{e:?}");
            name[0..1].make_ascii_lowercase();
            format!(".{name}")
        }
    }
}
fn straight(n: u8) -> Vec<Proposal> {
    (1..=n)
        .map(|i| Proposal(i + 1, i, u64::from(i), u64::from(i), 1))
        .collect()
}
fn cases() -> Vec<Fixture> {
    use Proposal as P;
    let mut all = vec![];
    for n in [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 16, 17, 25] {
        all.push(Fixture::new(straight(n)))
    }
    let h = P(2, 1, 1, 1, 1);
    let i = P(3, 2, 2, 2, 1);
    let j = P(4, 3, 3, 3, 1);
    for hs in [
        vec![h, i, j, P(5, 1, 1, 4, 1), P(6, 5, 2, 50, 10), P(7, 6, 3, 51, 1)],
        vec![h, i, j, P(5, 1, 1, 50, 10), P(6, 4, 4, 4, 1)],
        vec![h, P(3, 1, 1, 1, 1), P(4, 3, 2, 2, 1), P(5, 2, 2, 4, 1)],
        vec![h, h, i, j],
        vec![h, i, i, j],
        vec![h, i, j, h],
        vec![P(1, 99, 1, 51, 1), h],
        vec![h, i, P(4, 3, 4, 2, 10), j],
        vec![h, i, P(4, 3, 3, 2, 1), j],
        vec![h, P(3, 2, 2, 2, 5), j],
        vec![h, P(3, 2, 2, 2, 0), j],
        vec![h, P(3, 99, 2, 2, 1), i],
        vec![i, h],
        vec![h, i, P(4, 3, 3, 52, 1)],
        vec![h, i, P(4, 3, 3, 53, 1), P(5, 4, 4, 54, 1)],
        vec![h, P(200, 2, 2, 53, 1), P(4, 200, 3, 54, 1)],
        vec![h, P(200, 2, 2, 2, 1), P(4, 200, 3, 3, 1), P(5, 4, 4, 4, 1)],
        vec![P(200, 1, 1, 1, 1), P(3, 200, 2, 2, 1), j],
        vec![h, P(3, 2, 2, 53, 1), P(200, 3, 3, 54, 1)],
        vec![h, i, P(4, 3, 3, 1 << 63, 1)],
        vec![P(2, 1, 1, 0, 1), i],
    ] {
        all.push(Fixture::new(hs))
    }
    for n in [1, 2, 3, 7, 8, 9, 10, 11, 17] {
        let mut hs = straight(19);
        hs[n - 1].0 = 200;
        hs[n].1 = 200;
        all.push(Fixture::new(hs));
    }
    for work in [
        U256::MAX,
        U256([u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX]),
        U256([u64::MAX, u64::MAX, u64::MAX, 0]),
    ] {
        all.push(Fixture {
            work,
            ..Fixture::new(vec![h, i, j])
        });
    }
    all.extend([
        Fixture {
            start: 39,
            ..Fixture::new(vec![P(2, 1, 40, 1, 1), P(3, 2, 41, 2, 1)])
        },
        Fixture {
            start: u64::MAX,
            ..Fixture::new(vec![P(2, 1, 0, 1, 1)])
        },
        Fixture {
            now: u64::MAX,
            ..Fixture::new(vec![P(2, 1, 1, (1 << 63) - 1, 1)])
        },
        Fixture {
            now: u64::MAX,
            ..Fixture::new(vec![P(2, 1, 1, 1 << 63, 1)])
        },
    ]);
    all
}
fn raw_cases() {
    println!("def rawSamples : List RawSample := [");
    for input in [
        None,
        Some(Proposal(2, 1, 1, 1, 1)),
        Some(Proposal(200, 1, 1, 1, 1)),
        Some(Proposal(2, 99, 1, 1, 1)),
        Some(Proposal(2, 1, 1, 53, 1)),
        Some(Proposal(2, 1, 1, 1, 8)),
    ] {
        let raw = input.map_or_else(|| vec![0xc0], Proposal::raw);
        let id = input.map_or(0, |h| h.0);
        for saved in [false, true] {
            let mut chain = Fixture::new(vec![]).chain();
            let result = if saved {
                chain.add_saved_header(&raw, 50)
            } else {
                chain.add_header(&raw, 50)
            };
            let code = match result {
                Ok(o) => format!(".ok ({})", outcome(o)),
                Err(e) => format!(".error ({})", fault(e)),
            };
            let stored = chain.header(&label(u64::from(id))) == Some(raw.as_slice());
            println!("  ⟨{:?},{id},{saved},{code},{stored}⟩,", runs(&raw));
        }
    }
    println!("]");
}

fn main() {
    println!("import StepReplay\n\nnamespace Ghost.HeaderStep\n");
    println!("def samples : List (Scenario × Report) := [");
    let mut observations = vec![];
    for fixture in cases() {
        let (summary, calls) = fixture.sample();
        println!("  {summary},");
        observations.push(calls);
    }
    println!("]\n");
    raw_cases();
    println!("\ndef calls : List (Nat × Nat) := {observations:?}\n\nend Ghost.HeaderStep");
}
