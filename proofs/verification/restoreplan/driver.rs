//! Compile the original planner with offline observations instead of keys,
//! random sources, note operations or a transport.
extern crate self as rand_core;
pub trait CryptoRng {
    fn fill_bytes(&mut self, out: &mut [u8]);
}

mod widths {
    include!("widths.rs");
}
mod derive {
    pub struct NoteKey;
}
mod lookup {
    pub use crate::widths::LookupTag;
    pub fn lookup_tag(_: &crate::derive::NoteKey, n: u64) -> LookupTag {
        (u128::from(n + 1) << 112).to_be_bytes()
    }
}
mod commit {
    pub use crate::widths::COIN_V2;
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub struct Commitment(pub [u8; 32]);
    impl Commitment {
        pub fn from_bytes(bytes: [u8; 32]) -> Self {
            Self(bytes)
        }
        pub fn as_bytes(&self) -> &[u8; 32] {
            &self.0
        }
    }
    pub fn salted_coin_marker(_: &(), _: &(), _: &u64) -> Commitment {
        Commitment(crate::marker(7))
    }
}
mod key {
    use super::{commit::Commitment, derive::NoteKey};
    pub struct PhantomKey;
    pub struct Rebuilt {
        pub commitment: Commitment,
    }
    impl PhantomKey {
        pub fn key_bytes(&self) -> Self {
            Self
        }
        pub fn note_key(&self) -> NoteKey {
            NoteKey
        }
        pub fn reveal_secret(&self) {}
        pub fn blinding(&self, _: u64) {}
        pub fn coin_commit_with_rule(&self, _: u64, amount: u8, rule: u8, salt: u64) -> Rebuilt {
            assert_eq!((amount, rule), (1, 0));
            Rebuilt {
                commitment: Commitment(crate::leaf(salt)),
            }
        }
    }
}
mod note {
    pub use crate::widths::NOTE_BYTES;
    use crate::{commit::Commitment, derive::NoteKey, widths::REVEAL_NOTE_BYTES};
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct NoteContents {
        pub type_tag: [u8; 2],
        pub number: u64,
        pub salt: u64,
        pub amount: u8,
        pub rule: u8,
    }
    pub enum NoteError {
        Unauthentic,
        Other,
    }

    fn observation(chain: u64, bytes: &[u8]) -> NoteContents {
        assert_eq!(chain, 77);
        NoteContents {
            type_tag: if bytes[0] == 5 { [1, 2] } else { [2, 1] },
            number: u64::from_be_bytes(bytes[1..9].try_into().unwrap()),
            salt: u64::from_be_bytes(bytes[9..17].try_into().unwrap()),
            amount: 1,
            rule: 0,
        }
    }
    pub fn decrypt_note(
        _: &NoteKey,
        chain: u64,
        _: &Commitment,
        bytes: &[u8; NOTE_BYTES],
    ) -> Result<NoteContents, NoteError> {
        match bytes[0] {
            3 | 6 => Err(NoteError::Unauthentic),
            10 => Err(NoteError::Other),
            _ => Ok(observation(chain, bytes)),
        }
    }
    pub fn unpad_reveal_note(bytes: &[u8; NOTE_BYTES]) -> Option<[u8; REVEAL_NOTE_BYTES]> {
        (bytes[0] != 6).then(|| bytes[..REVEAL_NOTE_BYTES].try_into().unwrap())
    }
    pub fn decrypt_note_v2(
        _: &NoteKey,
        chain: u64,
        _: &Commitment,
        bytes: &[u8; REVEAL_NOTE_BYTES],
    ) -> Result<NoteContents, NoteError> {
        Ok(observation(chain, bytes))
    }
}
mod wipe {
    pub fn wipe(x: &mut [u8]) {
        x.fill(0);
    }
}
pub mod restore_requests;
use key::PhantomKey;
use restore_requests::*;

fn marker(head: u8) -> [u8; 32] {
    let mut out = [0; 32];
    out[1] = head;
    out
}
fn leaf(n: u64) -> [u8; 32] {
    let mut out = [0; 32];
    out[..8].copy_from_slice(&n.to_be_bytes());
    out
}

#[derive(Default)]
struct Draw {
    queries: usize,
    draws: usize,
}
impl CryptoRng for Draw {
    fn fill_bytes(&mut self, out: &mut [u8]) {
        match out.len() {
            32 => {
                out.fill((self.queries % 31 + 1) as u8);
                self.queries += 1;
            }
            8 => {
                let n = if self.draws.is_multiple_of(2) { u64::MAX } else { 5 };
                self.draws += 1;
                out.copy_from_slice(&n.to_be_bytes());
            }
            _ => panic!("unexpected draw width"),
        }
    }
}

#[derive(Clone, Copy)]
struct Case {
    count: u64,
    base: u64,
    decoys: u64,
    mode: u8,
    mark: u8,
}

impl Case {
    fn lean(self) -> String {
        format!(
            "⟨{},{},{},{},{}⟩",
            self.count, self.base, self.decoys, self.mode, self.mark
        )
    }
    fn answer(self, req: &Request) -> Answer {
        let p = req.record;
        match req.query.kind {
            QueryKind::Probe => {
                if self.mode == 9 || self.mode == 11 {
                    return Answer::Record(vec![]);
                }
                let low = |index| LookupHint {
                    tag: [0; 16],
                    position: 0,
                    index_position: index,
                };
                let mut hints = vec![low(1), low(8256)];
                if p > 0 && p <= self.count {
                    let n = p - 1;
                    let tag = lookup::lookup_tag(&derive::NoteKey, n);
                    for d in (0..=self.decoys).rev() {
                        hints.push(LookupHint {
                            tag,
                            position: self.base + 64 * n + d,
                            index_position: 55 + d,
                        });
                    }
                }
                Answer::LookupHints(hints)
            }
            QueryKind::Note => {
                if self.mode == 8 {
                    return Answer::Record(vec![]);
                }
                let mut data = vec![0; 380 - usize::from(self.mode == 1)];
                let relative = p.saturating_sub(self.base);
                let n = relative / 64 + u64::from(self.mode == 4);
                let token = p + u64::from(relative % 64 < self.decoys);
                data[0] = self.mode;
                data[1..9].copy_from_slice(&n.to_be_bytes());
                data[9..17].copy_from_slice(&token.to_be_bytes());
                Answer::Note(data)
            }
            QueryKind::CoinLeaves if self.mode == 2 => Answer::Leaves(vec![]),
            QueryKind::CoinLeaves => Answer::Leaves((0..64).map(|i| leaf(p * 64 + i)).collect()),
            QueryKind::MarkerHint => {
                if self.mark == 2 {
                    return Answer::Record(vec![]);
                }
                let m = |id, position| MarkerHint {
                    marker: marker(id),
                    set_position: position,
                };
                let mut xs = vec![m(8, 5), m(6, 8193), m(4, 100), m(6, 8256)];
                if self.mark == 0 {
                    xs.extend([m(7, 12288), m(7, 20000)])
                }
                Answer::MarkerHints(xs)
            }
            _ => Answer::Record(vec![req.query.slot]),
        }
    }
}

struct Server {
    case: Case,
    trace: Vec<(Request, Answer)>,
}
impl LookupSource for Server {
    fn records(&self, db: Database) -> u64 {
        if self.case.mode == 9 {
            return 0;
        }
        match db {
            Database::LookupHints | Database::MarkerHints => 65536,
            Database::HintOverflow => 32768,
            _ => 1 << 20,
        }
    }
    fn fetch(&mut self, req: &Request) -> Answer {
        let answer = self.case.answer(req);
        self.trace.push((*req, answer.clone()));
        answer
    }
}

fn inspect(server: &Server, draws: &Draw, sessions: &[RestoreRequests]) {
    assert_eq!(server.trace.len(), sessions.len() * 31);
    assert_eq!(draws.queries, server.trace.len());
    let mut padded = 0;
    for (seen, s) in server.trace.as_chunks::<31>().0.iter().zip(sessions) {
        assert_eq!(s.shapes(), plan());
        assert_eq!(s.queries(), seen.iter().map(|(r, _)| r.query).collect::<Vec<_>>());
        for (slot, (e, (req, answer))) in s.exchanges.iter().zip(seen).enumerate() {
            assert_eq!(e.query.randomness, [(slot + 1) as u8; 32]);
            assert_eq!(e.query, req.query);
            assert_eq!(e.record, req.record);
            assert_eq!(&e.answer, answer);
            if e.padding {
                padded += 1;
                assert_eq!(e.record, if server.case.mode == 9 { 0 } else { 5 });
            }
            if slot == 0 || slot >= 22 {
                assert_eq!(s.exchange(e.query.kind), Some(e));
            }
        }
    }
    assert_eq!(draws.draws, if server.case.mode == 9 { 0 } else { 2 * padded });
}

fn run(case: Case) -> RestoreRequests {
    let mut source = Server { case, trace: vec![] };
    let mut draws = Draw::default();
    let s = restore_requests(&PhantomKey, 77, &mut source, &mut draws);
    inspect(&source, &draws, std::slice::from_ref(&s));
    s
}
fn outcome(p: Probed) -> String {
    match p {
        Probed::Nothing => ".nothing".into(),
        Probed::Found { number, position } => format!(".found {number} {position}"),
        Probed::BeyondLimit => ".beyond".into(),
    }
}
fn trace(s: &RestoreRequests) -> String {
    let records = s
        .exchanges
        .iter()
        .map(|e| e.record * 2 + u64::from(e.padding))
        .collect::<Vec<_>>();
    format!("⟨{},{records:?}⟩", outcome(s.probed))
}
fn constructor<T: std::fmt::Debug>(value: T) -> String {
    let mut name = format!("{value:?}");
    name[0..1].make_ascii_lowercase();
    format!(".{name}")
}
fn main() {
    println!("import PlanReplay\n\nnamespace Ghost.RestorePlan\n");
    println!("def actualPlan : List Shape := [");
    for s in plan() {
        println!("  ⟨{},{},{}⟩,", constructor(s.database), constructor(s.kind), s.slot);
    }
    println!("]\n");
    let standard = Case {
        count: 1,
        base: 4096,
        decoys: 0,
        mode: 0,
        mark: 0,
    };
    let mut agreed = 0;
    let mut peak = 0;
    for count in 0..=1025 {
        let s = run(Case { count, ..standard });
        let expected = match count {
            0 => Probed::Nothing,
            1025 => Probed::BeyondLimit,
            _ => Probed::Found {
                number: count - 1,
                position: 4096 + 64 * (count - 1),
            },
        };
        if s.probed == expected {
            agreed += 1;
        }
        let active = s.exchanges[..22].iter().filter(|e| !e.padding).count();
        peak = peak.max(active);
    }
    println!("def exhaustive : Nat × Nat := ({agreed},{peak})\n");
    println!("def samples : List (Fixture × Log) := [");
    for count in [0, 1, 2, 3, 4, 5, 63, 64, 65, 511, 512, 513, 1023, 1024, 1025] {
        let c = Case { count, ..standard };
        println!("  ({},{}),", c.lean(), trace(&run(c)));
    }
    for mode in 1..=11 {
        let c = Case {
            count: 3,
            base: 4095,
            mode,
            mark: 1,
            ..standard
        };
        println!("  ({},{}),", c.lean(), trace(&run(c)));
    }
    for (base, mark) in [(0, 0), (63, 1), (64, 2), (4095, 0), (4096, 1), (4097, 2)] {
        let c = Case { base, mark, ..standard };
        println!("  ({},{}),", c.lean(), trace(&run(c)));
    }
    println!("]\n\ndef walks : List (Fixture × Nat × Summary) := [");
    for (count, decoys, mode, limit) in [
        (0, 0, 0, 16),
        (1025, 0, 0, 16),
        (1, 0, 0, 0),
        (1, 1, 0, 0),
        (1, 2, 0, 1),
        (1, 2, 0, 2),
        (1, 2, 0, 3),
        (1, 2, 0, 16),
        (3, 1, 3, 16),
        (1, 0, 1, 16),
        (2, 0, 6, 3),
        (1, 1, 4, 4),
    ] {
        let case = Case {
            count,
            decoys,
            mode,
            ..standard
        };
        let mut source = Server { case, trace: vec![] };
        let mut draws = Draw::default();
        let result = restore_requests_walking_tags(&PhantomKey, 77, limit, &mut source, &mut draws);
        inspect(&source, &draws, &result.sessions);
        let traces = result.sessions.iter().map(trace).collect::<Vec<_>>().join(", ");
        let verified = result.verified_note.map_or("none".into(), |c| {
            format!("some ⟨{},{},{}⟩", c.type_tag == commit::COIN_V2, c.number, c.salt)
        });
        let skips = result
            .skipped
            .iter()
            .map(|(tag, p)| (u128::from_be_bytes(*tag), *p))
            .collect::<Vec<_>>();
        println!(
            "  ({},{limit},⟨[{traces}],{},{verified},{skips:?}⟩),",
            case.lean(),
            outcome(result.probed)
        );
    }
    println!("]\n\nend Ghost.RestorePlan");
}
