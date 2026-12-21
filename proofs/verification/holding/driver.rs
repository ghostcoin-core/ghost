// The book and verification control flow come from the selected libraries.
// The chain reader and proof result below are inputs to this comparison.
extern crate alloc;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

type Word = [u8; 32];

#[derive(Debug, PartialEq, Eq)]
pub enum ProofError {
    ChallengeAlreadyIssued,
    ChallengeUnknown,
    ChallengeExpired,
    ChallengeUsed,
    Invalid,
}
#[derive(Debug, PartialEq, Eq)]
pub enum DataError {
    StaleChallenge,
    Proof(ProofError),
}
pub struct Proof(bool);
pub struct ChainParams;
pub struct HoldContext {
    challenge: Word,
    root: Word,
    marker_set_root: Word,
}
impl HoldContext {
    fn check(&self) -> Result<(), ProofError> {
        Ok(())
    }
}
fn verify_hold(_: &ChainParams, _: &HoldContext, p: &Proof) -> Result<(), ProofError> {
    if p.0 {
        Ok(())
    } else {
        Err(ProofError::Invalid)
    }
}

// BOOK
// ADMIT

mod tree_state {
    // SETTLE
}
mod seal {
    pub fn data_hold_roots(a: &super::Word, b: &super::Word) -> Option<(super::Word, super::Word)> {
        Some((*a, *b))
    }
}
pub struct ProvenChain {
    tip: u64,
    network: u8,
    data: Option<Word>,
    markers: Option<Word>,
}
impl ProvenChain {
    fn tip_height(&self) -> u64 {
        self.tip
    }
    fn network(&self) -> u8 {
        self.network
    }
    fn header_at(&self, height: u64) -> Option<&Word> {
        if height == self.tip {
            self.markers.as_ref()
        } else {
            self.data.as_ref()
        }
    }
    // ROOTS
}
struct IssuedDataHold {
    params: ChainParams,
    context: HoldContext,
    tree_height: u64,
    network: u8,
}
impl IssuedDataHold {
    // CLIENT
}

fn check_book() {
    // Four operations at four steps on two IDs. Every issue also prunes
    // expired entries, even when the requested ID is already occupied.
    let mut traces = 0;
    for life in [0, 1, 3, 7, u64::MAX] {
        for steps in 0..8usize.pow(4) {
            let mut b = ChallengeBook::new(life);
            let mut slots = [None; 2];
            for (i, now) in [1, 1, 4, 7].into_iter().enumerate() {
                let op = (steps >> (3 * i)) & 7;
                let id = op % 2;
                let key = [id as u8; 32];
                if op < 4 {
                    for entry in &mut slots {
                        if matches!(*entry,Some((d,_)) if d <= now) {
                            *entry = None;
                        }
                    }
                }
                match op / 2 {
                    0 => {
                        let ok = slots[id].is_none();
                        assert_eq!(b.issue(key, now).is_ok(), ok);
                        if ok {
                            slots[id] = Some((now.saturating_add(life), false));
                        }
                    }
                    1 => b.prune(now),
                    2 => {
                        let ok = matches!(slots[id],Some((d,false)) if now < d);
                        assert_eq!(b.accept(&key, now).is_ok(), ok);
                        if ok {
                            slots[id].as_mut().unwrap().1 = true;
                        }
                    }
                    _ => (),
                }
                let mut expected = vec![];
                for (k, slot) in slots.iter().enumerate() {
                    let key = [k as u8; 32];
                    assert_eq!(b.entries.get(&key).map(|e| (e.expires, e.used)), *slot);
                    if let Some((d, _)) = slot {
                        expected.push((*d, key));
                    }
                    let want = match slot {
                        None => Err(ProofError::ChallengeUnknown),
                        Some((_, true)) => Err(ProofError::ChallengeUsed),
                        Some((d, false)) if *d <= now => Err(ProofError::ChallengeExpired),
                        _ => Ok(()),
                    };
                    assert_eq!(b.check(&key, now), want);
                }
                expected.sort_unstable();
                let mut actual = vec![];
                let mut queue = b.deadlines.clone();
                while let Some(Reverse(item)) = queue.pop() {
                    actual.push(item);
                }
                assert_eq!(actual, expected);
            }
            traces += 1;
        }
    }
    eprintln!("Checked {traces} challenge book traces.");
}

fn main() {
    check_book();
    let mut all = vec![];
    let mut checked = 0;
    let key = [5; 32];
    let max = u64::MAX;
    for (issued, life, a, b) in [
        (5, 10, 5, 5),
        (5, 10, 14, 14),
        (5, 10, 14, 15),
        (5, 10, 15, 15),
        (5, 0, 5, 5),
        (max - 1, 3, max - 1, max),
        (max - 1, 3, max - 1, max - 1),
        (max, 10, max, max),
    ] {
        for mode in 0..9 {
            for stage in 0..3 {
                for valid in [false, true] {
                    let mut book = ChallengeBook::new(life);
                    if stage > 0 {
                        book.issue(key, issued).unwrap();
                    }
                    if stage == 2 && book.accept(&key, issued).is_err() {
                        continue;
                    }
                    let q = IssuedDataHold {
                        params: ChainParams,
                        network: 1,
                        tree_height: 7,
                        context: HoldContext {
                            challenge: key,
                            root: [3; 32],
                            marker_set_root: [4; 32],
                        },
                    };
                    let view = ProvenChain {
                        network: if mode == 1 { 2 } else { 1 },
                        tip: match mode {
                            2 => 8,
                            3 => 6,
                            8 => 12,
                            _ => 9,
                        },
                        data: match mode {
                            4 => None,
                            5 => Some([7; 32]),
                            _ => Some([3; 32]),
                        },
                        markers: match mode {
                            6 => None,
                            7 => Some([8; 32]),
                            _ => Some([4; 32]),
                        },
                    };
                    let mut reads = 0;
                    let r = q.verify(&view, &mut book, &Proof(valid), || {
                        reads += 1;
                        if reads == 1 {
                            a
                        } else {
                            b
                        }
                    });
                    let (out, expected_reads) = match r {
                        Ok(()) => ("accepted", 2),
                        Err(DataError::StaleChallenge) => ("stale", 0),
                        Err(DataError::Proof(ProofError::Invalid)) => ("invalid", 1),
                        Err(DataError::Proof(ProofError::ChallengeUsed)) => ("used", 1),
                        Err(DataError::Proof(ProofError::ChallengeUnknown)) => ("unknown", 1),
                        Err(DataError::Proof(ProofError::ChallengeExpired)) => (
                            "expired",
                            if a >= issued.saturating_add(life) {
                                1
                            } else {
                                2
                            },
                        ),
                        _ => unreachable!(),
                    };
                    assert_eq!(reads, expected_reads);
                    let after = match book.entries.get(&key) {
                        None => 0,
                        Some(e) => {
                            assert_eq!(e.expires, issued.saturating_add(life));
                            if e.used {
                                2
                            } else {
                                1
                            }
                        }
                    };
                    checked += 1;
                    all.push(format!(
                        "  ⟨{issued},{life},{a},{b},{mode},{stage},{valid},.{out},{after}⟩"
                    ));
                }
            }
        }
    }
    eprintln!(
        "Checked {checked} answer paths, emitting {} cases.",
        all.len()
    );
    println!("import HoldSamples\n\nnamespace Ghost.HoldCheck\n\ndef observed : List Case := [");
    println!("{}]\n\nend Ghost.HoldCheck", all.join(",\n"));
}
