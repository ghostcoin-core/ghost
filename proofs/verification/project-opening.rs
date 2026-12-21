// Read the real statement evaluator. This module is attached to amount_check
// in a disposable copy of each library so it can inspect private schedules.
use super::*;
use crate::air::{BITS, CARRY, DIR, StatementAir, Target, first_row, last_row, out, pre};
use crate::air::{
    ORD_HIGH_BORROW, ORD_HIGH_DIFF, ORD_LOW_BORROW, ORD_LOW_DIFF, ORD_MARKER, ORD_ZERO_NEXT,
};
use crate::ffi::{
    CHAIN_PARAMS_BYTES, COIN_REVEAL_V2_BYTES, chain_params_from_bytes, coin_reveal_v2_from_bytes,
};
use crate::hash::*;
use crate::schedule::{Seg, Src};
use crate::{DataPurpose, DataReveal, HoldContext, ProofError, coin_reveal_v2_public_values};
use core::borrow::Borrow;
use p3_keccak_air::{KeccakCols, NUM_KECCAK_COLS, NUM_ROUNDS};

// The node's Rust data and holding adapters, with checked source identity.
include!("adapter.rs");

fn periodic(i: usize) -> Expr {
    var(BaseEntry::Periodic, i)
}

fn public(i: usize) -> Expr {
    var(BaseEntry::Public, i)
}

fn next(i: usize) -> Expr {
    var(BaseEntry::Main { offset: 1 }, i)
}

fn next_byte(i: usize) -> Expr {
    (0..8)
        .rev()
        .fold(num(0), |x, k| x.clone() + x + next(BITS + 8 * i + k))
}

fn pair(low: Expr, high: Expr) -> Expr {
    low + high * num(256)
}

fn octets(at: usize, j: usize, read: fn(usize) -> Expr) -> Expr {
    pair(read(at + 2 * j), read(at + 2 * j + 1))
}

struct Checks<'a> {
    air: &'a StatementAir,
    assertions: Vec<Expr>,
    columns: &'a KeccakCols<usize>,
}

impl Checks<'_> {
    fn require(&self, expected: Expr) {
        assert!(
            self.assertions.iter().any(|x| same(x, &expected)),
            "missing verifier assertion {expected:?}"
        );
    }

    fn active(&self, sel: usize, row: usize) -> bool {
        assert_eq!(self.air.periodic[sel].len(), self.air.height());
        self.air.periodic[sel][row] == F::ONE
    }

    fn flag(&self, table: &[(usize, usize)], row: usize, offset: usize) -> Expr {
        let sels: Vec<_> = table
            .iter()
            .filter(|&&(sel, at)| at == offset && self.active(sel, row))
            .collect();
        assert_eq!(
            sels.len(),
            1,
            "expected one selector at row {row}, offset {offset}"
        );
        periodic(sels[0].0)
    }

    // Check both complete borrow chains in the evaluator, on the row
    // before the indexed leaf. They use opposite sides of the marker.
    fn ordering(&self, text: &mut String) {
        let (at, perm, spec) = self.air.ordering.unwrap();
        assert!(self.active(at, last_row(perm)));
        let sel = periodic(at);
        let marker = |i| byte(ORD_MARKER / 8 + i);
        let flag = col(BITS + ORD_ZERO_NEXT);
        for j in 0..16 {
            let limb = octets(ORD_MARKER / 8, j, byte);
            self.require(sel.clone() * (col(out(self.columns, j)) - limb));
        }
        for high in [false, true] {
            let (d, borrow) = if high {
                (ORD_HIGH_DIFF, ORD_HIGH_BORROW)
            } else {
                (ORD_LOW_DIFF, ORD_LOW_BORROW)
            };
            for i in 0..32 {
                let (a, b) = if high {
                    (marker(i), next_byte(spec.next_at + i))
                } else {
                    (next_byte(spec.value_at + i), marker(i))
                };
                let from = if i == 31 {
                    num(0)
                } else {
                    col(BITS + borrow + i + 1)
                };
                let term = a - b - from + num(256) * col(BITS + borrow + i);
                self.require(sel.clone() * (term - byte(d / 8 + i)));
            }
        }
        self.require(sel.clone() * (num(1) - col(BITS + ORD_LOW_BORROW)));
        let sum = (0..32).fold(num(0), |acc, i| acc + next_byte(spec.next_at + i));
        self.require(sel.clone() * flag.clone() * sum);
        self.require(sel * (num(1) - flag) * (num(1) - col(BITS + ORD_HIGH_BORROW)));
        for (key, value) in [
            ("intervalRow", last_row(perm)),
            ("markerByte", ORD_MARKER / 8),
            ("lowDifference", ORD_LOW_DIFF / 8),
            ("highDifference", ORD_HIGH_DIFF / 8),
            ("lowBorrow", BITS + ORD_LOW_BORROW),
            ("highBorrow", BITS + ORD_HIGH_BORROW),
            ("zeroNext", BITS + ORD_ZERO_NEXT),
            ("lowValue", spec.value_at),
            ("highValue", spec.next_at),
        ] {
            writeln!(text, "def {key} : Nat := {value}").unwrap();
        }
    }

    // Every byte and selector, including the final salt bytes on the
    // second permutation of the input fingerprint.
    fn sources(&self) {
        let air = self.air;
        assert_eq!((BITS, CARRY, RATE_BYTES, NUM_ROUNDS), (2633, 3722, 136, 24));
        assert_eq!(F::ORDER_U32, 2013265921);
        for k in (BITS..DIR).chain([DIR]) {
            self.require(col(k) * (col(k) - num(1)));
        }
        for i in 0..RATE_BYTES {
            self.require(periodic(air.const_sel + i) * byte(i) - periodic(air.const_val + i));
        }
        let initial = Expr::Leaf(BaseLeaf::IsFirstRow);
        for &(at, value) in &air.schedule.public_consts {
            self.require(initial.clone() * (public(at) - num(value.into())));
        }
        for i in 0..air.schedule.carried {
            self.require(Expr::Leaf(BaseLeaf::IsTransition) * (next(CARRY + i) - col(CARRY + i)));
        }
        for (p, perm) in air.perms.iter().enumerate() {
            let row = first_row(p);
            let checks: Vec<_> = air
                .checks
                .iter()
                .filter(|x| self.active(x.selector, row))
                .collect();
            for (i, src) in perm.bytes.iter().enumerate() {
                let value = match *src {
                    Src::Const(c) => {
                        assert!(self.active(air.const_sel + i, row));
                        assert_eq!(air.periodic[air.const_val + i][row], F::from_u8(c));
                        continue;
                    }
                    Src::Carried(c) => col(CARRY + c),
                    Src::Gated { col: c, gate } => col(CARRY + gate) * col(CARRY + c),
                    Src::Public(k) => public(k),
                    Src::Free | Src::Prev(_) | Src::Node(_) => continue,
                };
                let [check] = &checks[..] else {
                    panic!("missing selector at row {row}")
                };
                assert!(check.bytes.iter().any(|&(j, target)| j == i
                    && match target {
                        Target::Carried(c) => src == &Src::Carried(c),
                        Target::Public(k) => src == &Src::Public(k),
                        Target::Gated { col, gate } => src == &(Src::Gated { col, gate }),
                    }));
                self.require(periodic(check.selector) * (byte(i) - value));
            }
            if let Some(at) = perm.output {
                let sel = self.flag(&air.outputs, last_row(p), at);
                for j in 0..16 {
                    self.require(sel.clone() * (col(out(self.columns, j)) - octets(at, j, public)));
                }
            }
            if let Some(at) = perm.prev_at {
                let sel = self.flag(&air.links, last_row(p - 1), at);
                for j in 0..16 {
                    self.require(
                        sel.clone() * (col(out(self.columns, j)) - octets(at, j, next_byte)),
                    );
                }
            }
            if let Some(at) = perm.node_at {
                let sel = self.flag(&air.nodes, last_row(p - 1), at);
                for j in 0..16 {
                    let l = octets(at, j, next_byte);
                    let r = octets(at + 32, j, next_byte);
                    let child = l.clone() + next(DIR) * (r - l);
                    self.require(sel.clone() * (col(out(self.columns, j)) - child));
                }
            }
            if perm.first {
                assert!(self.active(air.first, row));
            } else {
                assert!(self.active(air.cont, last_row(p - 1)));
            }
        }
        for j in 0..100 {
            let input = col(pre(self.columns, j));
            let value = if j < RATE_BYTES / 2 {
                input - octets(0, j, byte)
            } else {
                input
            };
            self.require(periodic(air.first) * value);
            let prior = col(out(self.columns, j));
            let cont = periodic(air.cont);
            let source = if j < RATE_BYTES / 2 {
                self.require(cont.clone() * (prior - octets(0, j, byte)));
                (0..16).rev().fold(num(0), |acc, z| {
                    let bit = BITS + 16 * j + z;
                    let both = col(bit) * next(bit);
                    (acc.clone() + acc) + col(bit) + next(bit) - (both.clone() + both)
                })
            } else {
                prior
            };
            self.require(cont * (next(pre(self.columns, j)) - source));
        }
    }
}

// Require the source of every byte in both the named segment and the
// expanded permutation. Check the entire tagged message and its framing.
fn block(air: &StatementAir, h: usize, tag: &str, fields: &[Seg], dest: Option<usize>) {
    block_output(air, h, tag, fields, dest, None);
}

fn block_output(
    air: &StatementAir,
    h: usize,
    tag: &str,
    fields: &[Seg],
    dest: Option<usize>,
    carried: Option<crate::schedule::CarriedOutput>,
) {
    let s = &air.schedule;
    let expected = [vec![Seg::Const(tag_bytes(tag))], fields.to_vec()].concat();
    assert_eq!(s.hashes[h].segs, expected, "hash {h}");
    assert_eq!(s.hashes[h].output, dest);
    assert_eq!(s.hashes[h].carried_output, carried);
    let mut all = Vec::new();
    let mut prev = None;
    let mut node = None;
    for part in expected {
        let at = all.len();
        match part {
            Seg::Const(v) => all.extend(v.into_iter().map(Src::Const)),
            Seg::Free(n) => all.extend(vec![Src::Free; n]),
            Seg::Carried { col, len } => all.extend((col..col + len).map(Src::Carried)),
            Seg::Gated { col, len, gate } => {
                all.extend((col..col + len).map(|col| Src::Gated { col, gate }))
            }
            Seg::Public { offset, len } => all.extend((offset..offset + len).map(Src::Public)),
            Seg::Amount { .. } => {
                all.extend(vec![Src::Const(0); 20]);
                all.extend(vec![Src::Free; 12]);
            }
            Seg::Prev => {
                prev = Some(at);
                all.extend((0..32).map(Src::Prev));
            }
            Seg::Node => {
                node = Some(at);
                all.extend((0..64).map(Src::Node));
            }
        }
    }
    let len = all.len();
    all.resize((len / RATE_BYTES + 1) * RATE_BYTES, Src::Const(0));
    all[len] = Src::Const(1);
    *all.last_mut().unwrap() = Src::Const(if len + 1 == all.len() { 129 } else { 128 });
    let start = s.first_perm(h);
    let stop = if h + 1 == s.hashes.len() {
        air.perms.len()
    } else {
        s.first_perm(h + 1)
    };
    assert_eq!(stop - start, all.len() / RATE_BYTES);
    for (i, bytes) in all.chunks_exact(RATE_BYTES).enumerate() {
        let p = &air.perms[start + i];
        assert_eq!(p.first, i == 0);
        assert_eq!(p.bytes, bytes);
        assert_eq!(p.prev_at, prev.take());
        assert_eq!(p.node_at, node.take());
        assert_eq!(p.output, (start + i + 1 == stop).then_some(dest).flatten());
        assert_eq!(p.carried_output, (start + i + 1 == stop).then_some(carried).flatten());
    }
}

fn tree(air: &StatementAir, start: usize, depth: usize, tag: &str, dest: usize) {
    for i in 0..depth {
        block(
            air,
            start + i,
            tag,
            &[Seg::Const(vec![i as u8]), Seg::Node],
            (i + 1 == depth).then_some(dest),
        );
    }
}

// Extract the common route to the marker. In S3 the digest is private
// and drives the low-leaf ordering check instead of a public output.
fn route(text: &mut String, name: &str, a: &StatementAir, binding: Binding) {
    use Seg::*;
    let s = &a.schedule;
    let coin = binding == Binding::CoinRevealV2;
    let hold = binding == Binding::Hold;
    let off = |key| binding.offset(key);
    let f = if coin { 2 } else { 0 };
    let m = f + 2 + TREE_DEPTH;
    let typ = if coin { COIN_V2 } else { DATA_V2 };
    let fp = if coin {
        TAG_COIN_FINGERPRINT_V2
    } else {
        TAG_DATA_FINGERPRINT_V2
    };
    let marker = if coin {
        TAG_COIN_MARKER_V2
    } else {
        TAG_DATA_MARKER_V2
    };
    let commit = if coin {
        TAG_COIN_COMMITMENT
    } else {
        TAG_DATA_COMMITMENT
    };
    let tag = if coin {
        TAG_COIN_TREE_NODE
    } else {
        TAG_DATA_TREE_NODE
    };
    assert_eq!((TREE_DEPTH, SALT_BYTES), (32, 16));
    let carried = [
        Carried { col: 0, len: 32 },
        Carried { col: 32, len: 32 },
        Carried { col: 64, len: 16 },
    ];
    let mut opening = vec![Free(32)];
    opening.extend_from_slice(&carried);
    opening.push(Const(typ.to_vec()));
    if coin {
        opening.extend([
            Const(vec![0; 32]),
            Gated {
                col: 103,
                len: 32,
                gate: 102,
            },
        ]);
        block(
            a,
            f + 1,
            commit,
            &[Const(typ.to_vec()), Prev, Amount { col: 80 }],
            None,
        );
    } else {
        opening.push(Public {
            offset: off("cf"),
            len: 32,
        });
        opening.push(if hold {
            Free(32)
        } else {
            Public {
                offset: off("rule"),
                len: 32,
            }
        });
        block(
            a,
            f + 1,
            commit,
            &[Const(typ.to_vec()), Const(DATA_RESERVE_WORD.to_vec()), Prev],
            None,
        );
    }
    block(a, f, fp, &opening, None);
    tree(a, f + 2, TREE_DEPTH, tag, off("root"));
    let marker_dest = (!hold).then(|| off("marker"));
    block(a, m, marker, &carried, marker_dest);
    let last = if coin {
        assert_eq!(s.seg_offset(f + 1, 3), 59);
        let rest = &[
            Free(32),
            Free(32),
            Free(32),
            Free(16),
            Const(typ.to_vec()),
            Const(vec![0; 32]),
            Free(32),
        ];
        block(a, m + 1, fp, rest, None);
        block(
            a,
            m + 2,
            commit,
            &[Const(typ.to_vec()), Prev, Amount { col: 86 }],
            Some(off("remainder")),
        );
        assert_eq!(s.seg_offset(m + 2, 3), 59);
        assert_eq!(
            (
                first_row(s.first_perm(f + 1)),
                first_row(s.first_perm(m + 2))
            ),
            (120, 984)
        );
        assert_eq!(tag_bytes(fp).len(), s.seg_offset(m + 1, 1));
        m + 3
    } else if hold {
        assert_eq!(MARKER_SET_DEPTH, 40);
        block(
            a,
            m + 1,
            TAG_DATA_MARKER_SET_LEAF,
            &[Free(32), Free(32), Free(5)],
            None,
        );
        tree(
            a,
            m + 2,
            40,
            TAG_DATA_MARKER_SET_NODE,
            off("marker_set_root"),
        );
        let (sel, perm, ord) = a.ordering.expect("holding must check the marker interval");
        assert_eq!((ord.marker, perm), (m, s.first_perm(m)));
        assert_eq!(
            (ord.value_at, ord.next_at),
            (s.seg_offset(m + 1, 1), s.seg_offset(m + 1, 2))
        );
        assert_eq!(a.periodic[sel][last_row(perm)], F::ONE);
        m + 42
    } else {
        m + 1
    };
    assert_eq!(last + 1, s.hashes.len());
    let fields = binding.fields_len();
    assert_eq!(a.num_public_values(), fields + 32);
    block(
        a,
        last,
        binding.tag(),
        &[Public {
            offset: 0,
            len: fields,
        }],
        Some(fields),
    );
    let row = |h| first_row(s.first_perm(h));
    writeln!(
        text,
        "\ndef {name}BindingTag : List Nat := {:?}",
        tag_bytes(binding.tag())
    )
    .unwrap();
    writeln!(text, "def {name}BindingRow : Nat := {}", row(last)).unwrap();
    writeln!(text, "def {name}BindingLength : Nat := {fields}").unwrap();
    writeln!(
        text,
        "def {name}BindingEnd : Nat := {}",
        last_row(a.perms.len() - 1)
    )
    .unwrap();
    if !coin {
        assert_eq!(s.seg_offset(f, 6), s.seg_offset(f, 1) + 114);
        assert_eq!(s.seg_offset(f, 7), s.seg_offset(f, 1) + 146);
        writeln!(text, "def {name}Content : Nat := {}", off("cf")).unwrap();
        if !hold {
            writeln!(text, "def dataRule : Nat := {}", off("rule")).unwrap();
        }
    }
    let marker_output = marker_dest.map_or_else(|| "none".into(), |x| format!("some {x}"));
    writeln!(text, "\ndef {name} : Plan where").unwrap();
    writeln!(
        text,
        "  height := {}\n  width := {}\n  publicSize := {}",
        a.height(),
        a.width(),
        a.num_public_values()
    )
    .unwrap();
    writeln!(
        text,
        "  fingerprintRow := {}\n  fingerprintStart := {}",
        row(f),
        s.seg_offset(f, 1)
    )
    .unwrap();
    writeln!(
        text,
        "  commitmentRow := {}\n  markerRow := {}\n  markerStart := {}",
        row(f + 1),
        row(m),
        s.seg_offset(m, 1)
    )
    .unwrap();
    writeln!(
        text,
        "  markerOutput := {marker_output}\n  rootOutput := {}",
        off("root")
    )
    .unwrap();
    writeln!(
        text,
        "  markerTag := {:?}\n  typeTag := {:?}",
        tag_bytes(marker),
        typ
    )
    .unwrap();
    writeln!(
        text,
        "  fingerprintTag := {:?}\n  commitmentTag := {:?}",
        tag_bytes(fp),
        tag_bytes(commit)
    )
    .unwrap();
    writeln!(
        text,
        "  treeTag := {:?}\n  treeRow := {}",
        tag_bytes(tag),
        row(f + 2)
    )
    .unwrap();
    assert_eq!(row(f + 1), row(f) + 2 * NUM_ROUNDS);
    assert_eq!(row(f + 2), row(f + 1) + NUM_ROUNDS);
    assert_eq!(row(m), row(f + 2) + TREE_DEPTH * NUM_ROUNDS);
    if coin {
        writeln!(text, "\ndef changeFingerprint : Nat := {}", row(m + 1)).unwrap();
        writeln!(text, "def changeCommitment : Nat := {}", row(m + 2)).unwrap();
        writeln!(text, "def changeOutput : Nat := {}", off("remainder")).unwrap();
    }
    if hold {
        writeln!(text, "\ndef absenceRow : Nat := {}", row(m + 1)).unwrap();
        writeln!(
            text,
            "def absenceTag : List Nat := {:?}",
            tag_bytes(TAG_DATA_MARKER_SET_LEAF)
        )
        .unwrap();
        writeln!(
            text,
            "def intervalNodeTag : List Nat := {:?}",
            tag_bytes(TAG_DATA_MARKER_SET_NODE)
        )
        .unwrap();
        writeln!(
            text,
            "def absenceOutput : Nat := {}",
            off("marker_set_root")
        )
        .unwrap();
    }
}

// Probe the real byte decoders and each verifier binding writer. The
// digest at the end of the public values is checked separately.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    Parameter(usize),
    Argument(usize),
    Constant(u8),
}

fn observe(binding: Binding, params: &[u8; CHAIN_PARAMS_BYTES], input: &[u8]) -> Vec<u8> {
    let p = chain_params_from_bytes(params);
    let values = match binding {
        Binding::CoinRevealV2 => {
            let tx = coin_reveal_v2_from_bytes(input.try_into().unwrap());
            coin_reveal_v2_public_values(&p, &tx)
        }
        Binding::DataReveal => {
            let tx = data_reveal_from_bytes(input.try_into().unwrap()).unwrap();
            crate::data::observed(&p, &tx)
        }
        Binding::Hold => {
            let ctx = hold_context_from_bytes(input.try_into().unwrap());
            crate::hold::observed(&p, &ctx).unwrap()
        }
        _ => unreachable!(),
    };
    let (fields, digest) = values.split_at(binding.fields_len());
    assert_eq!(digest, crate::binding::digest(binding, fields));
    fields.to_vec()
}

fn ports(text: &mut String, name: &str, binding: Binding) {
    use Origin::*;
    let mut params = [0; CHAIN_PARAMS_BYTES];
    let mut input = match binding {
        Binding::CoinRevealV2 => vec![0; COIN_REVEAL_V2_BYTES],
        Binding::DataReveal => vec![0; DATA_REVEAL_BYTES],
        Binding::Hold => vec![0; HOLD_CONTEXT_BYTES],
        _ => unreachable!(),
    };
    let skip = match binding {
        Binding::DataReveal => {
            input[0] = DataPurpose::Reveal.code();
            assert_eq!((input[0], DataPurpose::Revoke.code()), (2, 3));
            1
        }
        Binding::Hold => {
            input[..2].copy_from_slice(&DATA_V2);
            2
        }
        _ => 0,
    };
    let base = observe(binding, &params, &input);
    let mut map: Vec<_> = base.iter().copied().map(Constant).collect();
    for index in 0..(params.len() + input.len()) {
        let n = params.len();
        let idx = index.saturating_sub(n);
        let from = if index < n {
            Parameter(index)
        } else {
            Argument(idx)
        };
        if index >= n && idx < skip && binding == Binding::Hold {
            // The two holding type bytes are checked against DATA_V2.
            continue;
        }
        let val = if binding == Binding::DataReveal && index == n {
            DataPurpose::Revoke.code()
        } else {
            0xa5
        };
        let old = if index < n {
            std::mem::replace(&mut params[index], val)
        } else {
            std::mem::replace(&mut input[idx], val)
        };
        let next = observe(binding, &params, &input);
        let changed: Vec<_> = (0..base.len()).filter(|&i| next[i] != base[i]).collect();
        assert_eq!(changed.len(), 1, "{name} {from:?} changed fields");
        let j = changed[0];
        assert_eq!((map[j], base[j], next[j]), (Constant(old), old, val));
        map[j] = from;
        if index < n {
            params[index] = old;
        } else {
            input[idx] = old;
        }
    }
    // Compare simultaneous nonzero fields too, including asymmetric
    // multibyte values, both purposes and every possible byte value.
    let params_len = params.len();
    for v in 0..=255u8 {
        for (i, x) in params.iter_mut().chain(input.iter_mut()).enumerate() {
            if i < params_len || i >= params_len + skip {
                *x = v.wrapping_add((i as u8).wrapping_mul(73));
            }
        }
        if binding == Binding::DataReveal {
            input[0] = if v & 1 == 0 {
                DataPurpose::Reveal.code()
            } else {
                DataPurpose::Revoke.code()
            };
        }
        let expected: Vec<_> = map
            .iter()
            .map(|from| match *from {
                Parameter(i) => params[i],
                Argument(i) => input[i],
                Constant(v) => v,
            })
            .collect();
        assert_eq!(
            observe(binding, &params, &input),
            expected,
            "{name} combined input {v}"
        );
    }
    // Emit consecutive runs as slices. No sampled field values enter Lean.
    writeln!(text, "\ndef {name}Port (i : Nat) : Port :=").unwrap();
    let mut start = 0;
    while start < map.len() {
        let run = |d| match map[start] {
            Parameter(at) => Parameter(at + d),
            Argument(at) => Argument(at + d),
            Constant(v) => Constant(v),
        };
        let mut stop = start + 1;
        while stop < map.len() && run(stop - start) == map[stop] {
            stop += 1;
        }
        let source = match map[start] {
            Parameter(at) => format!(".parameter ({at} + (i - {start}))"),
            Argument(at) => format!(".argument ({at} + (i - {start}))"),
            Constant(v) => format!(".constant {v}"),
        };
        writeln!(text, "  if i < {stop} then {source} else").unwrap();
        start = stop;
    }
    writeln!(text, "  .binding (i - {start})").unwrap();
}

mod samples {
    use super::*;
    include!("project-cases.rs");
}

// One step for each possible byte pair with either borrow in, followed by
// full big-endian vectors so that Lean also checks position and propagation.
fn record_subtractions(path: &std::path::Path) {
    use crate::air::subtract;
    for a in 0..=u8::MAX {
        for b in 0..=u8::MAX {
            for incoming in [0u8, 1] {
                let mut left = [0; 32];
                let mut right = [0; 32];
                left[30] = a;
                right[30] = b;
                right[31] = incoming;
                let (diff, flags) = subtract(&left, &right);
                let lhs = u16::from(a);
                let rhs = u16::from(b) + u16::from(incoming);
                assert_eq!(flags[31], incoming == 1);
                assert_eq!(flags[30], lhs < rhs);
                assert_eq!(u16::from(diff[30]) + rhs, lhs + 256 * u16::from(flags[30]));
            }
        }
    }

    let hex = |v: [u8; 32]| v.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let mut rows = String::from(
        "-- Generated with the statement witness builder.\nnamespace Ghost.Borrow\n\n\
         abbrev Sample := Nat × Nat × Nat × Nat\n",
    );
    let zero = [0u8; 32];
    let full = [u8::MAX; 32];
    let mut cases = vec![(zero, zero), (full, full), (zero, full), (full, zero)];
    for i in 0..32 {
        let mut unit = zero;
        unit[i] = 1;
        cases.push((zero, unit));
    }
    for i in [1, 7, 15, 31] {
        let a = core::array::from_fn(|j| if j < i { 0 } else { u8::MAX });
        let mut b = zero;
        b[i - 1] = 1;
        cases.extend([(a, b), (b, a)]);
    }
    for (id, (a, b)) in cases.into_iter().enumerate() {
        let (diff, flags) = subtract(&a, &b);
        let mask = flags
            .into_iter()
            .fold(0u32, |m, bit| 2 * m + u32::from(bit));
        writeln!(
            rows,
            "\ndef sample{id} : Sample :=\n  (0x{},\n   0x{},\n   0x{}, 0x{mask:08x})",
            hex(a),
            hex(b),
            hex(diff)
        )
        .unwrap();
    }
    rows.push_str("\nend Ghost.Borrow\n");
    std::fs::write(path, rows).unwrap();
}

#[test]
fn project_openings() {
    let cols: Vec<_> = (0..NUM_KECCAK_COLS).collect();
    let columns: &KeccakCols<usize> = cols.as_slice().borrow();
    let mut text = String::from(
        "-- Extracted from the expanded schedules and checked evaluator selectors.\n\
        namespace Ghost.Opening\n\n\
        structure Plan where\n  height : Nat\n  width : Nat\n  publicSize : Nat\n\
        \x20 fingerprintRow : Nat\n  fingerprintStart : Nat\n  commitmentRow : Nat\n\
        \x20 markerRow : Nat\n  markerStart : Nat\n  markerOutput : Option Nat\n\
        \x20 rootOutput : Nat\n  markerTag : List Nat\n  typeTag : List Nat\n\
        \x20 fingerprintTag : List Nat\n  commitmentTag : List Nat\n  treeTag : List Nat\n  treeRow : Nat\n",
    );
    text.push_str("\ninductive Port where\n  | parameter (i : Nat)\n  | argument (i : Nat)\n  | constant (v : Nat)\n  | binding (i : Nat)\n  deriving DecidableEq\n");
    let digests: Vec<_> = (0..16).map(|j| out(columns, j)).collect();
    writeln!(text, "\ndef digestCols : List Nat := {digests:?}").unwrap();
    writeln!(
        text,
        "def carryBase : Nat := {CARRY}\ndef blockBase : Nat := {BITS}"
    )
    .unwrap();
    writeln!(
        text,
        "def blockBytes : Nat := {RATE_BYTES}\ndef rounds : Nat := {NUM_ROUNDS}"
    )
    .unwrap();
    writeln!(text, "def reserve : Nat := {DATA_RESERVE}").unwrap();
    writeln!(text, "def reserveWord : List Nat := {DATA_RESERVE_WORD:?}").unwrap();
    writeln!(text, "def directionColumn : Nat := {DIR}").unwrap();
    writeln!(text, "def treeDepth : Nat := {TREE_DEPTH}").unwrap();
    writeln!(text, "def intervalDepth : Nat := {MARKER_SET_DEPTH}").unwrap();
    for (statement, binding, name) in [
        (Statement::CoinRevealV2, Binding::CoinRevealV2, "coin"),
        (Statement::SaltedDataReveal, Binding::DataReveal, "data"),
        (Statement::SaltedHold, Binding::Hold, "hold"),
    ] {
        let air = statement.air();
        let checks = Checks {
            air: &air,
            assertions: get_symbolic_constraints(&air, AirLayout::from_air(&air)),
            columns,
        };
        checks.sources();
        route(&mut text, name, &air, binding);
        if binding == Binding::Hold {
            checks.ordering(&mut text);
        }
        ports(&mut text, name, binding);
    }
    text.push_str("\nend Ghost.Opening\n");
    let path =
        std::path::PathBuf::from(std::env::var_os("GHOST_PROJECTION").expect("output filename"));
    std::fs::write(&path, text).unwrap();
    samples::write(&path.with_file_name("SampleValues.lean"), columns);
    record_subtractions(&path.with_file_name("BorrowRows.lean"));
}
