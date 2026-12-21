// Included in temporary copies of each verifier, never in a node build.
use super::*;
use crate::layers::circuit::Circuit;
use crate::layers::tables::{Table, TableAir, table_airs_with_ml, table_traces};
use crate::layers::{LayerShape, coeffs};
use crate::mldsa::native::{GAMMA2, Q, use_hint};
use crate::mldsa::tables::{HINT_COEFFS, MlTable, observed_hint};
use p3_field::Field;
use p3_lookup::InteractionSymbolicBuilder;

const FIELDS: [(&str, usize, usize); 12] = [
    ("high", 0, 6),
    ("room", 6, 6),
    ("last", 12, 1),
    ("inv", 13, 1),
    ("shifted", 14, 18),
    ("slack", 32, 18),
    ("pos", 50, 1),
    ("distance", 51, 17),
    ("hint", 68, 1),
    ("wrap", 69, 1),
    ("result", 70, 6),
    ("remaining", 76, 6),
];

fn fixed(i: usize) -> Expr {
    var(BaseEntry::Preprocessed { offset: 0 }, i)
}

fn sum(cols: impl Iterator<Item = usize>) -> Expr {
    cols.enumerate()
        .fold(num(0), |acc, (i, x)| acc + col(x) * num(1 << i))
}

// Recognize weighted bit sums structurally before printing field expressions.
// Interpret subtraction and negation over integers, reducing the entire result.
fn term(e: &Expr, base: usize) -> String {
    for (name, offset, width) in FIELDS {
        if same(e, &sum(base + offset..base + offset + width)) {
            return format!("d.{name}");
        }
    }
    let t = |x| term(x, base);
    match e {
        Expr::Leaf(BaseLeaf::Constant(x)) => x.as_canonical_u32().to_string(),
        Expr::Add { x, y, .. } => format!("({} + {})", t(x), t(y)),
        Expr::Sub { x, y, .. } => format!("({} - {})", t(x), t(y)),
        Expr::Mul { x, y, .. } => format!("({} * {})", t(x), t(y)),
        Expr::Neg { x, .. } => format!("(-{})", t(x)),
        _ => panic!("unrecognized hint expression"),
    }
}

fn equations(builder: &InteractionSymbolicBuilder<F>) -> String {
    let messages = builder.global_interactions();
    assert_eq!(messages.len(), 2);
    assert!(builder.local_interactions().is_empty());
    assert!(builder.exclusive_interactions().is_empty());
    assert!(builder.indexed_tables().is_empty());
    assert!(builder.indexed_reads().is_empty());
    for (i, m) in messages.iter().enumerate() {
        assert_eq!(m.bus_name, "wire");
        assert_eq!(m.fields.len(), 9);
        assert_eq!(m.count_weight, 1);
        assert!(same(&m.fields[0], &fixed(i)));
        assert!(same(&m.count, &fixed(2)));
    }
    let out = &messages[1].fields;
    for limb in 0..3 {
        let bits = (16 * limb..16 * limb + 16).map(|i| 82 * (i / 6) + 70 + i % 6);
        assert!(same(&out[1 + limb], &sum(bits)));
    }
    let total = (0..8).fold(num(0), |acc, j| acc + col(82 * j + 68));
    assert!(same(&out[4], &total));
    assert!(out[5..].iter().all(|v| same(v, &num(0))));
    assert!(builder.extension_constraints().is_empty());
    let rows = builder.base_constraints();
    assert_eq!(rows.len(), 8 * 88);
    let mut source = format!(
        "-- Extracted by the hint evaluator test in both libraries.\n\
         import HintValues\n\nnamespace Ghost.Hint\n\n\
         def q : Int := {Q}\ndef half : Int := {GAMMA2}\n\n\
         def read (r : Row) : Values where\n"
    );
    for (name, offset, width) in FIELDS {
        if width == 1 {
            writeln!(source, "  {name} := r {offset}").unwrap();
        } else {
            writeln!(source, "  {name} := packed r {offset} {width}").unwrap();
        }
    }
    source.push_str(
        "\ndef bitCells (r : Row) := ∀ i < 82, i ≠ 13 → i ≠ 69 →\n  \
           (r i * (r i - 1)) % (modulus : Int) = 0\n\n\
         def resultBits (r : Row) : Row := fun i => r (82*(i/6)+70+i%6)\n\
         def limb (r : Row) (k : Nat) := packed (resultBits r) (16*k) 16\n\
         def bitCount (r : Row) : Nat → Int\n  \
           | 0 => 0\n  \
           | j+1 => bitCount r j + r (82*j+68)\n\n",
    );
    let mut first = String::new();
    for j in 0..8 {
        let base = j * 82;
        let row = &rows[88 * j..88 * (j + 1)];
        let mut block = format!(
            "def incoming (d : Values) : Int := {}\n\n\
             structure Enabled (d : Values) : Prop where\n",
            term(&messages[0].fields[j + 1], base)
        );
        for (k, i) in (0..82).filter(|i| *i != 13 && *i != 69).enumerate() {
            assert!(same(&row[k], &(col(base + i) * (col(base + i) - num(1)))));
        }
        let names = [
            "cap", "edge", "edgeInv", "centered", "sign", "carry", "adjusted", "limit",
        ];
        for (i, name) in names.iter().enumerate() {
            let mut e = &row[80 + i];
            if i != 1 && i != 5 {
                let Expr::Mul { x, y, .. } = e else {
                    panic!("expected an enabled hint assertion")
                };
                assert!(same(x, &fixed(2)));
                e = y;
            }
            writeln!(block, "  {name} : {} % (modulus : Int) = 0", term(e, base)).unwrap();
        }
        if j == 0 {
            first = block;
        } else {
            assert_eq!(block, first);
        }
    }
    source.push_str(&first);
    // Lean rechecks the inverse identity for each possible high part.
    source.push_str("\ndef auxiliaries : List Int := [\n  ");
    for i in 0..44 {
        let d = F::from_u32(i) - F::from_u32(44);
        write!(source, "{}, ", d.inverse().as_canonical_u32()).unwrap();
        if i % 6 == 5 {
            source.pop();
            source.push_str("\n  ");
        }
    }
    source.push_str("0]\n");
    source.push_str("\nend Ghost.Hint\n");
    source
}

fn values() {
    // Cover both hint values at every possible input of the witness builder,
    // including its upper interval past the first complete residue system.
    let top = Q - 1 + GAMMA2;
    for w in 0..=top {
        for h in [false, true] {
            assert_eq!(observed_hint(w, h), Some(use_hint(h, w)));
        }
    }
    assert_eq!(observed_hint(top + 1, false), None);
}

pub(super) fn evaluate(expression: &Expr, main: &[F], fixed: &[F]) -> F {
    let v = |e| evaluate(e, main, fixed);
    match expression {
        Expr::Leaf(BaseLeaf::Constant(c)) => *c,
        Expr::Leaf(BaseLeaf::Variable(x)) => match x.entry {
            BaseEntry::Main { offset: 0 } => main[x.index],
            BaseEntry::Preprocessed { offset: 0 } => fixed[x.index],
            _ => panic!("unexpected table cell"),
        },
        Expr::Add { x, y, .. } => v(x) + v(y),
        Expr::Sub { x, y, .. } => v(x) - v(y),
        Expr::Mul { x, y, .. } => v(x) * v(y),
        Expr::Neg { x, .. } => -v(x),
        _ => panic!("unexpected table expression"),
    }
}

fn traces(builder: &InteractionSymbolicBuilder<F>) {
    let mut c = Circuit::new();
    let mut expected = Vec::new();
    for high in 0..=44 {
        let v = high * (2 * GAMMA2);
        let xs = [
            v.saturating_sub(GAMMA2 - 1),
            v.saturating_sub(1),
            v,
            v + 1,
            v + 2,
            v + GAMMA2 - 1,
            v + GAMMA2,
            Q - 1,
        ];
        for mask in [0u8, 1, 85, 170, 255] {
            let wires = xs.map(|x| c.hint_base(F::from_u32(x)));
            let h = core::array::from_fn(|i| (mask >> i) & 1 == 1);
            let (limbs, count) = c.ml_hint(wires, h);
            let mut word = 0u64;
            for k in 0..8 {
                word |= u64::from(use_hint(h[k], xs[k])) << (6 * k);
            }
            for (k, w) in limbs.iter().enumerate() {
                assert_eq!(
                    c.base_value(*w).as_canonical_u32(),
                    (word >> (16 * k)) as u32 & 65535
                );
            }
            assert_eq!(c.base_value(count).as_canonical_u32(), mask.count_ones());
            expected.push((h, xs));
        }
    }
    assert!(c.failure().is_none());
    let air = table_airs_with_ml(&c, &LayerShape::WIDE.fri(), 16)
        .unwrap()
        .into_iter()
        .find(|a| a.table() == Table::Ml(MlTable::Hint))
        .unwrap();
    let p = air.preprocessed_trace().unwrap();
    let m = table_traces(&c, &[air]).pop().unwrap();
    assert_eq!((p.width, m.width), (3, 656));
    let rows = expected.len();
    assert_eq!(c.ml.hint.len(), rows);
    let constraints = builder.base_constraints();
    for (i, (h, xs)) in expected.iter().enumerate() {
        let record = c.ml.hint[i];
        let at = |e| {
            evaluate(
                e,
                &m.values[656 * i..656 * (i + 1)],
                &p.values[3 * i..3 * (i + 1)],
            )
        };
        for e in &constraints {
            assert_eq!(at(e), F::ZERO);
        }
        for (message, wire) in builder
            .global_interactions()
            .iter()
            .zip([record.packed, record.out])
        {
            let value = c.value(wire);
            assert_eq!(at(&message.count), F::ONE);
            assert_eq!(at(&message.fields[0]), F::from_u32(wire.0));
            for (field, coefficient) in message.fields[1..].iter().zip(coeffs(&value)) {
                assert_eq!(at(field), *coefficient);
            }
        }
        assert_eq!(
            p.values[3 * i..3 * i + 3],
            [
                F::from_u32(record.packed.0),
                F::from_u32(record.out.0),
                F::ONE
            ]
        );
        for k in 0..8 {
            let base = 656 * i + 82 * k;
            let r = &m.values[base..base + 82];
            let read = |start: usize, n: usize| {
                r[start..start + n].iter().rev().fold(0, |acc, x| {
                    assert!(*x == F::ZERO || *x == F::ONE);
                    2 * acc + x.as_canonical_u32()
                })
            };
            assert_eq!(read(68, 1), u32::from(h[k]));
            assert_eq!(read(0, 6) * (2 * GAMMA2) + read(14, 18), xs[k] + GAMMA2 - 1);
            assert_eq!(read(70, 6), use_hint(h[k], xs[k]));
        }
    }
    assert!(p.values.len() > rows * 3);
    assert!(p.values[rows * 3..].iter().all(|x| *x == F::ZERO));
    assert!(m.values[rows * 656..].iter().all(|x| *x == F::ZERO));
}

#[test]
fn hint_equations() {
    assert_eq!((HINT_COEFFS, F::ORDER_U32), (8, 2013265921));
    let air = TableAir::shape(Table::Ml(MlTable::Hint), 0, 1, 256);
    let layout = AirLayout::from_air(&air);
    assert_eq!((layout.main_width, layout.preprocessed_width), (656, 3));
    let builder = InteractionSymbolicBuilder::<F>::from_air(&air, layout);
    let source = equations(&builder);
    traces(&builder);
    values();
    let out = std::path::PathBuf::from(std::env::var_os("GHOST_PROJECTION").unwrap());
    std::fs::write(out.with_file_name("HintEquations.lean"), source).unwrap();
}
