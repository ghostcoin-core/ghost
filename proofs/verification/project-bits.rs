// Loaded only in the two isolated evaluator test builds.
use super::*;
use crate::layers::circuit::{BITS, Circuit};
use crate::layers::tables::{Table, TableAir, table_airs_within, table_traces};
use crate::layers::{EF, LayerShape};
use p3_lookup::InteractionSymbolicBuilder;

fn fixed(i: usize) -> Expr {
    var(BaseEntry::Preprocessed { offset: 0 }, i)
}

fn check_messages(builder: &InteractionSymbolicBuilder<F>) -> String {
    // Each base message consists of an identifier, a value, and seven zeroes.
    let messages = builder.global_interactions();
    assert_eq!(messages.len(), BITS + 1);
    assert!(builder.local_interactions().is_empty());
    assert!(builder.exclusive_interactions().is_empty());
    assert!(builder.indexed_reads().is_empty());
    assert!(builder.indexed_tables().is_empty());
    for (index, message) in messages.iter().enumerate() {
        assert_eq!(message.bus_name, "wire");
        assert_eq!(message.fields.len(), 9);
        assert!(same(&message.fields[0], &fixed(index)));
        assert!(message.fields[2..].iter().all(|v| same(v, &num(0))));
        assert_eq!(message.count_weight, 1);
        if index == 0 {
            assert!(same(&message.count, &fixed(63)));
        } else {
            assert!(same(&message.count, &fixed(BITS + index)));
            assert!(same(&message.fields[1], &col(index - 1)));
        }
    }
    lean(&messages[0].fields[1])
}

fn check_rows() {
    // Build the circuit and both matrices at each requested output length.
    let cases = [
        0,
        1,
        2,
        3,
        (1 << 27) - 1,
        1 << 27,
        (1 << 30) - 1,
        1 << 30,
        F::ORDER_U32 - 2,
        F::ORDER_U32 - 1,
    ];
    let mut c = Circuit::new();
    for n in 0..=BITS {
        for v in cases {
            let x = c.hint(F::from_u32(v).into());
            let wires = c.bits_low(x, n);
            assert_eq!(wires.len(), n);
            let combined = c.from_bits(&wires);
            assert_eq!(c.value(combined), EF::from(F::from_u32(v % (1 << n))));
            for (i, w) in wires.iter().enumerate() {
                assert_eq!(c.base_value(*w).as_canonical_u32(), (v >> i) & 1);
            }
        }
    }
    assert!(c.failure().is_none());
    let tables = table_airs_within(&c, &LayerShape::WIDE.fri(), 16).unwrap();
    let bits = tables
        .into_iter()
        .find(|t| t.table() == Table::Bits)
        .unwrap();
    let prep = bits.preprocessed_trace().unwrap();
    let main = table_traces(&c, &[bits]).pop().unwrap();
    assert_eq!((prep.width, main.width), (64, 32));
    assert_eq!(c.bits_rows().len(), (BITS + 1) * cases.len());
    let rows = c.bits_rows().len();
    assert!(prep.values.len() > rows * 64);
    for (r, row) in c.bits_rows().iter().enumerate() {
        let p = &prep.values[r * 64..(r + 1) * 64];
        let m = &main.values[r * 32..(r + 1) * 32];
        let v = cases[r % cases.len()];
        assert_eq!(c.base_value(row.x).as_canonical_u32(), v);
        assert_eq!(p[0], F::from_u32(row.x.0));
        assert_eq!(p[63], F::ONE);
        for i in 0..BITS {
            assert_eq!(m[i].as_canonical_u32(), (v >> i) & 1);
            assert_eq!(row.bits[i].is_some(), i < r / cases.len());
            assert_eq!(p[32 + i], F::from_bool(row.bits[i].is_some()));
            if let Some(w) = row.bits[i] {
                assert_eq!(p[1 + i], F::from_u32(w.0));
                assert_eq!(c.base_value(w), m[i]);
            }
        }
        assert_eq!(m[31], m[27] * m[28] * m[29]);
    }
    assert!(prep.values[rows * 64..].iter().all(|f| *f == F::ZERO));
    assert!(main.values[rows * 32..].iter().all(|f| *f == F::ZERO));
}

#[test]
fn bit_equations() {
    assert_eq!((BITS, F::ORDER_U32), (31, 2013265921));
    let air = TableAir::shape(Table::Bits, 0, 1, 512);
    let layout = AirLayout::from_air(&air);
    assert_eq!((layout.main_width, layout.preprocessed_width), (32, 64));
    let builder = InteractionSymbolicBuilder::<F>::from_air(&air, layout);
    assert!(builder.extension_constraints().is_empty());
    let rows = builder.base_constraints();
    assert_eq!(rows.len(), 33);
    for (i, row) in rows[..BITS].iter().enumerate() {
        assert!(same(row, &(col(i) * (col(i) - num(1)))));
    }
    let Expr::Sub { x, y, .. } = &rows[BITS] else {
        panic!("expected the helper equality")
    };
    assert!(same(x, &col(BITS)));
    let text = format!(
        "-- Generated from the recursive bit evaluator in both proof libraries.\n\
         import FieldLaw\n\nnamespace Ghost.Bits\n\n\
         def product (v : Nat → Nat) := {}\n\
         def guardValue (v : Nat → Nat) := {}\n\
         def reconstruction (v : Nat → Nat) := {}\n\n\
         def assertions (v : Nat → Nat) :=\n  \
         (∀ i < 31, (v i * (v i + modulus - 1)) % modulus = 0) ∧\n  \
         v 31 % modulus = product v % modulus ∧ guardValue v % modulus = 0\n\n\
         end Ghost.Bits\n",
        lean(y),
        lean(&rows[32]),
        check_messages(&builder)
    );
    check_rows();
    let output = std::path::PathBuf::from(std::env::var_os("GHOST_PROJECTION").unwrap());
    std::fs::write(output.with_file_name("BitEquations.lean"), text).unwrap();
}
