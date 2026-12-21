// Loaded only in the isolated evaluator copies.
use super::*;
use crate::layers::bundle::{
    BINDING_ELEMS, LAYER_PUBLICS, NativeDigest, absorb_child, active_bits, layer_publics,
    layer_wires, native_running_digest, select_digest, sum,
};
use crate::layers::circuit::{ArithRow, Circuit, Wire};
use crate::layers::pcs::DIGEST;
use crate::layers::{BATCHES_PER_ROOT, EF, REVEALS_PER_BATCH, START_DIGEST};

fn same(row: &ArithRow, a: Wire, b: Wire, c: Wire) -> Wire {
    assert_eq!((row.a, row.b, row.c), (a, b, c));
    row.out
}

pub(super) fn inspect(cap: usize, count: usize) -> (u32, usize) {
    let mut c = Circuit::new();
    let zero = c.zero();
    let one = c.one();
    let neg = c.constant(-EF::ONE);
    let bits = active_bits(&mut c, cap, count);
    let total = sum(&mut c, &bits);
    assert_eq!(bits.len(), cap);
    let mut rows = c.arith_rows().iter();
    let mut mask = 0;
    for (i, &bit) in bits.iter().enumerate() {
        let b1 = same(rows.next().unwrap(), bit, one, neg);
        let p = same(rows.next().unwrap(), bit, b1, zero);
        assert_eq!(same(rows.next().unwrap(), p, one, zero), zero);
        if i > 0 {
            let off = same(rows.next().unwrap(), bits[i - 1], neg, one);
            let q = same(rows.next().unwrap(), bit, off, zero);
            assert_eq!(same(rows.next().unwrap(), q, one, zero), zero);
        }
        assert_eq!(c.value(bit), EF::from_bool(i < count));
        mask = 2 * mask + c.base_value(bit).as_canonical_u32();
    }
    let mut acc = zero;
    for &bit in &bits {
        acc = same(rows.next().unwrap(), acc, one, bit);
    }
    assert_eq!(acc, total);
    assert_eq!(c.value(total), EF::from_usize(count));
    assert!(rows.next().is_none() && c.failure().is_none());
    (mask, c.arith_rows().len())
}

fn contents(i: usize) -> Vec<F> {
    (0..37).map(|j| F::from_usize(1 + i * 37 + j)).collect()
}

// Reconstruct the fold with real child absorption, wire selection and
// public ports. Inactive inputs are deliberately different from the last.
fn batch(start: NativeDigest, offset: usize, count: usize) -> NativeDigest {
    let values: Vec<_> = (offset..offset + REVEALS_PER_BATCH).map(contents).collect();
    let end = native_running_digest(&start, &values[..count]);
    let binding = core::array::from_fn(|i| F::from_usize(i + 17));
    let public = layer_publics(&binding, &start, &end, count);
    let mut c = Circuit::new();
    let p = layer_wires(&mut c, &public);
    assert_eq!(p.binding.map(|w| c.base_value(w)), binding);
    assert_eq!(p.start.map(|w| c.base_value(w)), start);
    assert_eq!(p.end.map(|w| c.base_value(w)), end);
    assert_eq!(c.value(p.count), EF::from_usize(count));
    let bits = active_bits(&mut c, REVEALS_PER_BATCH, count);
    let mut d = p.start;
    for (v, bit) in values.iter().zip(bits) {
        let wires: Vec<_> = v.iter().map(|&x| c.hint_base(x)).collect();
        let next = absorb_child(&mut c, &d, &wires);
        d = select_digest(&mut c, bit, &next, &d);
    }
    assert_eq!(d.map(|w| c.value(w)), end.map(EF::from));
    assert!(c.failure().is_none());
    end
}

#[test]
fn layer_equations() {
    assert_eq!(START_DIGEST, [0; DIGEST]);
    let mut text =
        String::from("-- Projected from the recursive layer builder.\nnamespace Ghost.Layers\n\n");
    for (name, n) in [
        ("batchSlots", REVEALS_PER_BATCH),
        ("rootSlots", BATCHES_PER_ROOT),
        ("bindingSize", BINDING_ELEMS),
        ("digestSize", DIGEST),
        ("publicSize", LAYER_PUBLICS),
        ("characteristic", F::ORDER_U32 as usize),
    ] {
        writeln!(text, "def {name} : Nat := {n}").unwrap();
    }
    text.push_str("\ndef schedules : List (Nat × Nat × Nat × Nat) := [\n");
    for cap in [1, REVEALS_PER_BATCH, BATCHES_PER_ROOT] {
        for count in 0..=cap {
            let (mask, rows) = inspect(cap, count);
            writeln!(text, "  ({cap}, {count}, {mask}, {rows}),").unwrap();
        }
    }
    text.truncate(text.len() - 2);
    text.push_str("]\n\nend Ghost.Layers\n");
    let start = [F::ZERO; DIGEST];
    let mut before = start;
    let inputs: Vec<_> = (0..REVEALS_PER_BATCH * BATCHES_PER_ROOT)
        .map(contents)
        .collect();
    let mut expected = start;
    for offset in (0..inputs.len()).step_by(REVEALS_PER_BATCH) {
        for count in 0..=REVEALS_PER_BATCH {
            if count > 0 {
                expected =
                    native_running_digest(&expected, &inputs[offset + count - 1..offset + count]);
            }
            assert_eq!(batch(before, offset, count), expected);
        }
        before = expected;
    }
    assert_eq!(before, native_running_digest(&start, &inputs));
    let path =
        std::path::PathBuf::from(std::env::var_os("GHOST_PROJECTION").expect("output filename"));
    std::fs::write(path.with_file_name("LayerEquations.lean"), text).unwrap();
}
