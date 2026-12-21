// Test-only projection of content wires before message absorption.
use super::*;
use crate::layers::circuit::Circuit;
use crate::layers::{EF, coeffs};
use crate::mldsa::chunk::{Byte, Input, SlotWitness, message_inputs, observe_lane};
use crate::mldsa::{
    DESIGN_BATCHES_PER_ROOT, DESIGN_CHUNK, DESIGN_CHUNKS_PER_BATCH, TX_CONTEXT, TX_HASH_BYTES,
    native,
};

fn check_slot(seed: u8) {
    let mut w = SlotWitness::blank(TX_HASH_BYTES);
    let byte = |i: usize| seed.wrapping_add((i as u8).wrapping_mul(19));
    w.pk = core::array::from_fn(byte);
    w.key_id = native::key_identity(&w.pk);
    w.account = core::array::from_fn(|i| byte(i + 29));
    w.message = (0..TX_HASH_BYTES).map(|i| byte(i + 120)).collect();
    let mut c = Circuit::new();
    let content = w.content();
    let actual: Vec<_> = w
        .account
        .iter()
        .chain(&w.key_id)
        .chain(&w.message)
        .copied()
        .map(F::from_u8)
        .collect();
    assert_eq!(content, actual);
    let wires: Vec<_> = content.iter().map(|&x| c.hint_base(x)).collect();
    let (tr, parts) = message_inputs(&mut c, &w, &wires);
    assert!(c.failure().is_none());
    assert_eq!(tr.len(), 8);
    for i in 0..4 {
        let raw = u64::from_le_bytes(w.key_id[8 * i..8 * i + 8].try_into().unwrap());
        assert_eq!(c.value(tr[i]), crate::mldsa::tables::lane_ef(raw));
    }
    let mut cells = parts.into_iter();
    for wire in tr {
        assert!(matches!(cells.next(),Some(Input::Lane(w)) if w==wire));
    }
    for b in [0, TX_CONTEXT.len() as u8]
        .into_iter()
        .chain(TX_CONTEXT.iter().copied())
    {
        assert!(matches!(cells.next(),Some(Input::Byte(Byte::Const(v))) if v==b));
    }
    for &wire in &wires[52..] {
        assert!(matches!(cells.next(),Some(Input::Byte(Byte::Wire(v))) if v==wire));
    }
    assert!(cells.next().is_none());
}

fn check_pair(low: u8, high: u8, wired: usize) {
    let mut c = Circuit::new();
    let bytes: [Byte; 8] = core::array::from_fn(|i| {
        let v = if i % 2 == 0 { low } else { high };
        if wired & (1 << (i % 2)) != 0 {
            Byte::Wire(c.hint_base(F::from_u8(v)))
        } else {
            Byte::Const(v)
        }
    });
    let output = observe_lane(&mut c, &bytes);
    let x = c.value(output);
    let data = coeffs(&x);
    let want = F::from_u32(u32::from(low) + 256 * u32::from(high));
    assert_eq!(&data[..4], &[want; 4]);
    assert_eq!(&data[4..], &[F::ZERO; 4]);
    if wired == 3 {
        let p = c.pack_rows().last().unwrap();
        assert_eq!(p.ext, output);
        let rows = c.arith_rows();
        assert_eq!(rows.len(), 4);
        for i in 0..4 {
            let (Byte::Wire(l), Byte::Wire(h)) = (bytes[2 * i], bytes[2 * i + 1]) else {
                unreachable!()
            };
            assert_eq!((rows[i].a, rows[i].c, rows[i].out), (h, l, p.coeffs[i]));
            assert_eq!(c.value(rows[i].b), EF::from(F::from_u32(256)));
        }
    }
    assert!(c.failure().is_none());
}

#[test]
fn signature_frames() {
    for seed in 0..=u8::MAX {
        check_slot(seed);
        for wired in 0..4 {
            for high in [0, 1, 127, 128, 254, 255] {
                check_pair(seed, high, wired);
            }
        }
    }
    let mut text = String::from(
        "-- Extracted from the signature and recursive layer builders.\nnamespace Ghost.Signed\n\n",
    );
    for (name, n) in [
        ("chunkSlots", DESIGN_CHUNK),
        ("chunks", DESIGN_CHUNKS_PER_BATCH),
        ("batches", DESIGN_BATCHES_PER_ROOT),
        ("messageSize", TX_HASH_BYTES),
    ] {
        writeln!(text, "def {name} : Nat := {n}").unwrap();
    }
    writeln!(text, "def contextTag : List Nat := {TX_CONTEXT:?}").unwrap();
    text.push_str("\ndef masks : List (Nat × Nat × Nat) := [\n");
    for n in 0..=DESIGN_CHUNK {
        let (mask, rows) = super::layer_check::inspect(DESIGN_CHUNK, n);
        writeln!(text, "  ({n},{mask},{rows}),").unwrap();
    }
    text.truncate(text.len() - 2);
    text.push_str("]\n\nend Ghost.Signed\n");
    let path =
        std::path::PathBuf::from(std::env::var_os("GHOST_PROJECTION").expect("output filename"));
    std::fs::write(path.with_file_name("SignatureLayout.lean"), text).unwrap();
}
