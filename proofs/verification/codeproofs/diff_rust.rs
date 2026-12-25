use alloc::vec;
use alloc::vec::Vec;
use std::fs::File;
use std::io::{BufWriter, Write};

use p3_air::{AirBuilder, RowWindow, WindowAccess};
use p3_baby_bear::BabyBear;
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::extension::BinomialExtensionField;
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32, TwoAdicField};
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixView};
use p3_matrix::interpolation::Interpolate;
use p3_matrix::stack::ViewPair;
use p3_uni_stark::VerifierConstraintFolder;

use crate::amount::{amount_is_valid, conservation_carries, limb};
use crate::binding::{
    ChainParams, PURPOSE_SPEND, REMAINDER_TAG_BYTES, STATEMENT_COIN_REVEAL, STATEMENT_VERSION_2,
};
use crate::bounded::{STARK_PROOF_BUDGET, decode_exact, decode_zero_padded};
use crate::hash::{COIN_V2, TAG_COIN_REVEAL_BINDING_V2, keccak256};
use crate::reveal_v2::{CoinRevealV2, NOTE_V3_BYTES, coin_reveal_v2_public_values};
use crate::stark::{Config, public_field};

type EF = BinomialExtensionField<BabyBear, 8>;

fn ef_from_u32s(cs: [u32; 8]) -> EF {
    let bb: [BabyBear; 8] = cs.map(BabyBear::from_u32);
    EF::from_basis_coefficients_slice(&bb).expect("8 basis coeffs")
}

fn ef_to_u32s(x: EF) -> [u32; 8] {
    let s: &[BabyBear] = x.as_basis_coefficients_slice();
    let mut out = [0u32; 8];
    for i in 0..8 {
        out[i] = s[i].as_canonical_u32();
    }
    out
}

fn u128_to_word(v: u128) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[16..32].copy_from_slice(&v.to_be_bytes());
    w
}

#[test]
fn record_rust_observations() {
    let out_path = std::env::var("GHOST_CODEPROOFS_RUST_OBS")
        .expect("GHOST_CODEPROOFS_RUST_OBS not set");
    let file = File::create(&out_path).expect("create obs file");
    let mut w = BufWriter::new(file);

    // 1. amount_is_valid on boundary byte indices.
    for idx in [-1i32, 0, 1, 19, 20, 31] {
        let mut word = [0u8; 32];
        if idx >= 0 {
            word[idx as usize] = 9;
        }
        writeln!(w, "rust_amount {} {}", idx, amount_is_valid(&word)).unwrap();
    }

    // 2. limb extraction and conservation_carries on concrete 96-bit amounts.
    let v_word = u128_to_word(1_000_000_000_000_000_000u128);
    let vp_word = u128_to_word(350_000_000_000_000_000u128);
    let out_word = u128_to_word(600_000_000_000_000_000u128);
    let fee_word = u128_to_word(50_000_000_000_000_000u128);
    for l in 0..6 {
        writeln!(
            w,
            "rust_limb {} {} {} {} {}",
            l,
            limb(&v_word, l),
            limb(&vp_word, l),
            limb(&out_word, l),
            limb(&fee_word, l)
        )
        .unwrap();
    }
    let carries = conservation_carries(&v_word, &out_word, &vp_word, &fee_word)
        .expect("valid conservation carries");
    writeln!(
        w,
        "rust_carries {} {} {} {} {}",
        carries[0], carries[1], carries[2], carries[3], carries[4]
    )
    .unwrap();

    // 3. coin_reveal_v2_public_values + public_field exact byte & Montgomery check.
    let params = ChainParams {
        chain_id: [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08],
        version: [0x09, 0x0a],
        domain: [0x11; 32],
    };
    let tx = CoinRevealV2 {
        root: [0x22; 32],
        marker: [0x33; 32],
        remainder: [0x44; 32],
        recipient: [0x55; 20],
        out: out_word,
        fee: fee_word,
        remainder_note: [0x66; NOTE_V3_BYTES],
        remainder_tag: [0x77; REMAINDER_TAG_BYTES],
    };
    let pub_bytes = coin_reveal_v2_public_values(&params, &tx);
    assert_eq!(pub_bytes.len(), 655);
    // Independently assemble all 623 binding field bytes and the 32-byte
    // domain-tagged Keccak-256 digest and assert full 655-byte equality.
    let mut expected_fields = Vec::with_capacity(623);
    expected_fields.extend_from_slice(&params.chain_id);
    expected_fields.extend_from_slice(&params.version);
    expected_fields.extend_from_slice(&params.domain);
    expected_fields.push(STATEMENT_COIN_REVEAL);
    expected_fields.push(STATEMENT_VERSION_2);
    expected_fields.extend_from_slice(&COIN_V2);
    expected_fields.push(PURPOSE_SPEND);
    expected_fields.extend_from_slice(&tx.root);
    expected_fields.extend_from_slice(&tx.marker);
    expected_fields.extend_from_slice(&tx.remainder);
    expected_fields.extend_from_slice(&tx.recipient);
    expected_fields.extend_from_slice(&tx.out);
    expected_fields.extend_from_slice(&tx.fee);
    expected_fields.extend_from_slice(&tx.remainder_note);
    expected_fields.extend_from_slice(&tx.remainder_tag);
    assert_eq!(expected_fields.len(), 623);
    let mut digest_preimage = Vec::with_capacity(1 + TAG_COIN_REVEAL_BINDING_V2.len() + 623);
    digest_preimage.push(u8::try_from(TAG_COIN_REVEAL_BINDING_V2.len()).unwrap());
    digest_preimage.extend_from_slice(TAG_COIN_REVEAL_BINDING_V2.as_bytes());
    digest_preimage.extend_from_slice(&expected_fields);
    let expected_digest = keccak256(&digest_preimage);
    let mut expected_full = expected_fields.clone();
    expected_full.extend_from_slice(&expected_digest);
    assert_eq!(pub_bytes, expected_full);
    let pub_fields = public_field(&pub_bytes);
    assert_eq!(pub_fields.len(), 655);
    for (b, f) in pub_bytes.iter().zip(pub_fields.iter()) {
        assert_eq!(f.as_canonical_u32(), u32::from(*b));
    }
    writeln!(
        w,
        "rust_reveal_v2 {} {} {} {} {} {} {} {} {} {} {}",
        pub_bytes.len(),
        pub_bytes[0],
        pub_bytes[8],
        pub_bytes[42],
        pub_bytes[47],
        pub_bytes[143],
        pub_bytes[163],
        pub_bytes[195],
        pub_bytes[227],
        pub_bytes[607],
        pub_bytes[622]
    )
    .unwrap();
    write!(w, "rust_reveal_v2_digest").unwrap();
    for b in &pub_bytes[623..655] {
        write!(w, " {}", b).unwrap();
    }
    writeln!(w).unwrap();

    // 4. BabyBear::from_u8 raw Montgomery u32 & canonical u32 across all 256 bytes (sampled + full assertion).
    for b in 0u8..=255u8 {
        let f = BabyBear::from_u8(b);
        assert_eq!(f.as_canonical_u32(), u32::from(b));
        if b == 0 || b == 1 || b == 2 || b == 17 || b == 127 || b == 255 {
            writeln!(w, "rust_bb_u8 {} {} {}", b, f.to_unique_u32(), f.as_canonical_u32()).unwrap();
        }
    }

    // 5. Bounded postcard deserialization (live STARK_PROOF_BUDGET guards).
    let good_vec: Vec<u32> = vec![1, 2, 3, 4];
    let good_bytes = postcard::to_allocvec(&good_vec).unwrap();
    let good_ok = decode_exact::<Vec<u32>>(&good_bytes, STARK_PROOF_BUDGET).is_ok();
    // Over max_seq_len (20,000 > 16,384)
    let mut over_len = Vec::new();
    over_len.extend_from_slice(&[0xa0, 0x9c, 0x01]); // varint 20_000
    over_len.resize(over_len.len() + 20_000, 0u8);
    let over_len_ok = decode_zero_padded::<Vec<u8>>(&over_len, STARK_PROOF_BUDGET).is_ok();
    // Nested empty-Vec sequence flood: each individual sequence has length <= 9,000
    // (well below max_seq_len = 16,384), depth = 3 (<= max_depth = 24), and total
    // elements = 36,004 (<< max_elems = 1,500,000), while total sequence count is
    // 1 + 4 + 36,000 = 36,005 > max_seqs = 32,768.
    let nested_flood_val: Vec<Vec<Vec<u32>>> = vec![vec![Vec::new(); 9_000]; 4];
    let flood = postcard::to_allocvec(&nested_flood_val).unwrap();
    let flood_ok = decode_zero_padded::<Vec<Vec<Vec<u32>>>>(&flood, STARK_PROOF_BUDGET).is_ok();
    writeln!(w, "rust_bounded {} {} {}", good_ok, over_len_ok, flood_ok).unwrap();

    // 6. Live Plonky3 EF8 = BB[X]/(X^8 - 11) multiplication.
    let a = ef_from_u32s([3, 7, 11, 13, 17, 19, 23, 29]);
    let b = ef_from_u32s([5, 2, 1, 9, 4, 6, 8, 10]);
    let prod = ef_to_u32s(a * b);
    writeln!(
        w,
        "rust_ef8_mul {} {} {} {} {} {} {} {}",
        prod[0], prod[1], prod[2], prod[3], prod[4], prod[5], prod[6], prod[7]
    )
    .unwrap();

    // 7. Live Plonky3 coset interpolation across ALL 3 branches (on-domain, z = 0 mean, off-domain nonzero).
    // 4-point coset g * H with shift g = 7 and subgroup order 4 (generator h = 2-adic generator of order 4).
    let g = BabyBear::from_u32(7);
    let log_n = 2usize;
    let coset: Vec<BabyBear> = TwoAdicMultiplicativeCoset::new(g, log_n)
        .unwrap()
        .iter()
        .collect();
    assert_eq!(coset.len(), 4);
    let vals: Vec<BabyBear> = [11u32, 23, 37, 53].into_iter().map(BabyBear::from_u32).collect();
    let mat = RowMajorMatrix::new(vals.clone(), 1);
    let h_gen = BabyBear::two_adic_generator(log_n).as_canonical_u32();

    // Branch 1: on-domain at coset[2] = g * h^2
    let z_on = EF::from(coset[2]);
    let res_on = ef_to_u32s(mat.interpolate_coset(g, z_on)[0]);
    writeln!(
        w,
        "rust_interp ondomain {} {} {} {} {} {} {} {} {} {}",
        g.as_canonical_u32(),
        h_gen,
        res_on[0], res_on[1], res_on[2], res_on[3], res_on[4], res_on[5], res_on[6], res_on[7]
    )
    .unwrap();

    // Branch 2: zero-point z = 0 (Plonky3 column mean branch!)
    let z_zero = EF::ZERO;
    let res_zero = ef_to_u32s(mat.interpolate_coset(g, z_zero)[0]);
    writeln!(
        w,
        "rust_interp zero {} {} {} {} {} {} {} {} {} {}",
        g.as_canonical_u32(),
        h_gen,
        res_zero[0], res_zero[1], res_zero[2], res_zero[3], res_zero[4], res_zero[5], res_zero[6], res_zero[7]
    )
    .unwrap();

    // Branch 3: off-domain nonzero extension point z = a (deg-8 element not in base field, hence off-coset)
    let res_adj = ef_to_u32s(mat.interpolate_coset(g, a)[0]);
    let n_ef = EF::from(BabyBear::from_u32(4));
    let inv_n = ef_to_u32s(n_ef.inverse());
    let g4 = g * g * g * g;
    let inv_ngn = ef_to_u32s((n_ef * EF::from(g4)).inverse());
    let inv_z = ef_to_u32s(a.inverse());
    writeln!(
        w,
        "rust_interp adjusted {} {} {} {} {} {} {} {} {} {}",
        g.as_canonical_u32(),
        h_gen,
        res_adj[0], res_adj[1], res_adj[2], res_adj[3], res_adj[4], res_adj[5], res_adj[6], res_adj[7]
    )
    .unwrap();
    writeln!(
        w,
        "rust_interp_inv invN {} {} {} {} {} {} {} {}",
        inv_n[0], inv_n[1], inv_n[2], inv_n[3], inv_n[4], inv_n[5], inv_n[6], inv_n[7]
    )
    .unwrap();
    writeln!(
        w,
        "rust_interp_inv invNGN {} {} {} {} {} {} {} {}",
        inv_ngn[0], inv_ngn[1], inv_ngn[2], inv_ngn[3], inv_ngn[4], inv_ngn[5], inv_ngn[6], inv_ngn[7]
    )
    .unwrap();
    writeln!(
        w,
        "rust_interp_inv invZ {} {} {} {} {} {} {} {}",
        inv_z[0], inv_z[1], inv_z[2], inv_z[3], inv_z[4], inv_z[5], inv_z[6], inv_z[7]
    )
    .unwrap();
    for (idx, &xi) in coset.iter().enumerate() {
        let inv_d = ef_to_u32s((a - EF::from(xi)).inverse());
        writeln!(
            w,
            "rust_interp_diff {} {} {} {} {} {} {} {} {} {}",
            idx, xi.as_canonical_u32(),
            inv_d[0], inv_d[1], inv_d[2], inv_d[3], inv_d[4], inv_d[5], inv_d[6], inv_d[7]
        )
        .unwrap();
    }

    // 8. Live Plonky3 VerifierConstraintFolder<Config> ordered folding + public values + periodic values.
    let local_row = [a, b];
    let next_row = [a + b, a * b];
    let main = ViewPair::new(
        RowMajorMatrixView::new_row(&local_row),
        RowMajorMatrixView::new_row(&next_row),
    );
    let empty_ef: [EF; 0] = [];
    let preprocessed = ViewPair::new(
        RowMajorMatrixView::new(&empty_ef, 0),
        RowMajorMatrixView::new(&empty_ef, 0),
    );
    let preprocessed_window = RowWindow::from_two_rows(&empty_ef, &empty_ef);
    let periodic_vals = [ef_from_u32s([41, 0, 0, 0, 0, 0, 0, 0])];
    let pub_vals = [BabyBear::from_u32(101), BabyBear::from_u32(202)];
    let is_first = ef_from_u32s([2, 1, 0, 0, 0, 0, 0, 0]);
    let is_last = ef_from_u32s([0, 3, 1, 0, 0, 0, 0, 0]);
    let is_trans = ef_from_u32s([1, 0, 2, 0, 0, 0, 0, 0]);
    let alpha = ef_from_u32s([5, 3, 1, 0, 0, 0, 0, 0]);

    let mut folder = VerifierConstraintFolder::<Config> {
        main,
        preprocessed,
        preprocessed_window,
        periodic_values: &periodic_vals,
        public_values: &pub_vals,
        is_first_row: is_first,
        is_last_row: is_last,
        is_transition: is_trans,
        alpha,
        accumulator: EF::ZERO,
    };
    // Emit 3 ordered constraints exercising main local/next, periodic, public_values, and selectors:
    // c0: when(is_first_row): main_local[0] - pub[0]
    let c0 = folder.main().current_slice()[0] - EF::from(folder.public_values()[0]);
    folder.when(folder.is_first_row()).assert_zero(c0);
    // c1: when(is_transition): main_next[0] - (main_local[0] + main_local[1])
    let c1 = folder.main().next_slice()[0] - (folder.main().current_slice()[0] + folder.main().current_slice()[1]);
    folder.when(folder.is_transition()).assert_zero(c1);
    // c2: when(is_last_row): main_local[1] * periodic[0] - pub[1]
    let c2 = folder.main().current_slice()[1] * folder.periodic_values()[0] - EF::from(folder.public_values()[1]);
    folder.when(folder.is_last_row()).assert_zero(c2);

    let acc = ef_to_u32s(folder.accumulator);
    writeln!(
        w,
        "rust_folder {} {} {} {} {} {} {} {}",
        acc[0], acc[1], acc[2], acc[3], acc[4], acc[5], acc[6], acc[7]
    )
    .unwrap();

    w.flush().unwrap();
}
