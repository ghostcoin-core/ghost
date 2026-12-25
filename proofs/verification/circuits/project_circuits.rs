// Full symbolic AIR exporter and constraint verifier for all 7 Ghost statements,
// the Poseidon2 width-24 recursive layer tables, and the ML-DSA-44 verification tables.
// Staged into a temporary copy of `proofs/` by `project.py`; never edits production files.

use super::*;
use crate::air::{
    BITS, CARRY, DIGEST_LIMBS, DIR, NUM_BITS, ORD_HIGH_BORROW, ORD_HIGH_DIFF, ORD_LOW_BORROW,
    ORD_LOW_DIFF, ORD_MARKER, ORD_ZERO_NEXT, RATE_LIMBS, STATE_LIMBS, StatementAir, Target,
    last_row, out, pre,
};
use crate::amount::{AMOUNT_LIMBS, limb_bytes};
use crate::binding::{
    Binding, PROTOCOL_VERSION_1, PROTOCOL_VERSION_2, PURPOSE_ACTION, PURPOSE_HOLD,
    PURPOSE_POLICY_SPEND, PURPOSE_PREIMAGE, PURPOSE_REVEAL, PURPOSE_REVOKE, PURPOSE_SPEND,
    STATEMENT_COIN_REVEAL, STATEMENT_DATA_REVEAL, STATEMENT_HOLD, STATEMENT_KNOW_ACTION,
    STATEMENT_KNOW_PREIMAGE, STATEMENT_POLICY_REVEAL, STATEMENT_VERSION_1, STATEMENT_VERSION_2,
};
use crate::hash::{
    COIN_V2, DATA_RESERVE_WORD, DATA_V2, EMPTY_RULE, MARKER_SET_DEPTH, MARKER_SET_INDEX_BYTES,
    POLICY_ADDRESS_BYTES, RATE_BYTES, SALT_BYTES, TAG_ACTION_BINDING_V1, TAG_ACTION_CALLDATA_V1,
    TAG_COIN_COMMITMENT, TAG_COIN_FINGERPRINT_V2, TAG_COIN_MARKER_V2, TAG_COIN_REVEAL_BINDING,
    TAG_COIN_REVEAL_BINDING_V2, TAG_COIN_TREE_NODE, TAG_DATA_COMMITMENT, TAG_DATA_FINGERPRINT_V2,
    TAG_DATA_MARKER_SET_LEAF, TAG_DATA_MARKER_SET_NODE, TAG_DATA_MARKER_V2,
    TAG_DATA_REVEAL_BINDING, TAG_DATA_TREE_NODE, TAG_EMPTY_LEAF, TAG_HOLD_BINDING,
    TAG_POLICY_ACTION_V1, TAG_POLICY_OVERRIDE_V1, TAG_POLICY_PREIMAGE_V1,
    TAG_POLICY_REVEAL_BINDING_V1, TAG_PREIMAGE_BINDING_V1, TAG_REVEAL_POLICY_V2, TREE_DEPTH,
    keccak256, tag_bytes,
};
use crate::layers::bundle::{BINDING_ELEMS, LAYER_PUBLICS, LayerKind, LayerTag};
use crate::layers::poseidon2::{
    PERM_COLS, WIDTH as P2_WIDTH, eval_row as p2_eval_row, input_columns as p2_in,
    output_columns as p2_out, permute_row as p2_permute_row,
};
use crate::layers::tables::{BUS, FIRST_PUBLIC, TABLES, Table, TableAir, lookups_for, main_width, preprocessed_width};
use crate::layers::verifier::table_layout;
use crate::layers::{BATCHES_PER_ROOT, EF as LayerEF, LayerShape, REVEALS_PER_BATCH};
use crate::mldsa::native::{
    BETA, C_TILDE_BYTES, D as MLDSA_D, GAMMA1, GAMMA2, K as MLDSA_K, L as MLDSA_L, N as MLDSA_N,
    OMEGA, PUBLIC_KEY_BYTES, Q as MLDSA_Q, SHAKE128_RATE, SHAKE256_RATE, SIGNATURE_BYTES, TAU,
};
use crate::mldsa::tables::{BALL_ROWS, EXPAND_LANES, EXPAND_ROWS, HINT_COEFFS, ML_TABLES, MlTable, reads_next};
use crate::mldsa::{ACCOUNT_BYTES, DESIGN_CHUNK, KEY_ID_BYTES, TX_CONTEXT, TX_HASH_BYTES};
use crate::scale::{
    SCALE_DIGEST_ELEMS, SCALE_EXTENSION_DEGREE, SCALE_LOG_BLOWUP, SCALE_NUM_QUERIES,
    SCALE_POSEIDON2_WIDTH, SCALE_SPONGE_CAPACITY, SCALE_SPONGE_RATE,
};
use crate::schedule::Src;
use crate::stark::Statement;
use core::borrow::Borrow;
use p3_air::symbolic::{BaseEntry, BaseLeaf, ExtLeaf, SymbolicExpr, get_symbolic_constraints};
use p3_baby_bear::{
    BABYBEAR_POSEIDON2_RC_24_EXTERNAL_FINAL, BABYBEAR_POSEIDON2_RC_24_EXTERNAL_INITIAL,
    BABYBEAR_POSEIDON2_RC_24_INTERNAL, default_babybear_poseidon2_24,
};
use p3_batch_stark::symbolic::get_symbolic_constraints as get_batch_symbolic_constraints;
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32};
use p3_keccak_air::{KeccakAir, KeccakCols, NUM_KECCAK_COLS, NUM_ROUNDS, RC};
use p3_lookup::LogUpGadget;
use p3_symmetric::Permutation;

fn same_full(a: &Expr, b: &Expr) -> bool {
    use BaseLeaf::*;
    use SymbolicExpr::*;
    match (a, b) {
        (Leaf(Variable(x)), Leaf(Variable(y))) => x.entry == y.entry && x.index == y.index,
        (Leaf(Constant(x)), Leaf(Constant(y))) => x == y,
        (Leaf(IsFirstRow), Leaf(IsFirstRow))
        | (Leaf(IsLastRow), Leaf(IsLastRow))
        | (Leaf(IsTransition), Leaf(IsTransition)) => true,
        (Add { x, y, .. }, Add { x: u, y: v, .. })
        | (Sub { x, y, .. }, Sub { x: u, y: v, .. })
        | (Mul { x, y, .. }, Mul { x: u, y: v, .. }) => same_full(x, u) && same_full(y, v),
        (Neg { x, .. }, Neg { x: u, .. }) => same_full(x, u),
        _ => false,
    }
}

fn per_var(i: usize) -> Expr {
    var(BaseEntry::Periodic, i)
}

fn pub_var(i: usize) -> Expr {
    var(BaseEntry::Public, i)
}

fn next_col(i: usize) -> Expr {
    var(BaseEntry::Main { offset: 1 }, i)
}

fn byte_expr(offset: usize, i: usize) -> Expr {
    (0..8).rev().fold(Expr::ZERO, |acc, z| {
        acc.double() + var(BaseEntry::Main { offset }, BITS + 8 * i + z)
    })
}

fn limb_expr(bytes: &[Expr], at: usize, j: usize) -> Expr {
    bytes[at + 2 * j].clone() + bytes[at + 2 * j + 1].clone() * num(256)
}

fn limb_next_expr(at: usize, j: usize) -> Expr {
    byte_expr(1, at + 2 * j) + byte_expr(1, at + 2 * j + 1) * num(256)
}

fn pv_limb_expr(at: usize, j: usize) -> Expr {
    pub_var(at + 2 * j) + pub_var(at + 2 * j + 1) * num(256)
}

fn assert_sub_expected(
    out_vec: &mut Vec<Expr>,
    sel: &Expr,
    a: &[Expr],
    b: &[Expr],
    diff: &[Expr],
    borrow_cols: &[usize],
) -> Expr {
    let radix = num(256);
    for i in (0..32).rev() {
        let borrow_in = if i == 31 { Expr::ZERO } else { col(borrow_cols[i + 1]) };
        let lhs = a[i].clone() - b[i].clone() - borrow_in + radix.clone() * col(borrow_cols[i]);
        out_vec.push(sel.clone() * (lhs - diff[i].clone()));
    }
    col(borrow_cols[0])
}

#[derive(Clone, Copy)]
struct StmtMeta {
    stmt: Statement,
    lean_name: &'static str,
    binding: Binding,
}

const STATEMENTS: [StmtMeta; 7] = [
    StmtMeta {
        stmt: Statement::SaltedCoinReveal,
        lean_name: "coinRevealV1",
        binding: Binding::CoinReveal,
    },
    StmtMeta {
        stmt: Statement::CoinRevealV2,
        lean_name: "coinRevealV2",
        binding: Binding::CoinRevealV2,
    },
    StmtMeta {
        stmt: Statement::SaltedDataReveal,
        lean_name: "dataReveal",
        binding: Binding::DataReveal,
    },
    StmtMeta {
        stmt: Statement::SaltedHold,
        lean_name: "dataHold",
        binding: Binding::Hold,
    },
    StmtMeta {
        stmt: Statement::PolicyReveal,
        lean_name: "policyReveal",
        binding: Binding::PolicyReveal,
    },
    StmtMeta {
        stmt: Statement::KnowAction,
        lean_name: "knowAction",
        binding: Binding::Action,
    },
    StmtMeta {
        stmt: Statement::KnowPreimage,
        lean_name: "knowPreimage",
        binding: Binding::Preimage,
    },
];

struct ConstraintBreakdown {
    keccak: usize,
    bits_and_dir: usize,
    first_block: usize,
    cont_block: usize,
    const_bytes: usize,
    perm_checks: usize,
    links: usize,
    nodes: usize,
    outputs: usize,
    carried_outputs: usize,
    carried_stable: usize,
    public_consts: usize,
    zero_carried: usize,
    switch: usize,
    conservation: usize,
    ordering: usize,
    total: usize,
}

/// Reconstruct EVERY SINGLE symbolic constraint of `StatementAir` category by
/// category, verify exact 1-to-1 AST equality against Plonky3's
/// `get_symbolic_constraints(&air, AirLayout::from_air(&air))`, and verify
/// EVERY SINGLE cell of every periodic column (including zero on filler & tail rows).
fn verify_statement_air(air: &StatementAir, keccak_expected: &[Expr]) -> ConstraintBreakdown {
    let all = get_symbolic_constraints(air, AirLayout::from_air(air));
    let cols_idx: Vec<usize> = (0..NUM_KECCAK_COLS).collect();
    let kc: &KeccakCols<usize> = cols_idx.as_slice().borrow();

    let mut expected: Vec<Expr> = Vec::with_capacity(all.len());

    // 1. Keccak-f 24-round constraints (exact prefix match with p3_keccak_air::KeccakAir)
    expected.extend_from_slice(keccak_expected);
    let c_keccak = keccak_expected.len();

    // 2. Boolean checks on BITS (1088) and DIR (1)
    let before = expected.len();
    for k in BITS..BITS + NUM_BITS {
        expected.push(col(k) * (col(k) - Expr::ONE));
    }
    expected.push(col(DIR) * (col(DIR) - Expr::ONE));
    let c_bits = expected.len() - before;

    let bytes_l: Vec<Expr> = (0..RATE_BYTES).map(|i| byte_expr(0, i)).collect();

    // 3. First block: input rate = block, capacity = 0
    let before = expected.len();
    let first = per_var(air.first);
    for j in 0..RATE_LIMBS {
        expected.push(first.clone() * (col(pre(kc, j)) - limb_expr(&bytes_l, 0, j)));
    }
    for j in RATE_LIMBS..STATE_LIMBS {
        expected.push(first.clone() * col(pre(kc, j)));
    }
    let c_first = expected.len() - before;

    // 4. Continuation block: output rate bits, bit-XOR next preimage, capacity carry
    let before = expected.len();
    let cont = per_var(air.cont);
    for j in 0..RATE_LIMBS {
        expected.push(cont.clone() * (col(out(kc, j)) - limb_expr(&bytes_l, 0, j)));
        let xored = (0..16).rev().fold(Expr::ZERO, |acc, z| {
            let o = col(BITS + 16 * j + z);
            let m = next_col(BITS + 16 * j + z);
            acc.double() + o.clone() + m.clone() - (o * m).double()
        });
        expected.push(cont.clone() * (next_col(pre(kc, j)) - xored));
    }
    for j in RATE_LIMBS..STATE_LIMBS {
        expected.push(cont.clone() * (next_col(pre(kc, j)) - col(out(kc, j))));
    }
    let c_cont = expected.len() - before;

    // 5. Constant byte checks
    let before = expected.len();
    for i in 0..RATE_BYTES {
        expected.push(per_var(air.const_sel + i) * bytes_l[i].clone() - per_var(air.const_val + i));
    }
    let c_consts = expected.len() - before;

    // 6. Per-permutation checks (Public, Carried, Gated, limb_ties)
    let before = expected.len();
    for check in &air.checks {
        let sel = per_var(check.selector);
        for &(i, target) in &check.bytes {
            let value = match target {
                Target::Public(k) => pub_var(k),
                Target::Carried(c_idx) => col(CARRY + c_idx),
                Target::Gated { col: c_idx, gate } => col(CARRY + gate) * col(CARRY + c_idx),
            };
            expected.push(sel.clone() * (bytes_l[i].clone() - value));
        }
        for &(col_c, hi, lo) in &check.limb_ties {
            let recomposed = bytes_l[hi].clone() * num(256) + bytes_l[lo].clone();
            expected.push(sel.clone() * (recomposed - col(CARRY + col_c)));
        }
    }
    let c_checks = expected.len() - before;

    // 7. Prev links
    let before = expected.len();
    for &(selector, at) in &air.links {
        let sel = per_var(selector);
        for j in 0..DIGEST_LIMBS {
            expected.push(sel.clone() * (col(out(kc, j)) - limb_next_expr(at, j)));
        }
    }
    let c_links = expected.len() - before;

    // 8. Tree-node directional links
    let before = expected.len();
    for &(selector, at) in &air.nodes {
        let sel = per_var(selector);
        let right = next_col(DIR);
        for j in 0..DIGEST_LIMBS {
            let left_limb = limb_next_expr(at, j);
            let right_limb = limb_next_expr(at + 32, j);
            let child = left_limb.clone() + right.clone() * (right_limb - left_limb);
            expected.push(sel.clone() * (col(out(kc, j)) - child));
        }
    }
    let c_nodes = expected.len() - before;

    // 9. Public outputs
    let before = expected.len();
    for &(selector, at) in &air.outputs {
        let sel = per_var(selector);
        for j in 0..DIGEST_LIMBS {
            expected.push(sel.clone() * (col(out(kc, j)) - pv_limb_expr(at, j)));
        }
    }
    let c_outputs = expected.len() - before;

    // 10. Carried outputs (ungated or gated)
    let before = expected.len();
    for &(selector, carried) in &air.carried_outputs {
        let sel = match carried.gate {
            Some(gate) => per_var(selector) * col(CARRY + gate),
            None => per_var(selector),
        };
        for j in 0..DIGEST_LIMBS {
            let at = CARRY + carried.col + 2 * j;
            let columns = col(at) + col(at + 1) * num(256);
            expected.push(sel.clone() * (col(out(kc, j)) - columns));
        }
    }
    let c_carried_outputs = expected.len() - before;

    // 11. Carried stability transitions
    let before = expected.len();
    let is_trans = Expr::Leaf(BaseLeaf::IsTransition);
    for c_idx in 0..air.schedule.carried {
        expected.push(is_trans.clone() * (next_col(CARRY + c_idx) - col(CARRY + c_idx)));
    }
    let c_carried_stable = expected.len() - before;

    // 12. Public constants
    let before = expected.len();
    let is_first = Expr::Leaf(BaseLeaf::IsFirstRow);
    for &(k, value) in &air.schedule.public_consts {
        expected.push(is_first.clone() * (pub_var(k) - num(u32::from(value))));
    }
    let c_pub_consts = expected.len() - before;

    // 13. Zero-carried columns
    let before = expected.len();
    for &c_idx in &air.schedule.zero_carried {
        expected.push(is_first.clone() * col(CARRY + c_idx));
    }
    let c_zero_carried = expected.len() - before;

    // 14. Switch (boolean + nonzero inverse)
    let before = expected.len();
    if let Some(switch) = air.schedule.switch {
        let bit = col(CARRY + switch.bit);
        expected.push(bit.clone() * (bit.clone() - Expr::ONE));
        let sum = (0..switch.nonzero_len)
            .fold(Expr::ZERO, |acc, k| acc + col(CARRY + switch.nonzero + k));
        let inv = col(CARRY + switch.inverse);
        expected.push(bit * (sum * inv - Expr::ONE));
    }
    let c_switch = expected.len() - before;

    // 15. Conservation
    let before = expected.len();
    if let Some(cons) = air.schedule.conservation {
        let carry_expr = |j: usize| -> Expr {
            if j == 0 || j == AMOUNT_LIMBS {
                Expr::ZERO
            } else {
                let base = CARRY + cons.carries + 2 * (j - 1);
                col(base) + col(base + 1).double()
            }
        };
        for j in 1..AMOUNT_LIMBS {
            let base = CARRY + cons.carries + 2 * (j - 1);
            expected.push(col(base) * (col(base) - Expr::ONE));
            expected.push(col(base + 1) * (col(base + 1) - Expr::ONE));
            expected.push(col(base) * col(base + 1));
        }
        let word_limb = |at: usize, j: usize| -> Expr {
            let (hi, lo) = limb_bytes(j);
            pub_var(at + hi) * num(256) + pub_var(at + lo)
        };
        for j in 0..AMOUNT_LIMBS {
            let left = word_limb(cons.out, j)
                + col(CARRY + cons.remainder + j)
                + word_limb(cons.fee, j)
                + carry_expr(j);
            let right = col(CARRY + cons.v + j) + num(1 << 16) * carry_expr(j + 1);
            expected.push(is_first.clone() * (left - right));
        }
    }
    let c_cons = expected.len() - before;

    // 16. Ordering test (DataHold only)
    let before = expected.len();
    if let Some((selector, _, ord)) = air.ordering {
        let sel = per_var(selector);
        let marker: Vec<Expr> = (0..32).map(|i| bytes_l[ORD_MARKER / 8 + i].clone()).collect();
        for j in 0..DIGEST_LIMBS {
            expected.push(sel.clone() * (col(out(kc, j)) - limb_expr(&bytes_l, ORD_MARKER / 8, j)));
        }
        let value: Vec<Expr> = (0..32).map(|i| byte_expr(1, ord.value_at + i)).collect();
        let next_value: Vec<Expr> = (0..32).map(|i| byte_expr(1, ord.next_at + i)).collect();
        let diff = |at: usize| -> Vec<Expr> { (0..32).map(|i| bytes_l[at / 8 + i].clone()).collect() };
        let low_borrow_cols: Vec<usize> = (0..32).map(|i| BITS + ORD_LOW_BORROW + i).collect();
        let high_borrow_cols: Vec<usize> = (0..32).map(|i| BITS + ORD_HIGH_BORROW + i).collect();
        let low = assert_sub_expected(&mut expected, &sel, &value, &marker, &diff(ORD_LOW_DIFF), &low_borrow_cols);
        expected.push(sel.clone() * (Expr::ONE - low));
        let high = assert_sub_expected(&mut expected, &sel, &marker, &next_value, &diff(ORD_HIGH_DIFF), &high_borrow_cols);
        let zero_next = col(BITS + ORD_ZERO_NEXT);
        let next_sum = next_value.iter().cloned().fold(Expr::ZERO, |acc, x| acc + x);
        expected.push(sel.clone() * zero_next.clone() * next_sum);
        expected.push(sel * (Expr::ONE - zero_next) * (Expr::ONE - high));
    }
    let c_ord = expected.len() - before;

    // Exact 1-to-1 AST match across ALL symbolic constraints!
    assert_eq!(
        expected.len(),
        all.len(),
        "constraint count mismatch: expected {} vs actual {}",
        expected.len(),
        all.len()
    );
    for (idx, (a, e)) in all.iter().zip(expected.iter()).enumerate() {
        assert!(
            same_full(a, e),
            "symbolic constraint {idx} mismatch:\n  actual:   {a:?}\n  expected: {e:?}"
        );
    }

    // 17. Exhaustively verify EVERY periodic column cell over the full height H
    // (scheduled rows, filler rows, and tail rows).
    let height = air.height();
    let sched_rows = air.perms.len() * NUM_ROUNDS;
    assert!(sched_rows <= height);
    for (col_idx, column) in air.periodic.iter().enumerate() {
        assert_eq!(column.len(), height, "periodic col {col_idx} height");
        for row in sched_rows..height {
            assert_eq!(
                column[row],
                F::ZERO,
                "periodic col {col_idx} nonzero on filler/tail row {row}"
            );
        }
    }
    // Check first, cont, const_sel, const_val at every scheduled row.
    for row in 0..sched_rows {
        let p = row / NUM_ROUNDS;
        let step = row % NUM_ROUNDS;
        let expect_first = step == 0 && air.perms[p].first;
        assert_eq!(
            air.periodic[air.first][row],
            if expect_first { F::ONE } else { F::ZERO }
        );
        let expect_cont = step == NUM_ROUNDS - 1 && p + 1 < air.perms.len() && !air.perms[p + 1].first;
        assert_eq!(
            air.periodic[air.cont][row],
            if expect_cont { F::ONE } else { F::ZERO }
        );
        for i in 0..RATE_BYTES {
            if step == 0 {
                if let Src::Const(v) = air.perms[p].bytes[i] {
                    assert_eq!(air.periodic[air.const_sel + i][row], F::ONE);
                    assert_eq!(air.periodic[air.const_val + i][row], F::from_u8(v));
                    continue;
                }
            }
            assert_eq!(air.periodic[air.const_sel + i][row], F::ZERO);
            assert_eq!(air.periodic[air.const_val + i][row], F::ZERO);
        }
    }
    // Check every selector in checks, links, nodes, outputs, carried_outputs, ordering
    // 1-to-1 against the exported PermSpec entries in air.perms.
    let mut expected_checks: Vec<(usize, Vec<(usize, Target)>, Vec<(usize, usize, usize)>)> = Vec::new();
    let mut expected_outputs: Vec<(usize, usize)> = Vec::new();
    let mut expected_carried_outputs: Vec<(usize, usize, Option<usize>)> = Vec::new();
    for (p, perm) in air.perms.iter().enumerate() {
        let mut bytes = Vec::new();
        for (i, src) in perm.bytes.iter().enumerate() {
            match *src {
                Src::Public(k) => bytes.push((i, Target::Public(k))),
                Src::Carried(c) => bytes.push((i, Target::Carried(c))),
                Src::Gated { col, gate } => bytes.push((i, Target::Gated { col, gate })),
                Src::Const(_) | Src::Free | Src::Prev(_) | Src::Node(_) => {}
            }
        }
        if !bytes.is_empty() || !perm.limb_ties.is_empty() {
            expected_checks.push((p * NUM_ROUNDS, bytes, perm.limb_ties.clone()));
        }
        if let Some(off) = perm.output {
            expected_outputs.push((last_row(p), off));
        }
        if let Some(co) = perm.carried_output {
            expected_carried_outputs.push((last_row(p), co.col, co.gate));
        }
    }
    assert_eq!(air.checks.len(), expected_checks.len(), "PermCheck count differs from air.perms");
    for (check, (exp_row, exp_bytes, exp_ties)) in air.checks.iter().zip(expected_checks.iter()) {
        let ones: Vec<usize> = (0..height).filter(|&r| air.periodic[check.selector][r] != F::ZERO).collect();
        assert_eq!(ones, vec![*exp_row], "PermCheck selector fired on wrong row");
        assert_eq!(air.periodic[check.selector][*exp_row], F::ONE);
        assert_eq!(check.bytes.len(), exp_bytes.len(), "PermCheck byte target count mismatch at row {exp_row}");
        for (actual, want) in check.bytes.iter().zip(exp_bytes.iter()) {
            assert_eq!(actual.0, want.0, "PermCheck byte index mismatch at row {exp_row}");
            let same_target = match (&actual.1, &want.1) {
                (Target::Public(a), Target::Public(b)) => a == b,
                (Target::Carried(a), Target::Carried(b)) => a == b,
                (Target::Gated { col: c1, gate: g1 }, Target::Gated { col: c2, gate: g2 }) => {
                    c1 == c2 && g1 == g2
                }
                _ => false,
            };
            assert!(same_target, "PermCheck target mismatch at row {exp_row} byte {}", actual.0);
        }
        assert_eq!(&check.limb_ties, exp_ties, "PermCheck limb_ties mismatch at row {exp_row}");
    }
    // Derive the complete expected link and node offset sets from air.perms and require exact
    // correspondence with air.links and air.nodes so no scheduled selector can ever be omitted.
    let mut expected_link_offsets: alloc::collections::BTreeSet<usize> = alloc::collections::BTreeSet::new();
    let mut expected_node_offsets: Vec<usize> = Vec::new();
    for (p, perm) in air.perms.iter().enumerate() {
        if let Some(at) = perm.prev_at {
            assert!(p > 0, "prev_at on permutation 0");
            expected_link_offsets.insert(at);
        }
        if let Some(at) = perm.node_at {
            assert!(p > 0, "node_at on permutation 0");
            if !expected_node_offsets.contains(&at) {
                expected_node_offsets.push(at);
            }
        }
    }
    let actual_link_offsets: Vec<usize> = air.links.iter().map(|&(_, at)| at).collect();
    let expected_link_vec: Vec<usize> = expected_link_offsets.into_iter().collect();
    assert_eq!(actual_link_offsets, expected_link_vec, "air.links selector set disagrees with air.perms prev_at");
    let actual_node_offsets: Vec<usize> = air.nodes.iter().map(|&(_, at)| at).collect();
    assert_eq!(actual_node_offsets, expected_node_offsets, "air.nodes selector set disagrees with air.perms node_at");
    for &(sel, at) in &air.links {
        for r in 0..height {
            let expected_on = r < sched_rows
                && r % NUM_ROUNDS == NUM_ROUNDS - 1
                && (r / NUM_ROUNDS) + 1 < air.perms.len()
                && air.perms[(r / NUM_ROUNDS) + 1].prev_at == Some(at);
            assert_eq!(air.periodic[sel][r], if expected_on { F::ONE } else { F::ZERO });
        }
    }
    for &(sel, at) in &air.nodes {
        for r in 0..height {
            let expected_on = r < sched_rows
                && r % NUM_ROUNDS == NUM_ROUNDS - 1
                && (r / NUM_ROUNDS) + 1 < air.perms.len()
                && air.perms[(r / NUM_ROUNDS) + 1].node_at == Some(at);
            assert_eq!(air.periodic[sel][r], if expected_on { F::ONE } else { F::ZERO });
        }
    }
    assert_eq!(air.outputs.len(), expected_outputs.len(), "outputs count differs from air.perms");
    for (&(sel, at), &(exp_row, exp_off)) in air.outputs.iter().zip(expected_outputs.iter()) {
        let ones: Vec<usize> = (0..height).filter(|&r| air.periodic[sel][r] != F::ZERO).collect();
        assert_eq!(ones, vec![exp_row], "output selector fired on wrong row");
        assert_eq!(air.periodic[sel][exp_row], F::ONE);
        assert_eq!(at, exp_off, "output offset mismatch at row {exp_row}");
    }
    assert_eq!(
        air.carried_outputs.len(),
        expected_carried_outputs.len(),
        "carried_outputs count differs from air.perms"
    );
    for (&(sel, co), &(exp_row, exp_col, exp_gate)) in
        air.carried_outputs.iter().zip(expected_carried_outputs.iter())
    {
        let ones: Vec<usize> = (0..height).filter(|&r| air.periodic[sel][r] != F::ZERO).collect();
        assert_eq!(ones, vec![exp_row], "carried_output selector fired on wrong row");
        assert_eq!(air.periodic[sel][exp_row], F::ONE);
        assert_eq!((co.col, co.gate), (exp_col, exp_gate), "carried_output target mismatch at row {exp_row}");
    }
    if let Some((sel, perm, _)) = air.ordering {
        for r in 0..height {
            assert_eq!(air.periodic[sel][r], if r == last_row(perm) { F::ONE } else { F::ZERO });
        }
    }

    ConstraintBreakdown {
        keccak: c_keccak,
        bits_and_dir: c_bits,
        first_block: c_first,
        cont_block: c_cont,
        const_bytes: c_consts,
        perm_checks: c_checks,
        links: c_links,
        nodes: c_nodes,
        outputs: c_outputs,
        carried_outputs: c_carried_outputs,
        carried_stable: c_carried_stable,
        public_consts: c_pub_consts,
        zero_carried: c_zero_carried,
        switch: c_switch,
        conservation: c_cons,
        ordering: c_ord,
        total: all.len(),
    }
}

fn same_dag(
    a: &Expr,
    b: &Expr,
    seen: &mut std::collections::HashSet<(*const Expr, *const Expr)>,
) -> bool {
    let key = (a as *const Expr, b as *const Expr);
    if seen.contains(&key) {
        return true;
    }
    use BaseLeaf::*;
    use SymbolicExpr::*;
    let ok = match (a, b) {
        (Leaf(Variable(x)), Leaf(Variable(y))) => x.entry == y.entry && x.index == y.index,
        (Leaf(Constant(x)), Leaf(Constant(y))) => x == y,
        (Leaf(IsFirstRow), Leaf(IsFirstRow))
        | (Leaf(IsLastRow), Leaf(IsLastRow))
        | (Leaf(IsTransition), Leaf(IsTransition)) => true,
        (Add { x, y, .. }, Add { x: u, y: v, .. })
        | (Sub { x, y, .. }, Sub { x: u, y: v, .. })
        | (Mul { x, y, .. }, Mul { x: u, y: v, .. }) => {
            same_dag(x, u, seen) && same_dag(y, v, seen)
        }
        (Neg { x, .. }, Neg { x: u, .. }) => same_dag(x, u, seen),
        _ => false,
    };
    if ok {
        seen.insert(key);
    }
    ok
}

fn hash_sym_expr(
    e: &Expr,
    memo: &mut std::collections::HashMap<*const Expr, [u8; 32]>,
) -> [u8; 32] {
    let ptr = e as *const Expr;
    if let Some(&h) = memo.get(&ptr) {
        return h;
    }
    use BaseLeaf::*;
    use SymbolicExpr::*;
    let mut buf = Vec::new();
    match e {
        Leaf(Variable(x)) => {
            buf.push(0x01);
            let entry_str = format!("{:?}", x.entry);
            buf.extend_from_slice(&(entry_str.len() as u32).to_le_bytes());
            buf.extend_from_slice(entry_str.as_bytes());
            buf.extend_from_slice(&(x.index as u64).to_le_bytes());
        }
        Leaf(Constant(c)) => {
            buf.push(0x02);
            buf.extend_from_slice(&c.as_canonical_u32().to_le_bytes());
        }
        Leaf(IsFirstRow) => buf.push(0x03),
        Leaf(IsLastRow) => buf.push(0x04),
        Leaf(IsTransition) => buf.push(0x05),
        Add { x, y, .. } => {
            let hx = hash_sym_expr(x, memo);
            let hy = hash_sym_expr(y, memo);
            buf.push(0x10);
            buf.extend_from_slice(&hx);
            buf.extend_from_slice(&hy);
        }
        Sub { x, y, .. } => {
            let hx = hash_sym_expr(x, memo);
            let hy = hash_sym_expr(y, memo);
            buf.push(0x11);
            buf.extend_from_slice(&hx);
            buf.extend_from_slice(&hy);
        }
        Mul { x, y, .. } => {
            let hx = hash_sym_expr(x, memo);
            let hy = hash_sym_expr(y, memo);
            buf.push(0x12);
            buf.extend_from_slice(&hx);
            buf.extend_from_slice(&hy);
        }
        Neg { x, .. } => {
            let hx = hash_sym_expr(x, memo);
            buf.push(0x13);
            buf.extend_from_slice(&hx);
        }
    }
    let h = keccak256(&buf);
    memo.insert(ptr, h);
    h
}

fn hash_sym_ext_expr(
    e: &SymbolicExpr<ExtLeaf<F, LayerEF>>,
    memo_base: &mut std::collections::HashMap<*const Expr, [u8; 32]>,
    memo_ext: &mut std::collections::HashMap<*const SymbolicExpr<ExtLeaf<F, LayerEF>>, [u8; 32]>,
) -> [u8; 32] {
    let ptr = e as *const SymbolicExpr<ExtLeaf<F, LayerEF>>;
    if let Some(&h) = memo_ext.get(&ptr) {
        return h;
    }
    use SymbolicExpr::*;
    let mut buf = Vec::new();
    match e {
        Leaf(ExtLeaf::ExtConstant(k)) => {
            buf.push(0x21);
            for coeff in <LayerEF as BasedVectorSpace<F>>::as_basis_coefficients_slice(k) {
                buf.extend_from_slice(&coeff.as_canonical_u32().to_le_bytes());
            }
        }
        Leaf(ExtLeaf::Base(b)) => {
            buf.push(0x22);
            let hb = hash_sym_expr(b, memo_base);
            buf.extend_from_slice(&hb);
        }
        Leaf(ExtLeaf::ExtVariable(v)) => {
            buf.push(0x23);
            let entry_str = format!("{:?}", v.entry);
            buf.extend_from_slice(&(entry_str.len() as u32).to_le_bytes());
            buf.extend_from_slice(entry_str.as_bytes());
            buf.extend_from_slice(&(v.index as u64).to_le_bytes());
        }
        Add { x, y, .. } => {
            let hx = hash_sym_ext_expr(x, memo_base, memo_ext);
            let hy = hash_sym_ext_expr(y, memo_base, memo_ext);
            buf.push(0x30);
            buf.extend_from_slice(&hx);
            buf.extend_from_slice(&hy);
        }
        Sub { x, y, .. } => {
            let hx = hash_sym_ext_expr(x, memo_base, memo_ext);
            let hy = hash_sym_ext_expr(y, memo_base, memo_ext);
            buf.push(0x31);
            buf.extend_from_slice(&hx);
            buf.extend_from_slice(&hy);
        }
        Mul { x, y, .. } => {
            let hx = hash_sym_ext_expr(x, memo_base, memo_ext);
            let hy = hash_sym_ext_expr(y, memo_base, memo_ext);
            buf.push(0x32);
            buf.extend_from_slice(&hx);
            buf.extend_from_slice(&hy);
        }
        Neg { x, .. } => {
            let hx = hash_sym_ext_expr(x, memo_base, memo_ext);
            buf.push(0x33);
            buf.extend_from_slice(&hx);
        }
    }
    let h = keccak256(&buf);
    memo_ext.insert(ptr, h);
    h
}

fn digest_sym_constraints_with_ext(
    base: &[Expr],
    ext: &[SymbolicExpr<ExtLeaf<F, LayerEF>>],
) -> String {
    let mut memo_base = std::collections::HashMap::new();
    let mut memo_ext = std::collections::HashMap::new();
    let mut buf = Vec::with_capacity(16 + 32 * (base.len() + ext.len()));
    buf.extend_from_slice(&(base.len() as u64).to_le_bytes());
    for e in base {
        buf.extend_from_slice(&hash_sym_expr(e, &mut memo_base));
    }
    buf.extend_from_slice(&(ext.len() as u64).to_le_bytes());
    for e in ext {
        buf.extend_from_slice(&hash_sym_ext_expr(e, &mut memo_base, &mut memo_ext));
    }
    let h = keccak256(&buf);
    let mut hex = String::with_capacity(64);
    for b in h {
        write!(hex, "{b:02x}").unwrap();
    }
    hex
}

fn digest_sym_constraints(exprs: &[Expr]) -> String {
    digest_sym_constraints_with_ext(exprs, &[])
}

fn expected_poseidon2_constraints(cols: &[Expr]) -> Vec<Expr> {
    let half = F::TWO.inverse();
    let inv2 = |k: u64| half.exp_u64(k);
    let neg_inv2 = |k: u64| -inv2(k);
    let diag: [F; P2_WIDTH] = [
        -F::TWO, F::ONE, F::TWO, inv2(1), F::from_u8(3), F::from_u8(4),
        neg_inv2(1), -F::from_u8(3), -F::from_u8(4), inv2(8), inv2(2), inv2(3),
        inv2(4), inv2(7), inv2(9), inv2(27), neg_inv2(8), neg_inv2(2),
        neg_inv2(3), neg_inv2(4), neg_inv2(5), neg_inv2(6), neg_inv2(7), neg_inv2(27),
    ];
    let mat4 = |x: &mut [Expr]| {
        let t01 = x[0].clone() + x[1].clone();
        let t23 = x[2].clone() + x[3].clone();
        let t0123 = t01.clone() + t23.clone();
        let t01123 = t0123.clone() + x[1].clone();
        let t01233 = t0123 + x[3].clone();
        x[3] = t01233.clone() + x[0].double();
        x[1] = t01123.clone() + x[2].double();
        x[0] = t01123 + t01;
        x[2] = t01233 + t23;
    };
    let ext_lin = |st: &mut [Expr; P2_WIDTH]| {
        for chunk in st.chunks_exact_mut(4) {
            mat4(chunk);
        }
        let sums: [Expr; 4] = core::array::from_fn(|k| {
            (0..P2_WIDTH).step_by(4).map(|j| st[j + k].clone()).sum()
        });
        for (i, v) in st.iter_mut().enumerate() {
            *v = v.clone() + sums[i % 4].clone();
        }
    };
    let mut out = Vec::new();
    let mut st: [Expr; P2_WIDTH] = core::array::from_fn(|i| cols[i].clone());
    ext_lin(&mut st);
    let mut at = P2_WIDTH;
    let full_round = |st: &mut [Expr; P2_WIDTH], rc: &[F; P2_WIDTH], at: &mut usize, out: &mut Vec<Expr>| {
        let mut sbox: [Expr; P2_WIDTH] = core::array::from_fn(|_| Expr::ZERO);
        for i in 0..P2_WIDTH {
            let x = st[i].clone() + Expr::from(rc[i]);
            let cube = cols[*at + i].clone();
            out.push(cube.clone() - x.clone() * x.clone() * x.clone());
            sbox[i] = cube.clone() * cube * x;
        }
        ext_lin(&mut sbox);
        for i in 0..P2_WIDTH {
            let post = cols[*at + P2_WIDTH + i].clone();
            out.push(post.clone() - sbox[i].clone());
            st[i] = post;
        }
        *at += 2 * P2_WIDTH;
    };
    for rc in &BABYBEAR_POSEIDON2_RC_24_EXTERNAL_INITIAL {
        full_round(&mut st, rc, &mut at, &mut out);
    }
    for &rc in &BABYBEAR_POSEIDON2_RC_24_INTERNAL {
        let x = st[0].clone() + Expr::from(rc);
        let cube = cols[at].clone();
        let y = cols[at + 1].clone();
        out.push(cube.clone() - x.clone() * x.clone() * x.clone());
        out.push(y.clone() - cube.clone() * cube * x);
        st[0] = y;
        let sum: Expr = st.iter().cloned().sum();
        for (v, &d) in st.iter_mut().zip(&diag) {
            *v = sum.clone() + v.clone() * Expr::from(d);
        }
        at += 2;
    }
    for rc in &BABYBEAR_POSEIDON2_RC_24_EXTERNAL_FINAL {
        full_round(&mut st, rc, &mut at, &mut out);
    }
    assert_eq!(at, PERM_COLS);
    out
}

fn verify_poseidon2_and_mldsa() -> (
    usize,
    String,
    Vec<(&'static str, usize, usize, usize, usize, String)>,
    Vec<(&'static str, usize, usize, bool, usize, usize, String)>,
) {
    // Verify Poseidon2 width-24 AIR symbolically (all 426 equations 1-to-1) and concretely.
    assert_eq!((P2_WIDTH, SCALE_POSEIDON2_WIDTH, SCALE_SPONGE_RATE, SCALE_SPONGE_CAPACITY, SCALE_DIGEST_ELEMS), (24, 24, 15, 9, 9));
    assert_eq!(PERM_COLS, 450);
    assert_eq!(p2_in(), 0..24);
    assert_eq!(p2_out(), 426..450);

    let sym_cols: Vec<Expr> = (0..PERM_COLS).map(col).collect();
    let mut p2_constraints: Vec<Expr> = Vec::new();
    p2_eval_row(&sym_cols, |e| p2_constraints.push(e));
    // 4 initial full rounds * 48 + 21 partial rounds * 2 + 4 final full rounds * 48 = 426
    let p2_expected = expected_poseidon2_constraints(&sym_cols);
    assert_eq!(p2_constraints.len(), 426);
    assert_eq!(p2_expected.len(), 426);
    let mut seen_p2 = std::collections::HashSet::new();
    for (idx, (actual, want)) in p2_constraints.iter().zip(p2_expected.iter()).enumerate() {
        assert!(actual.degree_multiple() <= 3, "Poseidon2 constraint {idx} degree {}", actual.degree_multiple());
        assert!(same_dag(actual, want, &mut seen_p2), "Poseidon2 symbolic constraint {idx} drifted from expected equation");
    }
    let p2_digest = digest_sym_constraints(&p2_constraints);
    let lib_p2 = default_babybear_poseidon2_24();
    let probe: [F; P2_WIDTH] = core::array::from_fn(|i| F::from_u32((i as u32 + 1) * 1337));
    let row = p2_permute_row(probe);
    assert_eq!(&row[p2_out()], &lib_p2.permute(probe)[..]);
    let mut nonzero = 0usize;
    p2_eval_row(&row, |e: F| if e != F::ZERO { nonzero += 1; });
    assert_eq!(nonzero, 0);

    // Verify all 5 layer tables symbolically via p3_batch_stark::symbolic with production LogUp
    // lookups, plus all supported lane widths (1, 2, 4, 8, 16, 32, 64) for Wires and Arith.
    let gadget = LogUpGadget::new();
    let fri = LayerShape::WIDE.fri();
    let mut layer_tables = Vec::new();
    let table_names = ["wires", "arith", "perm", "bits", "pack"];
    let layer_airs_1: Vec<TableAir> = TABLES
        .iter()
        .map(|&tbl| {
            let num_pub = if tbl == Table::Wires { LAYER_PUBLICS } else { 0 };
            TableAir::shape(tbl, num_pub, 1, 256)
        })
        .collect();
    let layer_lookups_1 = lookups_for(&layer_airs_1, &fri).expect("derive layer lookups");
    assert_eq!(layer_lookups_1.len(), TABLES.len());
    for ((&tbl, &name), (air1, lk1)) in TABLES
        .iter()
        .zip(table_names.iter())
        .zip(layer_airs_1.iter().zip(layer_lookups_1.iter()))
    {
        let num_pub = if tbl == Table::Wires { LAYER_PUBLICS } else { 0 };
        let (base1, ext1) = get_batch_symbolic_constraints::<F, LayerEF, TableAir, LogUpGadget>(
            air1,
            table_layout(air1),
            lk1,
            &gadget,
        );
        assert!(!ext1.is_empty(), "expected LogUp extension constraints on layer table {name}");
        let mut combined_digests = Vec::new();
        combined_digests.extend_from_slice(digest_sym_constraints_with_ext(&base1, &ext1).as_bytes());
        if matches!(tbl, Table::Wires | Table::Arith) {
            for lanes in [2usize, 4, 8, 16, 32, 64] {
                let air_l = TableAir::shape(tbl, num_pub, lanes, 256);
                let lks_l = lookups_for(&[air_l.clone()], &fri).expect("derive multi-lane lookups");
                let (bl, el) = get_batch_symbolic_constraints::<F, LayerEF, TableAir, LogUpGadget>(
                    &air_l,
                    table_layout(&air_l),
                    &lks_l[0],
                    &gadget,
                );
                assert!(!el.is_empty(), "expected multi-lane LogUp constraints on {name} lanes={lanes}");
                let expected_bl = if tbl == Table::Wires {
                    8 * LAYER_PUBLICS + 8 * lanes
                } else {
                    base1.len() * lanes
                };
                assert_eq!(bl.len(), expected_bl, "{name} base constraint scaling at lanes={lanes}");
                combined_digests.extend_from_slice(&(lanes as u64).to_le_bytes());
                combined_digests.extend_from_slice(digest_sym_constraints_with_ext(&bl, &el).as_bytes());
            }
        }
        let h = keccak256(&combined_digests);
        let mut dig = String::with_capacity(64);
        for b in h {
            write!(dig, "{b:02x}").unwrap();
        }
        layer_tables.push((
            name,
            main_width(tbl, 1),
            preprocessed_width(tbl, 1, num_pub),
            base1.len(),
            ext1.len(),
            dig,
        ));
    }
    assert_eq!(BUS, "wire");
    assert_eq!((FIRST_PUBLIC, BINDING_ELEMS, LAYER_PUBLICS), (2, 11, 30));
    assert_eq!((LayerKind::Batch as u32, LayerKind::Root as u32, LayerKind::Shrink as u32, LayerKind::Chunk as u32), (1, 2, 3, 4));
    // Verify production layer indices stay strictly canonical in BabyBear (< F::ORDER_U32)
    // and that LayerTag::elements() matches canonical BabyBear encoding.
    assert!((REVEALS_PER_BATCH as u32) < F::ORDER_U32 && (BATCHES_PER_ROOT as u32) < F::ORDER_U32);
    let sample_tag = LayerTag {
        kind: LayerKind::Batch,
        index: 7,
        protocol_version: [2, 1],
        statement_version: 2,
        chain_id: [1, 2, 3, 4, 5, 6, 7, 8],
        child_key: [11, 12, 13, 14, 15, 16, 17, 18, 19],
    };
    let tag_elems = sample_tag.elements();
    assert_eq!(tag_elems.len(), 26);
    assert_eq!(tag_elems[4].as_canonical_u32(), LayerKind::Batch as u32);
    assert_eq!(tag_elems[5].as_canonical_u32(), 7);
    let wrapped_tag = LayerTag { index: F::ORDER_U32, ..sample_tag };
    let zero_tag = LayerTag { index: 0, ..sample_tag };
    assert_eq!(wrapped_tag.elements(), zero_tag.elements());

    // Verify all 10 ML-DSA-44 tables symbolically via p3_batch_stark::symbolic with production LogUp lookups.
    assert_eq!((MLDSA_Q, MLDSA_N, MLDSA_K, MLDSA_L, TAU, BETA), (8_380_417, 256, 4, 4, 39, 78));
    assert_eq!((GAMMA1, GAMMA2, OMEGA, MLDSA_D), (1 << 17, 95_232, 80, 13));
    assert_eq!((PUBLIC_KEY_BYTES, SIGNATURE_BYTES, C_TILDE_BYTES), (1312, 2420, 32));
    assert_eq!((SHAKE128_RATE, SHAKE256_RATE), (168, 136));
    assert_eq!((ACCOUNT_BYTES, KEY_ID_BYTES, TX_HASH_BYTES, DESIGN_CHUNK), (20, 32, 32, 32));
    assert_eq!(TX_CONTEXT, b"ghost/tx/v1");
    assert_eq!((EXPAND_ROWS, EXPAND_LANES, BALL_ROWS, HINT_COEFFS), (35, 105, 128, 8));

    let ml_names = [
        "keccak", "xor", "butterfly", "mac", "expand",
        "ballStep", "ballPos", "t1", "z", "hint",
    ];
    let ml_airs: Vec<TableAir> = ML_TABLES
        .iter()
        .map(|&mt| TableAir::shape(Table::Ml(mt), 0, 1, 256))
        .collect();
    let ml_lookups = lookups_for(&ml_airs, &fri).expect("derive ML-DSA lookups");
    assert_eq!(ml_lookups.len(), ML_TABLES.len());
    let mut ml_tables = Vec::new();
    for ((&mt, &name), (air, lk)) in ML_TABLES
        .iter()
        .zip(ml_names.iter())
        .zip(ml_airs.iter().zip(ml_lookups.iter()))
    {
        let (base, ext) = get_batch_symbolic_constraints::<F, LayerEF, TableAir, LogUpGadget>(
            air,
            table_layout(air),
            lk,
            &gadget,
        );
        assert!(!ext.is_empty(), "expected LogUp extension constraints on ML-DSA table {name}");
        if mt == MlTable::Z {
            assert_eq!(base.len(), 37);
        }
        if mt == MlTable::Butterfly {
            assert_eq!(base.len(), 82);
        }
        if mt == MlTable::Mac {
            assert_eq!(base.len(), 326);
        }
        let dig = digest_sym_constraints_with_ext(&base, &ext);
        ml_tables.push((
            name,
            main_width(Table::Ml(mt), 1),
            preprocessed_width(Table::Ml(mt), 1, 0),
            reads_next(mt),
            base.len(),
            ext.len(),
            dig,
        ));
    }
    (p2_constraints.len(), p2_digest, layer_tables, ml_tables)
}

fn format_nat_list(bytes: &[u8]) -> String {
    let mut s = String::from("[");
    for (i, &b) in bytes.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        write!(s, "{b}").unwrap();
    }
    s.push(']');
    s
}

fn format_src(src: Src) -> String {
    match src {
        Src::Const(v) => format!(".const {v}"),
        Src::Public(k) => format!(".pub {k}"),
        Src::Carried(c) => format!(".carried {c}"),
        Src::Gated { col, gate } => format!(".gated {col} {gate}"),
        Src::Free => ".free".into(),
        Src::Prev(k) => format!(".prev {k}"),
        Src::Node(k) => format!(".node {k}"),
    }
}

/// Compact run-length encoding of a 136-byte permutation byte source array so Lean
/// compiles ScheduleSpecs quickly while remaining 100% lossless and bit-exact.
fn format_perm_runs(bytes: &[Src; RATE_BYTES]) -> String {
    let mut runs = Vec::new();
    let mut i = 0usize;
    while i < RATE_BYTES {
        match bytes[i] {
            Src::Public(start) => {
                let mut len = 1;
                while i + len < RATE_BYTES && bytes[i + len] == Src::Public(start + len) {
                    len += 1;
                }
                runs.push(format!(".publicRun {start} {len}"));
                i += len;
            }
            Src::Carried(start) => {
                let mut len = 1;
                while i + len < RATE_BYTES && bytes[i + len] == Src::Carried(start + len) {
                    len += 1;
                }
                runs.push(format!(".carriedRun {start} {len}"));
                i += len;
            }
            Src::Gated { col: start, gate } => {
                let mut len = 1;
                while i + len < RATE_BYTES
                    && bytes[i + len] == (Src::Gated { col: start + len, gate })
                {
                    len += 1;
                }
                runs.push(format!(".gatedRun {start} {gate} {len}"));
                i += len;
            }
            Src::Free => {
                let mut len = 1;
                while i + len < RATE_BYTES && bytes[i + len] == Src::Free {
                    len += 1;
                }
                runs.push(format!(".freeRun {len}"));
                i += len;
            }
            Src::Prev(start) => {
                let mut len = 1;
                while i + len < RATE_BYTES && bytes[i + len] == Src::Prev(start + len) {
                    len += 1;
                }
                runs.push(format!(".prevRun {start} {len}"));
                i += len;
            }
            Src::Node(start) => {
                let mut len = 1;
                while i + len < RATE_BYTES && bytes[i + len] == Src::Node(start + len) {
                    len += 1;
                }
                runs.push(format!(".nodeRun {start} {len}"));
                i += len;
            }
            Src::Const(v) => {
                let mut vs = vec![v];
                let mut len = 1;
                while i + len < RATE_BYTES {
                    if let Src::Const(w) = bytes[i + len] {
                        vs.push(w);
                        len += 1;
                    } else {
                        break;
                    }
                }
                if vs.iter().all(|&x| x == 0) && vs.len() >= 4 {
                    runs.push(format!(".zeroRun {}", vs.len()));
                } else {
                    runs.push(format!(".constRun {}", format_nat_list(&vs)));
                }
                i += len;
            }
        }
    }
    let _ = format_src; // keep helper referenced if needed
    format!("[{}]", runs.join(", "))
}

#[test]
fn export_full_circuits() {
    let out_dir = std::path::PathBuf::from(
        std::env::var("GHOST_CIRCUITS_OUT").expect("set GHOST_CIRCUITS_OUT"),
    );

    // 1. Symbolic constraints of KeccakAir alone (pin exact AST digest into CircuitLayout.lean).
    let keccak_layout = AirLayout {
        main_width: NUM_KECCAK_COLS,
        ..Default::default()
    };
    let keccak_expected = get_symbolic_constraints::<F, KeccakAir>(&KeccakAir {}, keccak_layout);
    for (idx, c) in keccak_expected.iter().enumerate() {
        assert!(c.degree_multiple() <= 3, "KeccakAir constraint {idx} degree {}", c.degree_multiple());
    }
    let keccak_expr_digest = digest_sym_constraints(&keccak_expected);
    assert_eq!(NUM_KECCAK_COLS, 2633);
    assert_eq!(NUM_ROUNDS, 24);
    assert_eq!(F::ORDER_U32, 2_013_265_921);

    // Verify Keccak column map offsets.
    let col_idx: Vec<usize> = (0..NUM_KECCAK_COLS).collect();
    let kc: &KeccakCols<usize> = col_idx.as_slice().borrow();
    assert_eq!(kc.step_flags[0], 0);
    assert_eq!(kc.export, 24);
    assert_eq!(kc.preimage[0][0][0], 25);
    assert_eq!(kc.a[0][0][0], 125);
    assert_eq!(kc.c[0][0], 225);
    assert_eq!(kc.c_prime[0][0], 545);
    assert_eq!(kc.a_prime[0][0][0], 865);
    assert_eq!(kc.a_prime_prime[0][0][0], 2465);
    assert_eq!(kc.a_prime_prime_0_0_bits[0], 2565);
    assert_eq!(kc.a_prime_prime_prime_0_0_limbs[0], 2629);
    assert_eq!((BITS, DIR, CARRY), (2633, 3721, 3722));

    // 2. Verify ALL 7 statements symbolically and collect breakdowns.
    let mut stmt_rows: Vec<(StmtMeta, StatementAir, ConstraintBreakdown)> = Vec::new();
    for meta in STATEMENTS {
        let air = meta.stmt.air();
        let bd = verify_statement_air(&air, &keccak_expected);
        stmt_rows.push((meta, air, bd));
    }

    // 3. Verify Poseidon2 (all 426 symbolic equations), layer tables, and ML-DSA-44 tables.
    let (p2_cons_count, p2_expr_digest, layer_tables, ml_tables) = verify_poseidon2_and_mldsa();

    // 4. Emit CircuitLayout.lean
    let mut layout = String::from(
        "-- Generated by proofs/verification/circuits/project.py from pinned Rust AIR definitions.\n\
         -- Do not edit by hand; rerun project.py after reviewing source changes.\n\n\
         namespace Ghost.Circuits\n\n",
    );
    writeln!(layout, "def modulus : Nat := {}", F::ORDER_U32).unwrap();
    writeln!(layout, "def numRounds : Nat := {NUM_ROUNDS}").unwrap();
    writeln!(layout, "def rateBytes : Nat := {RATE_BYTES}").unwrap();
    writeln!(layout, "def rateLimbs : Nat := {RATE_LIMBS}").unwrap();
    writeln!(layout, "def stateLimbs : Nat := {STATE_LIMBS}").unwrap();
    writeln!(layout, "def digestLimbs : Nat := {DIGEST_LIMBS}").unwrap();
    writeln!(layout, "def treeDepth : Nat := {TREE_DEPTH}").unwrap();
    writeln!(layout, "def markerSetDepth : Nat := {MARKER_SET_DEPTH}").unwrap();
    writeln!(layout, "def markerSetIndexBytes : Nat := {MARKER_SET_INDEX_BYTES}").unwrap();
    writeln!(layout, "def saltBytes : Nat := {SALT_BYTES}").unwrap();
    writeln!(layout, "def policyAddressBytes : Nat := {POLICY_ADDRESS_BYTES}").unwrap();
    writeln!(layout, "def amountLimbs : Nat := {AMOUNT_LIMBS}\n").unwrap();

    // Keccak column offsets
    writeln!(layout, "-- KeccakAir column map (2633 columns, matching p3_keccak_air::KeccakCols)").unwrap();
    writeln!(layout, "def stepFlagsBase : Nat := {}", kc.step_flags[0]).unwrap();
    writeln!(layout, "def exportCol : Nat := {}", kc.export).unwrap();
    writeln!(layout, "def preimageBase : Nat := {}", kc.preimage[0][0][0]).unwrap();
    writeln!(layout, "def aBase : Nat := {}", kc.a[0][0][0]).unwrap();
    writeln!(layout, "def cBase : Nat := {}", kc.c[0][0]).unwrap();
    writeln!(layout, "def cPrimeBase : Nat := {}", kc.c_prime[0][0]).unwrap();
    writeln!(layout, "def aPrimeBase : Nat := {}", kc.a_prime[0][0][0]).unwrap();
    writeln!(layout, "def aPrimePrimeBase : Nat := {}", kc.a_prime_prime[0][0][0]).unwrap();
    writeln!(layout, "def aPrimePrime00BitsBase : Nat := {}", kc.a_prime_prime_0_0_bits[0]).unwrap();
    writeln!(layout, "def aPrimePrimePrime00LimbsBase : Nat := {}", kc.a_prime_prime_prime_0_0_limbs[0]).unwrap();
    writeln!(layout, "def numKeccakCols : Nat := {NUM_KECCAK_COLS}").unwrap();
    writeln!(layout, "def bitsBase : Nat := {BITS}").unwrap();
    writeln!(layout, "def numBits : Nat := {NUM_BITS}").unwrap();
    writeln!(layout, "def dirCol : Nat := {DIR}").unwrap();
    writeln!(layout, "def carryBase : Nat := {CARRY}").unwrap();
    writeln!(layout, "def keccakConstraints : Nat := {}", keccak_expected.len()).unwrap();
    writeln!(layout, "def keccakAirExprDigest : String := \"{keccak_expr_digest}\"\n").unwrap();

    // Ordering bit offsets
    writeln!(layout, "-- DataHold ordering witness bit offsets within BITS").unwrap();
    writeln!(layout, "def ordMarkerBit : Nat := {ORD_MARKER}").unwrap();
    writeln!(layout, "def ordLowDiffBit : Nat := {ORD_LOW_DIFF}").unwrap();
    writeln!(layout, "def ordLowBorrowBit : Nat := {ORD_LOW_BORROW}").unwrap();
    writeln!(layout, "def ordHighDiffBit : Nat := {ORD_HIGH_DIFF}").unwrap();
    writeln!(layout, "def ordHighBorrowBit : Nat := {ORD_HIGH_BORROW}").unwrap();
    writeln!(layout, "def ordZeroNextBit : Nat := {ORD_ZERO_NEXT}\n").unwrap();

    // Keccak rotation offsets R[x][y] and 24 round constants RC[r]
    let rot: [[u32; 5]; 5] = [
        [0, 36, 3, 41, 18],
        [1, 44, 10, 45, 2],
        [62, 6, 43, 15, 61],
        [28, 55, 25, 21, 56],
        [27, 20, 39, 8, 14],
    ];
    writeln!(layout, "def keccakRot (x y : Nat) : Nat :=").unwrap();
    writeln!(layout, "  match x % 5, y % 5 with").unwrap();
    for x in 0..5 {
        for y in 0..5 {
            writeln!(layout, "  | {x}, {y} => {}", rot[x][y]).unwrap();
        }
    }
    writeln!(layout, "  | _, _ => 0\n").unwrap();

    writeln!(layout, "def keccakRC (r : Nat) : Nat :=").unwrap();
    writeln!(layout, "  match r with").unwrap();
    for (r, &rc) in RC.iter().enumerate() {
        writeln!(layout, "  | {r} => 0x{rc:016x}").unwrap();
    }
    writeln!(layout, "  | _ => 0\n").unwrap();

    // Statement geometry structure and records
    layout.push_str(
        "structure StatementGeometry where\n\
         \x20 height : Nat\n\
         \x20 width : Nat\n\
         \x20 numPublic : Nat\n\
         \x20 fieldsLen : Nat\n\
         \x20 carried : Nat\n\
         \x20 numPerms : Nat\n\
         \x20 numHashes : Nat\n\
         \x20 numPeriodic : Nat\n\
         \x20 fillerPerms : Nat\n\
         \x20 tailRows : Nat\n\
         \x20 totalConstraints : Nat\n\
         \x20 keccakConstraints : Nat\n\
         \x20 bitsAndDirConstraints : Nat\n\
         \x20 firstBlockConstraints : Nat\n\
         \x20 contBlockConstraints : Nat\n\
         \x20 constByteConstraints : Nat\n\
         \x20 permCheckConstraints : Nat\n\
         \x20 linkConstraints : Nat\n\
         \x20 nodeConstraints : Nat\n\
         \x20 outputConstraints : Nat\n\
         \x20 carriedOutputConstraints : Nat\n\
         \x20 carriedStableConstraints : Nat\n\
         \x20 publicConstConstraints : Nat\n\
         \x20 zeroCarriedConstraints : Nat\n\
         \x20 switchConstraints : Nat\n\
         \x20 conservationConstraints : Nat\n\
         \x20 orderingConstraints : Nat\n\
         \x20 deriving DecidableEq\n\n",
    );
    for (meta, air, bd) in &stmt_rows {
        let total_full_perms = air.height() / NUM_ROUNDS;
        let filler_perms = total_full_perms - air.perms.len();
        let tail_rows = air.height() % NUM_ROUNDS;
        assert_eq!(NUM_ROUNDS * (air.perms.len() + filler_perms) + tail_rows, air.height());
        writeln!(layout, "def {}Geometry : StatementGeometry where", meta.lean_name).unwrap();
        writeln!(layout, "  height := {}", air.height()).unwrap();
        writeln!(layout, "  width := {}", air.width()).unwrap();
        writeln!(layout, "  numPublic := {}", air.num_public_values()).unwrap();
        writeln!(layout, "  fieldsLen := {}", meta.binding.fields_len()).unwrap();
        writeln!(layout, "  carried := {}", air.schedule.carried).unwrap();
        writeln!(layout, "  numPerms := {}", air.perms.len()).unwrap();
        writeln!(layout, "  numHashes := {}", air.schedule.hashes.len()).unwrap();
        writeln!(layout, "  numPeriodic := {}", air.num_periodic_columns()).unwrap();
        writeln!(layout, "  fillerPerms := {filler_perms}").unwrap();
        writeln!(layout, "  tailRows := {tail_rows}").unwrap();
        writeln!(layout, "  totalConstraints := {}", bd.total).unwrap();
        writeln!(layout, "  keccakConstraints := {}", bd.keccak).unwrap();
        writeln!(layout, "  bitsAndDirConstraints := {}", bd.bits_and_dir).unwrap();
        writeln!(layout, "  firstBlockConstraints := {}", bd.first_block).unwrap();
        writeln!(layout, "  contBlockConstraints := {}", bd.cont_block).unwrap();
        writeln!(layout, "  constByteConstraints := {}", bd.const_bytes).unwrap();
        writeln!(layout, "  permCheckConstraints := {}", bd.perm_checks).unwrap();
        writeln!(layout, "  linkConstraints := {}", bd.links).unwrap();
        writeln!(layout, "  nodeConstraints := {}", bd.nodes).unwrap();
        writeln!(layout, "  outputConstraints := {}", bd.outputs).unwrap();
        writeln!(layout, "  carriedOutputConstraints := {}", bd.carried_outputs).unwrap();
        writeln!(layout, "  carriedStableConstraints := {}", bd.carried_stable).unwrap();
        writeln!(layout, "  publicConstConstraints := {}", bd.public_consts).unwrap();
        writeln!(layout, "  zeroCarriedConstraints := {}", bd.zero_carried).unwrap();
        writeln!(layout, "  switchConstraints := {}", bd.switch).unwrap();
        writeln!(layout, "  conservationConstraints := {}", bd.conservation).unwrap();
        writeln!(layout, "  orderingConstraints := {}\n", bd.ordering).unwrap();
    }

    // Poseidon2 & Recursive Layer parameters
    writeln!(layout, "-- Poseidon2 width-24 AIR and recursive layer parameters").unwrap();
    writeln!(layout, "def p2Width : Nat := {P2_WIDTH}").unwrap();
    writeln!(layout, "def p2Rate : Nat := {SCALE_SPONGE_RATE}").unwrap();
    writeln!(layout, "def p2Capacity : Nat := {SCALE_SPONGE_CAPACITY}").unwrap();
    writeln!(layout, "def p2DigestElems : Nat := {SCALE_DIGEST_ELEMS}").unwrap();
    writeln!(layout, "def p2HalfFullRounds : Nat := 4").unwrap();
    writeln!(layout, "def p2PartialRounds : Nat := 21").unwrap();
    writeln!(layout, "def p2FullRounds : Nat := 8").unwrap();
    writeln!(layout, "def p2TotalRounds : Nat := 29").unwrap();
    writeln!(layout, "def p2PermCols : Nat := {PERM_COLS}").unwrap();
    writeln!(layout, "def p2OutputStart : Nat := {}", p2_out().start).unwrap();
    writeln!(layout, "def p2RowConstraints : Nat := {p2_cons_count}").unwrap();
    writeln!(layout, "def p2RowExprDigest : String := \"{p2_expr_digest}\"").unwrap();
    writeln!(layout, "def scaleExtDegree : Nat := {SCALE_EXTENSION_DEGREE}").unwrap();
    writeln!(layout, "def scaleLogBlowup : Nat := {SCALE_LOG_BLOWUP}").unwrap();
    writeln!(layout, "def scaleNumQueries : Nat := {SCALE_NUM_QUERIES}").unwrap();
    writeln!(layout, "def layerBindingElems : Nat := {BINDING_ELEMS}").unwrap();
    writeln!(layout, "def layerPublics : Nat := {LAYER_PUBLICS}").unwrap();
    writeln!(layout, "def layerFirstPublic : Nat := {FIRST_PUBLIC}").unwrap();
    writeln!(layout, "def layerKindBatch : Nat := {}", LayerKind::Batch as u32).unwrap();
    writeln!(layout, "def layerKindRoot : Nat := {}", LayerKind::Root as u32).unwrap();
    writeln!(layout, "def layerKindShrink : Nat := {}", LayerKind::Shrink as u32).unwrap();
    writeln!(layout, "def layerKindChunk : Nat := {}", LayerKind::Chunk as u32).unwrap();
    for (name, mw, pw, nc, ne, dig) in &layer_tables {
        writeln!(layout, "def layerTable_{name}_mainWidth : Nat := {mw}").unwrap();
        writeln!(layout, "def layerTable_{name}_prepWidth : Nat := {pw}").unwrap();
        writeln!(layout, "def layerTable_{name}_constraints : Nat := {nc}").unwrap();
        writeln!(layout, "def layerTable_{name}_extConstraints : Nat := {ne}").unwrap();
        writeln!(layout, "def layerTable_{name}_exprDigest : String := \"{dig}\"").unwrap();
    }
    layout.push('\n');

    // ML-DSA-44 parameters
    writeln!(layout, "-- ML-DSA-44 verification circuit parameters (FIPS 204)").unwrap();
    writeln!(layout, "def mldsaQ : Nat := {MLDSA_Q}").unwrap();
    writeln!(layout, "def mldsaN : Nat := {MLDSA_N}").unwrap();
    writeln!(layout, "def mldsaK : Nat := {MLDSA_K}").unwrap();
    writeln!(layout, "def mldsaL : Nat := {MLDSA_L}").unwrap();
    writeln!(layout, "def mldsaTau : Nat := {TAU}").unwrap();
    writeln!(layout, "def mldsaBeta : Nat := {BETA}").unwrap();
    writeln!(layout, "def mldsaGamma1 : Nat := {GAMMA1}").unwrap();
    writeln!(layout, "def mldsaGamma2 : Nat := {GAMMA2}").unwrap();
    writeln!(layout, "def mldsaOmega : Nat := {OMEGA}").unwrap();
    writeln!(layout, "def mldsaD : Nat := {MLDSA_D}").unwrap();
    writeln!(layout, "def mldsaZShift : Nat := {}", GAMMA1 - BETA - 1).unwrap();
    writeln!(layout, "def mldsaZSpan : Nat := {}", 2 * (GAMMA1 - BETA - 1)).unwrap();
    writeln!(layout, "def mldsaPkBytes : Nat := {PUBLIC_KEY_BYTES}").unwrap();
    writeln!(layout, "def mldsaSigBytes : Nat := {SIGNATURE_BYTES}").unwrap();
    writeln!(layout, "def mldsaCTildeBytes : Nat := {C_TILDE_BYTES}").unwrap();
    writeln!(layout, "def mldsaShake128Rate : Nat := {SHAKE128_RATE}").unwrap();
    writeln!(layout, "def mldsaShake256Rate : Nat := {SHAKE256_RATE}").unwrap();
    writeln!(layout, "def mldsaAccountBytes : Nat := {ACCOUNT_BYTES}").unwrap();
    writeln!(layout, "def mldsaKeyIdBytes : Nat := {KEY_ID_BYTES}").unwrap();
    writeln!(layout, "def mldsaTxHashBytes : Nat := {TX_HASH_BYTES}").unwrap();
    writeln!(layout, "def mldsaDesignChunk : Nat := {DESIGN_CHUNK}").unwrap();
    writeln!(layout, "def mldsaExpandRows : Nat := {EXPAND_ROWS}").unwrap();
    writeln!(layout, "def mldsaExpandLanes : Nat := {EXPAND_LANES}").unwrap();
    writeln!(layout, "def mldsaBallRows : Nat := {BALL_ROWS}").unwrap();
    writeln!(layout, "def mldsaHintCoeffs : Nat := {HINT_COEFFS}").unwrap();
    writeln!(layout, "def mldsaTxContext : List Nat := {}", format_nat_list(TX_CONTEXT)).unwrap();
    for (name, mw, pw, rn, nc, ne, dig) in &ml_tables {
        writeln!(layout, "def mldsaTable_{name}_mainWidth : Nat := {mw}").unwrap();
        writeln!(layout, "def mldsaTable_{name}_prepWidth : Nat := {pw}").unwrap();
        writeln!(layout, "def mldsaTable_{name}_readsNext : Bool := {rn}").unwrap();
        writeln!(layout, "def mldsaTable_{name}_constraints : Nat := {nc}").unwrap();
        writeln!(layout, "def mldsaTable_{name}_extConstraints : Nat := {ne}").unwrap();
        writeln!(layout, "def mldsaTable_{name}_exprDigest : String := \"{dig}\"").unwrap();
    }
    layout.push_str("\nend Ghost.Circuits\n");
    std::fs::write(out_dir.join("CircuitLayout.lean"), layout).unwrap();

    // 5. Emit ScheduleSpecs.lean
    let mut specs = String::from(
        "-- Generated by proofs/verification/circuits/project.py from pinned Rust schedule definitions.\n\
         -- Do not edit by hand; rerun project.py after reviewing source changes.\n\n\
         import CircuitLayout\n\n\
         namespace Ghost.Circuits\n\n",
    );

    // Protocol tags, type tags, discriminators, and constants
    let tags: [(&str, Vec<u8>); 20] = [
        ("tagCoinCommitment", tag_bytes(TAG_COIN_COMMITMENT)),
        ("tagDataCommitment", tag_bytes(TAG_DATA_COMMITMENT)),
        ("tagCoinFingerprintV2", tag_bytes(TAG_COIN_FINGERPRINT_V2)),
        ("tagDataFingerprintV2", tag_bytes(TAG_DATA_FINGERPRINT_V2)),
        ("tagCoinMarkerV2", tag_bytes(TAG_COIN_MARKER_V2)),
        ("tagDataMarkerV2", tag_bytes(TAG_DATA_MARKER_V2)),
        ("tagCoinTreeNode", tag_bytes(TAG_COIN_TREE_NODE)),
        ("tagDataTreeNode", tag_bytes(TAG_DATA_TREE_NODE)),
        ("tagEmptyLeaf", tag_bytes(TAG_EMPTY_LEAF)),
        ("tagCoinRevealBinding", tag_bytes(TAG_COIN_REVEAL_BINDING)),
        ("tagCoinRevealBindingV2", tag_bytes(TAG_COIN_REVEAL_BINDING_V2)),
        ("tagRevealPolicyV2", tag_bytes(TAG_REVEAL_POLICY_V2)),
        ("tagPolicyOverrideV1", tag_bytes(TAG_POLICY_OVERRIDE_V1)),
        ("tagPolicyRevealBindingV1", tag_bytes(TAG_POLICY_REVEAL_BINDING_V1)),
        ("tagActionBindingV1", tag_bytes(TAG_ACTION_BINDING_V1)),
        ("tagPreimageBindingV1", tag_bytes(TAG_PREIMAGE_BINDING_V1)),
        ("tagPolicyActionV1", tag_bytes(TAG_POLICY_ACTION_V1)),
        ("tagPolicyPreimageV1", tag_bytes(TAG_POLICY_PREIMAGE_V1)),
        ("tagDataRevealBinding", tag_bytes(TAG_DATA_REVEAL_BINDING)),
        ("tagHoldBinding", tag_bytes(TAG_HOLD_BINDING)),
    ];
    for (name, bytes) in &tags {
        writeln!(specs, "def {name} : List Nat := {}", format_nat_list(bytes)).unwrap();
    }
    writeln!(specs, "def tagActionCalldataV1 : List Nat := {}", format_nat_list(&tag_bytes(TAG_ACTION_CALLDATA_V1))).unwrap();
    writeln!(specs, "def tagDataMarkerSetLeaf : List Nat := {}", format_nat_list(&tag_bytes(TAG_DATA_MARKER_SET_LEAF))).unwrap();
    writeln!(specs, "def tagDataMarkerSetNode : List Nat := {}", format_nat_list(&tag_bytes(TAG_DATA_MARKER_SET_NODE))).unwrap();
    writeln!(specs, "def coinV2Tag : List Nat := {}", format_nat_list(&COIN_V2)).unwrap();
    writeln!(specs, "def dataV2Tag : List Nat := {}", format_nat_list(&DATA_V2)).unwrap();
    writeln!(specs, "def dataReserveWord : List Nat := {}", format_nat_list(&DATA_RESERVE_WORD)).unwrap();
    writeln!(specs, "def emptyRuleBytes : List Nat := {}", format_nat_list(&EMPTY_RULE)).unwrap();
    writeln!(specs, "def protocolVersion1 : List Nat := {}", format_nat_list(&PROTOCOL_VERSION_1)).unwrap();
    writeln!(specs, "def protocolVersion2 : List Nat := {}", format_nat_list(&PROTOCOL_VERSION_2)).unwrap();
    writeln!(specs, "def stmtCoinReveal : Nat := {STATEMENT_COIN_REVEAL}").unwrap();
    writeln!(specs, "def stmtDataReveal : Nat := {STATEMENT_DATA_REVEAL}").unwrap();
    writeln!(specs, "def stmtHold : Nat := {STATEMENT_HOLD}").unwrap();
    writeln!(specs, "def stmtPolicyReveal : Nat := {STATEMENT_POLICY_REVEAL}").unwrap();
    writeln!(specs, "def stmtKnowAction : Nat := {STATEMENT_KNOW_ACTION}").unwrap();
    writeln!(specs, "def stmtKnowPreimage : Nat := {STATEMENT_KNOW_PREIMAGE}").unwrap();
    writeln!(specs, "def stmtVersion1 : Nat := {STATEMENT_VERSION_1}").unwrap();
    writeln!(specs, "def stmtVersion2 : Nat := {STATEMENT_VERSION_2}").unwrap();
    writeln!(specs, "def purposeSpend : Nat := {PURPOSE_SPEND}").unwrap();
    writeln!(specs, "def purposeReveal : Nat := {PURPOSE_REVEAL}").unwrap();
    writeln!(specs, "def purposeRevoke : Nat := {PURPOSE_REVOKE}").unwrap();
    writeln!(specs, "def purposeHold : Nat := {PURPOSE_HOLD}").unwrap();
    writeln!(specs, "def purposePolicySpend : Nat := {PURPOSE_POLICY_SPEND}").unwrap();
    writeln!(specs, "def purposeAction : Nat := {PURPOSE_ACTION}").unwrap();
    writeln!(specs, "def purposePreimage : Nat := {PURPOSE_PREIMAGE}\n").unwrap();

    // Schedule IR types
    specs.push_str(
        "inductive ByteSrc where\n\
         \x20 | const (v : Nat)\n\
         \x20 | pub (k : Nat)\n\
         \x20 | carried (c : Nat)\n\
         \x20 | gated (col gate : Nat)\n\
         \x20 | free\n\
         \x20 | prev (k : Nat)\n\
         \x20 | node (k : Nat)\n\
         \x20 deriving DecidableEq\n\n\
         inductive ByteRun where\n\
         \x20 | constRun (vs : List Nat)\n\
         \x20 | zeroRun (len : Nat)\n\
         \x20 | publicRun (start len : Nat)\n\
         \x20 | carriedRun (start len : Nat)\n\
         \x20 | gatedRun (start gate len : Nat)\n\
         \x20 | freeRun (len : Nat)\n\
         \x20 | prevRun (start len : Nat)\n\
         \x20 | nodeRun (start len : Nat)\n\
         \x20 deriving DecidableEq\n\n\
         def expandRun : ByteRun → List ByteSrc\n\
         \x20 | .constRun vs => vs.map ByteSrc.const\n\
         \x20 | .zeroRun len => List.replicate len (ByteSrc.const 0)\n\
         \x20 | .publicRun s len => (List.range len).map (fun k => ByteSrc.pub (s + k))\n\
         \x20 | .carriedRun s len => (List.range len).map (fun k => ByteSrc.carried (s + k))\n\
         \x20 | .gatedRun s g len => (List.range len).map (fun k => ByteSrc.gated (s + k) g)\n\
         \x20 | .freeRun len => List.replicate len ByteSrc.free\n\
         \x20 | .prevRun s len => (List.range len).map (fun k => ByteSrc.prev (s + k))\n\
         \x20 | .nodeRun s len => (List.range len).map (fun k => ByteSrc.node (s + k))\n\n\
         def expandRuns (rs : List ByteRun) : List ByteSrc :=\n\
         \x20 rs.flatMap expandRun\n\n\
         structure LimbTie where\n\
         \x20 col : Nat\n\
         \x20 hi : Nat\n\
         \x20 lo : Nat\n\
         \x20 deriving DecidableEq\n\n\
         structure CarriedOutSpec where\n\
         \x20 col : Nat\n\
         \x20 gate : Option Nat\n\
         \x20 deriving DecidableEq\n\n\
         structure PermSpec where\n\
         \x20 first : Bool\n\
         \x20 runs : List ByteRun\n\
         \x20 limbTies : List LimbTie\n\
         \x20 prevAt : Option Nat\n\
         \x20 nodeAt : Option Nat\n\
         \x20 output : Option Nat\n\
         \x20 carriedOutput : Option CarriedOutSpec\n\
         \x20 deriving DecidableEq\n\n\
         structure SwitchSpec where\n\
         \x20 bit : Nat\n\
         \x20 nonzero : Nat\n\
         \x20 nonzeroLen : Nat\n\
         \x20 inverse : Nat\n\
         \x20 deriving DecidableEq\n\n\
         structure ConservationSpec where\n\
         \x20 v : Nat\n\
         \x20 remainder : Nat\n\
         \x20 carries : Nat\n\
         \x20 out : Nat\n\
         \x20 fee : Nat\n\
         \x20 deriving DecidableEq\n\n\
         structure OrderingSpec where\n\
         \x20 markerHash : Nat\n\
         \x20 markerPerm : Nat\n\
         \x20 valueAt : Nat\n\
         \x20 nextAt : Nat\n\
         \x20 deriving DecidableEq\n\n\
         structure HashSpan where\n\
         \x20 firstPerm : Nat\n\
         \x20 numBlocks : Nat\n\
         \x20 output : Option Nat\n\
         \x20 carriedOutput : Option CarriedOutSpec\n\
         \x20 deriving DecidableEq\n\n\
         structure StatementSpec where\n\
         \x20 geometry : StatementGeometry\n\
         \x20 perms : List PermSpec\n\
         \x20 hashes : List HashSpan\n\
         \x20 publicConsts : List (Nat × Nat)\n\
         \x20 zeroCarried : List Nat\n\
         \x20 switch : Option SwitchSpec\n\
         \x20 conservation : Option ConservationSpec\n\
         \x20 ordering : Option OrderingSpec\n\
         \x20 deriving DecidableEq\n\n",
    );

    // Emit binding field offsets for each statement
    for (meta, air, _) in &stmt_rows {
        let name = meta.lean_name;
        writeln!(specs, "-- Binding layout offsets for {name}").unwrap();
        for f in meta.binding.layout() {
            writeln!(specs, "def {name}_off_{} : Nat := {}", f.name, f.offset).unwrap();
            writeln!(specs, "def {name}_len_{} : Nat := {}", f.name, f.width).unwrap();
        }

        // Emit PermSpec list
        writeln!(specs, "\ndef {name}Perms : List PermSpec := [").unwrap();
        for (p_idx, perm) in air.perms.iter().enumerate() {
            let ties: Vec<String> = perm
                .limb_ties
                .iter()
                .map(|&(c, hi, lo)| format!("⟨{c}, {hi}, {lo}⟩"))
                .collect();
            let opt = |o: Option<usize>| match o {
                Some(x) => format!("some {x}"),
                None => "none".into(),
            };
            let co = match perm.carried_output {
                Some(co) => format!("some ⟨{}, {}⟩", co.col, opt(co.gate)),
                None => "none".into(),
            };
            let comma = if p_idx + 1 < air.perms.len() { "," } else { "" };
            writeln!(
                specs,
                "  ⟨{}, {}, [{}], {}, {}, {}, {}⟩{comma}",
                perm.first,
                format_perm_runs(&perm.bytes),
                ties.join(", "),
                opt(perm.prev_at),
                opt(perm.node_at),
                opt(perm.output),
                co,
            )
            .unwrap();
        }
        writeln!(specs, "]\n").unwrap();

        // Emit HashSpan list
        let sched = &air.schedule;
        writeln!(specs, "def {name}Hashes : List HashSpan := [").unwrap();
        for (h_idx, hs) in sched.hashes.iter().enumerate() {
            let start = sched.first_perm(h_idx);
            let stop = if h_idx + 1 == sched.hashes.len() {
                air.perms.len()
            } else {
                sched.first_perm(h_idx + 1)
            };
            let opt = |o: Option<usize>| match o {
                Some(x) => format!("some {x}"),
                None => "none".into(),
            };
            let co = match hs.carried_output {
                Some(co) => format!("some ⟨{}, {}⟩", co.col, opt(co.gate)),
                None => "none".into(),
            };
            let comma = if h_idx + 1 < sched.hashes.len() { "," } else { "" };
            writeln!(
                specs,
                "  ⟨{start}, {}, {}, {}⟩{comma}",
                stop - start,
                opt(hs.output),
                co
            )
            .unwrap();
        }
        writeln!(specs, "]\n").unwrap();

        // Emit StatementSpec
        let pconsts: Vec<String> = sched
            .public_consts
            .iter()
            .map(|&(k, v)| format!("({k}, {v})"))
            .collect();
        let zc: Vec<String> = sched.zero_carried.iter().map(|c| c.to_string()).collect();
        let sw = match sched.switch {
            Some(s) => format!("some ⟨{}, {}, {}, {}⟩", s.bit, s.nonzero, s.nonzero_len, s.inverse),
            None => "none".into(),
        };
        let cons = match sched.conservation {
            Some(c) => format!("some ⟨{}, {}, {}, {}, {}⟩", c.v, c.remainder, c.carries, c.out, c.fee),
            None => "none".into(),
        };
        let ord = match air.ordering {
            Some((_, perm, o)) => format!("some ⟨{}, {perm}, {}, {}⟩", o.marker, o.value_at, o.next_at),
            None => "none".into(),
        };
        writeln!(specs, "def {name}Spec : StatementSpec where").unwrap();
        writeln!(specs, "  geometry := {name}Geometry").unwrap();
        writeln!(specs, "  perms := {name}Perms").unwrap();
        writeln!(specs, "  hashes := {name}Hashes").unwrap();
        writeln!(specs, "  publicConsts := [{}]", pconsts.join(", ")).unwrap();
        writeln!(specs, "  zeroCarried := [{}]", zc.join(", ")).unwrap();
        writeln!(specs, "  switch := {sw}").unwrap();
        writeln!(specs, "  conservation := {cons}").unwrap();
        writeln!(specs, "  ordering := {ord}\n").unwrap();
    }

    specs.push_str("end Ghost.Circuits\n");
    std::fs::write(out_dir.join("ScheduleSpecs.lean"), specs).unwrap();
}
