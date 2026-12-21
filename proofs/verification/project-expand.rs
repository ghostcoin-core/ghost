// Read the real expansion evaluator in temporary copies of both libraries.
use super::hint_check::evaluate;
use super::*;
use crate::layers::LayerShape;
use crate::layers::circuit::Circuit;
use crate::layers::tables::{Table, TableAir, table_airs_with_ml, table_traces};
use crate::mldsa::native::{N, Q};
use crate::mldsa::tables::{EXPAND_LANES, EXPAND_ROWS, MlTable, lane_ef};
use p3_lookup::InteractionSymbolicBuilder;

fn fixed(i: usize) -> Expr {
    var(BaseEntry::Preprocessed { offset: 0 }, i)
}

fn sum(start: usize, n: usize) -> Expr {
    (0..n).fold(num(0), |a, i| a + col(start + i) * num(1 << i))
}

fn check_bit(e: &Expr, x: Expr) {
    assert!(same(e, &(x.clone() * (x - num(1)))));
}

// Abbreviate exact bit sums and the running state, retaining signed expressions.
fn term(e: &Expr, j: usize, index: &Expr, done: &Expr) -> String {
    let pairs = [
        ("count", index.clone()),
        ("done", done.clone()),
        ("low d", sum(24 * j, 13)),
        ("top d 8", col(192 + 15 * j + 8)),
        ("d.nz", col(192 + 15 * j + 9)),
        ("d.inv", col(192 + 15 * j + 10)),
        ("d.act", col(192 + 15 * j + 11)),
        ("d.endBit", col(192 + 15 * j + 12)),
        ("d.aux", col(192 + 15 * j + 13)),
        ("d.after", col(192 + 15 * j + 14)),
    ];
    for (name, value) in pairs {
        if same(e, &value) {
            return name.to_string();
        }
    }
    let f = |e| term(e, j, index, done);
    match e {
        Expr::Leaf(BaseLeaf::Constant(c)) => c.as_canonical_u32().to_string(),
        Expr::Add { x, y, .. } => format!("({} + {})", f(x), f(y)),
        Expr::Mul { x, y, .. } => format!("({} * {})", f(x), f(y)),
        Expr::Sub { x, y, .. } => format!("({} - {})", f(x), f(y)),
        _ => panic!("unknown expansion expression"),
    }
}

fn project(builder: &InteractionSymbolicBuilder<F>, pad_aux: u32) -> String {
    let rows = builder.base_constraints();
    assert_eq!(rows.len(), 332);
    assert!(builder.extension_constraints().is_empty());
    assert!(builder.local_interactions().is_empty());
    assert!(builder.exclusive_interactions().is_empty());
    assert!(builder.indexed_reads().is_empty());
    assert!(builder.indexed_tables().is_empty());
    let messages = builder.global_interactions();
    assert_eq!(messages.len(), 13);
    let wire = |n: usize, id: Expr, values: Vec<Expr>, count: Expr| {
        let m = &messages[n];
        assert_eq!(m.fields.len(), 9);
        assert_eq!(m.bus_name, "wire");
        assert_eq!(m.count_weight, 1);
        assert!(same(&m.count, &count));
        assert!(same(&m.fields[0], &id));
        for (a, b) in m.fields[1..].iter().zip(&values) {
            assert!(same(a, b));
        }
        assert!(
            m.fields[values.len() + 1..]
                .iter()
                .all(|x| same(x, &num(0)))
        );
    };
    for (i, row) in rows[..192].iter().enumerate() {
        check_bit(row, col(i));
    }
    let count = col(312);
    let flag = col(313);
    check_bit(&rows[192], flag.clone());
    assert!(same(&rows[193], &(fixed(4) * count.clone())));
    assert!(same(&rows[194], &(fixed(4) * flag.clone())));
    let mut index = count.clone();
    let mut done = flag.clone();
    let mut body = String::new();
    for j in 0..8 {
        let at = 192 + 15 * j;
        let row = &rows[195 + 17 * j..195 + 17 * (j + 1)];
        let c = |k| col(24 * j + k);
        let t = |k| col(at + k);
        assert!(same(&row[0], &(t(0) - c(13) * c(14))));
        for k in 1..9 {
            assert!(same(&row[k], &(t(k) - t(k - 1) * c(14 + k))));
        }
        check_bit(&row[9], t(9));
        check_bit(&row[10], t(14));
        let mut block = String::new();
        for (k, name) in [
            "lowZero",
            "lowPositive",
            "send",
            "lastZero",
            "lastOne",
            "update",
        ]
        .iter()
        .enumerate()
        {
            writeln!(
                block,
                "  {name} : {} % (modulus : Int) = 0",
                term(&row[k + 11], j, &index, &done)
            )
            .unwrap();
        }
        if j == 0 {
            body = block;
        } else {
            assert_eq!(body, block);
        }
        wire(j, fixed(3) + index.clone(), vec![sum(24 * j, 23)], t(11));
        index = index + t(11);
        done = t(14);
    }
    assert!(same(&rows[331], &(fixed(5) * (num(1) - done.clone()))));
    for k in 0..3 {
        wire(
            8 + k,
            fixed(k),
            (0..4).map(|i| sum(64 * k + 16 * i, 16)).collect(),
            fixed(6),
        );
    }
    wire(11, fixed(7), vec![count, flag], fixed(9));
    wire(12, fixed(8), vec![index, done], fixed(10));
    format!(
        r#"-- Generated from the expansion constraints and wire messages.
import HintValues

namespace Ghost.Expand
open Ghost.Hint

def cutoff : Int := {Q}
def capacity : Nat := {N}
def rowCount : Nat := {EXPAND_ROWS}

structure Cells where
  data : Row
  products : Row
  nz : Int
  inv : Int
  act : Int
  endBit : Int
  aux : Int
  after : Int

def readAt (r : Row) (j : Nat) : Cells :=
  let p := 192 + 15*j
  ⟨fun i => r (24*j+i),fun i => r (p+i),r (p+9),r (p+10),r (p+11),r (p+12),r (p+13),r (p+14)⟩

def low (d : Cells) := packed d.data 0 13
def top (d : Cells) := d.products
def value (d : Cells) := packed d.data 0 23
def bitTest (x : Int) := x*(x-1) % (modulus : Int) = 0

structure Constraints (d : Cells) (count done : Int) : Prop where
  bits : ∀ i < 24, bitTest (d.data i)
  initial : (top d 0 - d.data 13 * d.data 14) % (modulus : Int) = 0
  progress : ∀ i < 8, (top d (i+1) - top d i * d.data (15+i)) % (modulus : Int) = 0
  nonzero : bitTest d.nz
  finished : bitTest d.after
{body}
def index (r : Row) : Nat → Int
  | 0 => r 312
  | j+1 => index r j + (readAt r j).act

def flag (r : Row) : Nat → Int
  | 0 => r 313
  | j+1 => (readAt r j).after

structure RowEquations (r p : Row) : Prop where
  startBit : bitTest (r 313)
  startCount : p 4 * r 312 % (modulus : Int) = 0
  startDone : p 4 * r 313 % (modulus : Int) = 0
  steps : ∀ j < 8, Constraints (readAt r j) (index r j) (flag r j)
  completed : p 5 * (1 - flag r 8) % (modulus : Int) = 0

def candidateMessage (r p : Row) (j : Nat) :=
  ((p 3 + index r j) % (modulus : Int),value (readAt r j),(readAt r j).act)

def lanePart (r : Row) (j i : Nat) := packed r (64*j+16*i) 16
def laneMessage (r p : Row) (j : Nat) := (p j,lanePart r j,p 6)
def beforeMessage (r p : Row) := (p 7,index r 0,flag r 0,p 9)
def afterMessage (r p : Row) := (p 8,index r 8 % (modulus : Int),flag r 8,p 10)

def padAux : Int := {pad_aux}
def padding (i : Nat) : Int :=
  if i = 313 then 1 else if 192 ≤ i ∧ i < 312 then
    if (i-192)%15 = 13 then padAux else if (i-192)%15 = 14 then 1 else 0
  else 0

end Ghost.Expand
"#
    )
}

fn exercise(c: &mut Circuit, rejected: usize) -> Vec<u32> {
    let mut bytes = Vec::new();
    let mut input = Vec::new();
    for i in 0..280 {
        // The top bit of the third byte alternates independently.
        let v = if i < rejected {
            if i % 2 == 0 { Q } else { 8388607 }
        } else {
            match (i - rejected) % 7 {
                0 => Q - 1,
                1 => 0,
                2 => 1,
                3 => 8191,
                4 => 8192,
                5 => Q - 2,
                _ => i as u32 * 997,
            }
        };
        let raw = v | (((i % 2) as u32) << 23);
        bytes.extend_from_slice(&raw.to_le_bytes()[..3]);
        input.push(v);
    }
    let lanes = bytes
        .chunks_exact(8)
        .map(|bytes| c.hint(lane_ef(u64::from_le_bytes(bytes.try_into().unwrap()))))
        .collect();
    let out = c.ml_expand(lanes);
    if rejected <= 24 {
        assert!(c.failure().is_none());
        assert_eq!(out.len(), N);
        for (j, w) in out.iter().enumerate() {
            assert_eq!(w.0, out[0].0 + j as u32);
            assert_eq!(c.base_value(*w).as_canonical_u32(), input[rejected + j]);
        }
    } else {
        assert!(c.failure().is_some());
    }
    input
}

fn traces(builder: &InteractionSymbolicBuilder<F>) -> u32 {
    let mut c = Circuit::new();
    let inputs = [0, 1, 8, 24].map(|skips| exercise(&mut c, skips));
    let air = table_airs_with_ml(&c, &LayerShape::WIDE.fri(), 16)
        .unwrap()
        .into_iter()
        .find(|air| air.table() == Table::Ml(MlTable::Expand))
        .unwrap();
    let prep = air.preprocessed_trace().unwrap();
    let main = table_traces(&c, &[air]).pop().unwrap();
    assert_eq!((prep.width, main.width), (11, 314));
    assert!(prep.values.len() > 11 * EXPAND_ROWS * inputs.len());
    assert_eq!(prep.values.len() / 11, main.values.len() / 314);
    let aux = main.values[314 * EXPAND_ROWS * inputs.len() + 192 + 13];
    let constraints = builder.base_constraints();
    let messages = builder.global_interactions();
    let mut count = 0usize;
    let mut reads = vec![0u32; c.num_wires()];
    crate::mldsa::tables::count_reads(&c, &mut reads);
    for (r, (p, m)) in prep
        .values
        .chunks_exact(11)
        .zip(main.values.chunks_exact(314))
        .enumerate()
    {
        let at = |e| evaluate(e, m, p);
        for e in &constraints {
            assert_eq!(at(e), F::ZERO);
        }
        let entry = r / EXPAND_ROWS;
        if entry >= inputs.len() {
            assert!(p.iter().all(|x| *x == F::ZERO));
            assert_eq!(m[313], F::ONE);
            for (i, cell) in m.iter().enumerate() {
                let expected = if i == 313 {
                    F::ONE
                } else if (192..312).contains(&i) {
                    match (i - 192) % 15 {
                        13 => aux,
                        14 => F::ONE,
                        _ => F::ZERO,
                    }
                } else {
                    F::ZERO
                };
                assert_eq!(*cell, expected);
            }
            assert!(messages.iter().all(|msg| at(&msg.count) == F::ZERO));
            continue;
        }
        let poly = &c.ml.expand[entry];
        let k = r % EXPAND_ROWS;
        if k == 0 {
            count = 0;
        }
        assert_eq!(p[3], F::from_u32(poly.base.0));
        assert_eq!(p[4], F::from_bool(k == 0));
        assert_eq!(p[5], F::from_bool(k + 1 == EXPAND_ROWS));
        assert_eq!(p[6], F::ONE);
        assert_eq!(p[9], F::from_bool(k > 0));
        assert_eq!(p[10], F::from_bool(k + 1 < EXPAND_ROWS));
        assert_eq!(m[312], F::from_usize(count));
        assert_eq!(m[313], F::from_bool(count == N));
        let check_wire = |idx: usize, wire: crate::layers::circuit::Wire| {
            let msg = &messages[idx];
            assert_eq!(at(&msg.count), F::ONE);
            assert_eq!(at(&msg.fields[0]), F::from_u32(wire.0));
            let value = c.value(wire);
            for (e, y) in msg.fields[1..].iter().zip(crate::layers::coeffs(&value)) {
                assert_eq!(at(e), *y);
            }
        };
        for lane in 0..3 {
            check_wire(8 + lane, poly.lanes[3 * k + lane]);
        }
        if k > 0 {
            check_wire(11, poly.chain[k - 1]);
        }
        if k + 1 < EXPAND_ROWS {
            check_wire(12, poly.chain[k]);
        }
        for (i, msg) in messages[..8].iter().enumerate() {
            let v = inputs[entry][8 * k + i];
            let enabled = v < Q && count < N;
            assert_eq!(at(&msg.count), F::from_bool(enabled));
            assert_eq!(at(&msg.fields[1]), F::from_u32(v));
            if enabled {
                let wire = crate::layers::circuit::Wire(poly.base.0 + count as u32);
                check_wire(i, wire);
                assert_eq!(reads[wire.0 as usize], 1);
                count += 1;
            }
        }
        if k + 1 == EXPAND_ROWS {
            assert_eq!(count, N);
        }
    }
    let mut short = Circuit::new();
    exercise(&mut short, 25);
    let m = crate::mldsa::tables::trace(MlTable::Expand, &short, EXPAND_ROWS);
    let last = &m.values[314 * (EXPAND_ROWS - 1)..];
    let mut p = [F::ZERO; 11];
    p[5] = F::ONE;
    assert_ne!(evaluate(&constraints[331], last, &p), F::ZERO);
    aux.as_canonical_u32()
}

#[test]
fn expand_equations() {
    assert_eq!(
        (EXPAND_LANES, EXPAND_ROWS, N, F::ORDER_U32),
        (105, 35, 256, 2013265921)
    );
    let air = TableAir::shape(Table::Ml(MlTable::Expand), 0, 1, 256);
    let layout = AirLayout::from_air(&air);
    assert_eq!((layout.main_width, layout.preprocessed_width), (314, 11));
    let builder = InteractionSymbolicBuilder::<F>::from_air(&air, layout);
    let source = project(&builder, traces(&builder));
    let out = std::path::PathBuf::from(std::env::var_os("GHOST_PROJECTION").unwrap());
    std::fs::write(out.with_file_name("ExpandEquations.lean"), source).unwrap();
}
