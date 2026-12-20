//! Check the link from the ordinary v2 evaluator to the amount proof.
//! Use its symbolic assertions and actual periodic table. In particular,
//! testing the honest witness generator alone would not cover other traces.

use super::{BaseAir, F};
use crate::binding::Binding;
use crate::stark::Statement;
use core::fmt::Write;
use p3_air::symbolic::{
    AirLayout, BaseEntry, BaseLeaf, SymbolicExpression, SymbolicVariable, get_symbolic_constraints,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32};

type Expr = SymbolicExpression<F>;

fn same(a: &Expr, b: &Expr) -> bool {
    use BaseLeaf::*;
    use p3_air::symbolic::SymbolicExpr::*;
    match (a, b) {
        (Leaf(Variable(x)), Leaf(Variable(y))) => x.entry == y.entry && x.index == y.index,
        (Leaf(Constant(x)), Leaf(Constant(y))) => x == y,
        (Leaf(IsFirstRow), Leaf(IsFirstRow)) | (Leaf(IsTransition), Leaf(IsTransition)) => true,
        (Add { x, y, .. }, Add { x: u, y: v, .. })
        | (Sub { x, y, .. }, Sub { x: u, y: v, .. })
        | (Mul { x, y, .. }, Mul { x: u, y: v, .. }) => same(x, u) && same(y, v),
        _ => false,
    }
}

fn var(entry: BaseEntry, index: usize) -> Expr {
    Expr::Leaf(BaseLeaf::Variable(SymbolicVariable::new(entry, index)))
}

fn col(i: usize) -> Expr {
    var(BaseEntry::Main { offset: 0 }, i)
}

fn num(n: u32) -> Expr {
    Expr::Leaf(BaseLeaf::Constant(F::from_u32(n)))
}

// The bit columns start at 2633. Byte zero's low bit comes first.
fn byte(i: usize) -> Expr {
    (0..8).rev().fold(num(0), |x, k| x.clone() + x + col(2633 + 8 * i + k))
}

// The only operations admitted *within* either side are natural addition
// and multiplication. Reduce the whole side modulo the field order.
fn lean(e: &Expr) -> String {
    match e {
        Expr::Leaf(BaseLeaf::Variable(v)) => match v.entry {
            BaseEntry::Main { offset: 0 } => format!("v {}", v.index),
            BaseEntry::Public => format!("p {}", v.index),
            _ => panic!("not a current or public value"),
        },
        Expr::Leaf(BaseLeaf::Constant(k)) => k.as_canonical_u32().to_string(),
        Expr::Add { x, y, .. } => format!("({} + {})", lean(x), lean(y)),
        Expr::Mul { x, y, .. } => format!("({} * {})", lean(x), lean(y)),
        _ => panic!("unexpected term in amount equality"),
    }
}

fn equations(assertions: &[Expr]) -> String {
    let mut text = String::from(
        "-- Extracted from the six first-row amount equalities by the Rust evaluator test.\nnamespace Ghost\n\nstructure Equations (p v : Nat → Nat) : Prop where\n",
    );
    for (j, constraint) in assertions.iter().enumerate() {
        let Expr::Mul { x: sel, y, .. } = constraint else {
            panic!("expected a gated assertion")
        };
        assert!(matches!(&**sel, Expr::Leaf(BaseLeaf::IsFirstRow)));
        let Expr::Sub { x: lhs, y: rhs, .. } = &**y else {
            panic!("expected an equality")
        };
        writeln!(
            text,
            "  limb{j} : {} % {} =\n    {} % {}",
            lean(lhs),
            F::ORDER_U32,
            lean(rhs),
            F::ORDER_U32
        )
        .unwrap();
    }
    text.push_str("\nend Ghost\n");
    text
}

#[test]
fn ordinary_amount_constraints_match_the_checked_equations() {
    let air = Statement::CoinRevealV2.air();
    let all = get_symbolic_constraints(&air, AirLayout::from_air(&air));
    let periods = air.periodic_columns();
    assert_eq!((air.height(), air.width(), air.num_public_values()), (2048, 3890, 655));
    assert_eq!(F::ORDER_U32, 2013265921);
    assert_eq!(Binding::CoinRevealV2.offset("out"), 163);
    assert_eq!(Binding::CoinRevealV2.offset("fee"), 195);

    let require = |expected: Expr| {
        assert!(all.iter().any(|e| same(e, &expected)), "missing assertion {expected:?}");
    };
    let boolean = |x: Expr| require(x.clone() * (x - num(1)));
    let periodic = |i| var(BaseEntry::Periodic, i);
    let at = |i: usize, r: usize| {
        assert_eq!(periods[i].len(), 2048);
        periods[i][r]
    };
    let first = Expr::Leaf(BaseLeaf::IsFirstRow);

    // The two 32-byte private amount words start at block byte 59.
    // Check every bit, each high byte and both groups of six limb ties.
    for k in 0..256 {
        boolean(col(2633 + 8 * 59 + k));
    }
    for (row, selector, base) in [(120, 280, 3802), (984, 286, 3808)] {
        assert_eq!(at(selector, row), F::ONE);
        for i in 59..79 {
            assert_eq!(at(i, row), F::ONE);
            assert_eq!(at(136 + i, row), F::ZERO);
            require(periodic(i) * byte(i) - periodic(136 + i));
        }
        for j in 0..6 {
            let pair = byte(89 - 2 * j) * num(256) + byte(90 - 2 * j);
            require(periodic(selector) * (pair - col(base + j)));
            require(
                Expr::Leaf(BaseLeaf::IsTransition) * (var(BaseEntry::Main { offset: 1 }, base + j) - col(base + j)),
            );
        }
    }
    for offset in [163, 195] {
        for i in 0..20 {
            require(first.clone() * var(BaseEntry::Public, offset + i));
        }
    }
    for i in 0..5 {
        let a = col(3814 + 2 * i);
        let b = col(3815 + 2 * i);
        boolean(a.clone());
        boolean(b.clone());
        require(a * b);
    }

    assert_eq!(all.len(), 5898);
    let actual = equations(&all[5892..]);
    assert_eq!(actual, include_str!("../../verification/RevealEquations.lean"));
}
