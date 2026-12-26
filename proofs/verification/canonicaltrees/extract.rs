//! Turn a small, reviewed subset of syn syntax into Lean. Residual
//! syntax includes the operands and surrounding loops in their context.
use std::{collections::BTreeMap, fmt::Write, fs};
use syn::{
    BinOp, Expr, ExprBinary, ExprMethodCall, ItemConst, Lit, parse_str,
    visit_mut::{self, VisitMut},
};

fn expression(text: &str) -> Expr {
    parse_str(text).unwrap()
}
fn cmp(op: &BinOp) -> &'static str {
    match op {
        BinOp::Eq(_) => "=",
        BinOp::Ne(_) => "≠",
        BinOp::Lt(_) => "<",
        BinOp::Le(_) => "≤",
        BinOp::Gt(_) => ">",
        BinOp::Ge(_) => "≥",
        _ => panic!("unsupported comparison"),
    }
}

fn numeral(e: &Expr) -> u64 {
    let Expr::Lit(n) = e else { panic!("literal") };
    let Lit::Int(k) = &n.lit else { panic!("integer") };
    assert!(k.suffix().is_empty());
    k.base10_parse().unwrap()
}

fn power(e: &Expr) -> String {
    let Expr::Binary(b) = e else { panic!("power") };
    assert!(matches!(b.op, BinOp::Shl(_)) && numeral(&b.left) == 1);
    format!("2^{}", numeral(&b.right))
}

#[derive(Default)]
struct Projection {
    index: bool,
    rules: BTreeMap<&'static str, Vec<String>>,
}

impl Projection {
    fn bind(&mut self, name: &'static str, value: impl ToString) {
        self.rules.entry(name).or_default().push(value.to_string());
    }

    fn render(&self) -> String {
        let mut out = String::from("import TreeShared\n\nnamespace Ghost.CanonicalTrees\n\n");
        let layout = [
            ("depth", ": Nat", 1),
            ("capacity", ": Nat", 1),
            ("sentinelLimit", ": Nat", 1),
            ("defaultWindow", ": Nat", 1),
            ("fill", "(n : Nat)", 1),
            ("lowBound", "(base linked : Nat)", 1),
            ("highBound", "(tip other : Nat)", 1),
            ("keepOld", "(other ours : Nat)", 1),
            ("tailStart", "(base tip size : Nat)", 1),
            ("remember", "(h floor : Nat)", 2),
            ("changed", "(coins markers : Nat)", 1),
            ("sameCount", "(actual expected : Nat)", 1),
            ("afterSnapshot", "(snapshot : Nat)", 2),
            ("missingList", "(got want : Nat)", 1),
            ("reusable", "(leaves : Nat)", 1),
            ("coinDiff", "(coin header : Nat)", 1),
            ("indexDiff", "(index header : Nat)", 1),
            ("markerDiff", "(marker header : Nat)", 1),
        ];
        assert_eq!(self.rules.len(), layout.len());
        for (name, params, count) in layout {
            let values = &self.rules[name];
            assert_eq!(values.len(), count, "occurrences of {name}");
            assert!(values.iter().all(|v| v == &values[0]), "inconsistent uses of {name}");
            writeln!(out, "def {name} {params} := {}", values[0]).unwrap();
        }
        out.push_str("\nend Ghost.CanonicalTrees\n");
        out
    }
}

impl VisitMut for Projection {
    fn visit_item_const_mut(&mut self, c: &mut ItemConst) {
        match (self.index, c.ident.to_string().as_str()) {
            (false, "TREE_DEPTH") => {
                self.bind("depth", numeral(&c.expr));
                *c.expr = expression("32");
            }
            (false, "TAIL_HEADERS") => {
                self.bind("defaultWindow", numeral(&c.expr));
                *c.expr = expression("64");
            }
            (true, "TREE_POSITIONS") => {
                self.bind("capacity", power(&c.expr));
                *c.expr = expression("1 << 32");
            }
            (true, "NO_POSITION") => {
                let Expr::Binary(b) = &*c.expr else { panic!("sentinel") };
                let Expr::Paren(value) = &*b.left else {
                    panic!("position range")
                };
                assert!(matches!(b.op, BinOp::Sub(_)));
                self.bind(
                    "sentinelLimit",
                    format!("{} - {}", power(&value.expr), numeral(&b.right)),
                );
                *c.expr = expression("(1 << 40) - 1");
            }
            _ => visit_mut::visit_item_const_mut(self, c),
        }
    }

    fn visit_expr_binary_mut(&mut self, e: &mut ExprBinary) {
        if self.index {
            return;
        }
        for (name, l, op, r, left, right) in [
            ("fill", "self.count", "==", "TREE_POSITIONS", "n", "capacity"),
            ("keepOld", "theirs", "<=", "ours", "other", "ours"),
            ("remember", "height", ">", "checkpoint", "h", "floor"),
            (
                "sameCount",
                "blocks.len() as u64",
                "==",
                "to - ancestor",
                "actual",
                "expected",
            ),
            (
                "missingList",
                "answer.later_blocks.len() as u64",
                "!=",
                "expected",
                "got",
                "want",
            ),
            ("coinDiff", "coin_root", "!=", "roots.coin_tree_root", "coin", "header"),
            (
                "indexDiff",
                "self.index.root()",
                "!=",
                "roots.coin_lookup_root",
                "index",
                "header",
            ),
            (
                "markerDiff",
                "self.markers.root()",
                "!=",
                "roots.coin_marker_root",
                "marker",
                "header",
            ),
        ] {
            if *e.left == expression(l) && *e.right == expression(r) {
                self.bind(name, format!("decide ({left} {} {right})", cmp(&e.op)));
                e.op = parse_str(op).unwrap();
                return;
            }
        }
        if *e.left == expression("!block.coin_leaves.is_empty()")
            && *e.right == expression("!block.appended.is_empty()")
        {
            let op = match e.op {
                BinOp::Or(_) => "||",
                BinOp::And(_) => "&&",
                _ => panic!("logical connective"),
            };
            self.bind("changed", format!("decide (coins ≠ 0) {op} decide (markers ≠ 0)"));
            e.op = parse_str("||").unwrap();
        } else if *e.left == expression("snapshot") && matches!(e.op, BinOp::Add(_)) {
            self.bind("afterSnapshot", format!("snapshot + {}", numeral(&e.right)));
            *e.right = expression("1");
        } else {
            visit_mut::visit_expr_binary_mut(self, e);
        }
    }

    fn visit_expr_method_call_mut(&mut self, e: &mut ExprMethodCall) {
        if self.index {
            return;
        }
        if e.method == "filter" && *e.receiver == expression("previous_coin_root") && e.args.len() == 1 {
            let condition = expression("|_| block.coin_leaves.is_empty()");
            let relation = if e.args[0] == condition {
                "="
            } else {
                assert_eq!(e.args[0], expression("|_| !block.coin_leaves.is_empty()"));
                "≠"
            };
            self.bind("reusable", format!("decide (leaves {relation} 0)"));
            e.args[0] = condition;
            return;
        }
        if e.args.len() == 1 && e.turbofish.is_none() && (e.method == "min" || e.method == "max") {
            for (name, object, argument, canonical, args) in [
                (
                    "lowBound",
                    "self.checkpoint_height",
                    "proof.linked_from()",
                    "max",
                    "base linked",
                ),
                ("highBound", "tip", "proof.tip_height()", "min", "tip other"),
                (
                    "tailStart",
                    "self.checkpoint_height",
                    "to.saturating_sub(self.window)",
                    "max",
                    "base (tip - size)",
                ),
            ] {
                if *e.receiver == expression(object) && e.args[0] == expression(argument) {
                    self.bind(name, format!("{} {args}", e.method));
                    e.method = parse_str(canonical).unwrap();
                    return;
                }
            }
        }
        visit_mut::visit_expr_method_call_mut(self, e);
    }
}

fn main() {
    let mut projector = Projection::default();
    let mut residual = String::new();
    for name in ["canonical", "index", "headers"] {
        let mut syntax = syn::parse_file(&fs::read_to_string(format!("{name}.rs")).unwrap()).unwrap();
        if name != "headers" {
            projector.index = name == "index";
            projector.visit_file_mut(&mut syntax);
        }
        writeln!(residual, "{name} {syntax:?}").unwrap();
    }
    fs::write("Residual.txt", residual).unwrap();
    fs::write("ExtractedTree.lean", projector.render()).unwrap();
}
