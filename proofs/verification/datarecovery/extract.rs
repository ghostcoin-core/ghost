//! Extract data recovery guards and wire sizes. Replace only translated
//! operands while computing the reviewed residual Rust syntax tree.
use std::{collections::BTreeMap, fmt::Write, fs};
use syn::{
    BinOp, Expr, ExprBinary, ExprIf, ItemConst, Lit, Pat, parse_str,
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
        _ => panic!("expected comparison"),
    }
}
fn numeral(lit: &Lit) -> u64 {
    let Lit::Int(n) = lit else {
        panic!("expected natural number")
    };
    n.base10_parse().unwrap()
}

#[derive(Default)]
struct Projection {
    constants: BTreeMap<String, u64>,
    rules: BTreeMap<&'static str, String>,
}
impl Projection {
    fn bind(&mut self, label: &'static str, body: impl ToString) {
        assert!(
            self.rules.insert(label, body.to_string()).is_none(),
            "extra occurrence of {label}"
        );
    }
    fn addition(&self, e: &Expr) -> (String, u64) {
        match e {
            Expr::Lit(n) => {
                let v = numeral(&n.lit);
                (v.to_string(), v)
            }
            Expr::Path(c) => {
                let key = c.path.get_ident().unwrap().to_string();
                let n = self.constants[&key];
                (n.to_string(), n)
            }
            Expr::Binary(add) if matches!(add.op, BinOp::Add(_)) => {
                let (l, x) = self.addition(&add.left);
                let (r, y) = self.addition(&add.right);
                (format!("{l} + {r}"), x.checked_add(y).unwrap())
            }
            _ => panic!("expected width"),
        }
    }

    fn guard(&mut self, e: &mut ExprBinary, name: &'static str, left: &str, right: &str, original: &str) {
        self.bind(name, format!("decide ({left} {} {right})", cmp(&e.op)));
        *e = parse_str(original).unwrap();
    }

    fn render(&self) -> String {
        let mut out = String::from("import RecoveryLinks\n\nnamespace Ghost.DataRecovery\n\n");
        let layout = [
            ("capacity", ": Nat"),
            ("full", "(last : Nat) : Bool"),
            ("pops", "(size keep : Nat) : Bool"),
            ("purposeSlot", "(p : Nat)"),
            ("through", "(height target : Nat) : Bool"),
            ("selected", "(height target : Nat) : Bool"),
            ("restart", "(tree pos : Nat) : Bool"),
            ("checkNetwork", "(network prior height base : Nat) : Bool"),
            ("revealCode", ": Nat"),
            ("revokeCode", ": Nat"),
            ("spendSize", ": Nat"),
            ("commitSize", ": Nat"),
        ];
        assert_eq!(self.rules.len(), layout.len());
        for (k, params) in layout {
            writeln!(out, "def {k} {params} := {}", self.rules[k]).unwrap();
        }
        out.push_str("\nend Ghost.DataRecovery\n");
        out
    }
}

impl VisitMut for Projection {
    fn visit_item_const_mut(&mut self, c: &mut ItemConst) {
        let name = c.ident.to_string();
        match name.as_str() {
            "NOTE_V2_PLAINTEXT_BYTES"
            | "CAPSULE_BYTES"
            | "NOTE_PLAINTEXT_BYTES"
            | "NOTE_NONCE_BYTES"
            | "NOTE_TAG_BYTES"
            | "NOTE_BYTES"
            | "SALT_BYTES" => {
                let (_, number) = self.addition(&c.expr);
                assert!(self.constants.insert(name, number).is_none());
            }
            "NO_POSITION" => {
                let Expr::Binary(sub) = &*c.expr else {
                    panic!("capacity subtraction")
                };
                assert!(matches!(sub.op, BinOp::Sub(_)) && *sub.right == expression("1"));
                let Expr::Paren(p) = &*sub.left else {
                    panic!("capacity expression")
                };
                let Expr::Binary(shift) = &*p.expr else {
                    panic!("capacity shift")
                };
                assert!(matches!(shift.op, BinOp::Shl(_)) && *shift.left == expression("1"));
                let Expr::Lit(exp) = &*shift.right else {
                    panic!("bit count")
                };
                self.bind("capacity", format!("2^{} - 1", numeral(&exp.lit)));
                *c.expr = expression("(1 << 40) - 1");
            }
            "COMMIT_BYTES" => {
                let (expr, _) = self.addition(&c.expr);
                self.bind("commitSize", expr);
                *c.expr = expression("4 + 4 + 32 + NOTE_BYTES + SALT_BYTES");
            }
            _ => visit_mut::visit_item_const_mut(self, c),
        }
    }

    fn visit_expr_if_mut(&mut self, node: &mut ExprIf) {
        if let Expr::Binary(e) = &mut *node.cond
            && *e.left == expression("height")
            && *e.right == expression("tree_height")
        {
            self.guard(e, "selected", "height", "target", "height == tree_height");
            self.visit_block_mut(&mut node.then_branch);
            if let Some((_, other)) = &mut node.else_branch {
                self.visit_expr_mut(other);
            }
            return;
        }
        visit_mut::visit_expr_if_mut(self, node);
    }

    fn visit_expr_binary_mut(&mut self, e: &mut ExprBinary) {
        if *e.left == expression("last as u64") && *e.right == expression("NO_POSITION") {
            self.guard(e, "full", "last", "capacity", "last as u64 > NO_POSITION");
        } else if *e.left == expression("self.markers.len()") && *e.right == expression("keep") {
            self.guard(e, "pops", "size", "keep", "self.markers.len() > keep");
        } else if *e.left == expression("height") && *e.right == expression("tree_height") {
            self.guard(e, "through", "height", "target", "height <= tree_height");
        } else if *e.left == expression("*position as usize") {
            let Expr::Lit(n) = &*e.right else { panic!("offset") };
            assert!(matches!(e.op, BinOp::Sub(_)));
            self.bind("purposeSlot", format!("p - {}", numeral(&n.lit)));
            *e.right = expression("1");
        } else if *e.left == expression("bytes.len()") && matches!(*e.right, Expr::Binary(_)) {
            assert!(matches!(e.op, BinOp::Eq(_)));
            self.bind("spendSize", self.addition(&e.right).0);
            *e.right = expression("1 + 20");
        } else if let (Expr::Binary(a), Expr::Binary(b)) = (&*e.left, &*e.right)
            && *a.left == expression("record.position")
            && *a.right == expression("0")
            && *b.left == expression("record.tree_index")
            && *b.right == expression("0")
        {
            assert!(matches!(e.op, BinOp::And(_)));
            self.bind(
                "restart",
                format!("decide (pos {} 0) && decide (tree {} 0)", cmp(&a.op), cmp(&b.op)),
            );
            *e = parse_str("record.position == 0 && record.tree_index != 0").unwrap();
        } else if let (Expr::Binary(a), Expr::Binary(b)) = (&*e.left, &*e.right)
            && *a.left == expression("chain.network()")
            && *a.right == expression("self.network")
            && *b.left == expression("tree_height")
            && *b.right == expression("self.from.height")
        {
            assert!(matches!(e.op, BinOp::Or(_)));
            self.bind(
                "checkNetwork",
                format!(
                    "decide (network {} prior) || decide (height {} base)",
                    cmp(&a.op),
                    cmp(&b.op)
                ),
            );
            *e = parse_str("chain.network() != self.network || tree_height < self.from.height").unwrap();
        } else {
            visit_mut::visit_expr_binary_mut(self, e);
        }
    }

    fn visit_arm_mut(&mut self, arm: &mut syn::Arm) {
        for (variant, rule, canonical) in [
            ("DataPurpose::Reveal", "revealCode", 1),
            ("DataPurpose::Revoke", "revokeCode", 2),
        ] {
            if *arm.body == expression(variant) {
                let Pat::Lit(n) = &mut arm.pat else {
                    panic!("purpose label")
                };
                self.bind(rule, numeral(&n.lit));
                n.lit = parse_str(&canonical.to_string()).unwrap();
                return;
            }
        }
        visit_mut::visit_arm_mut(self, arm);
    }
}

fn main() {
    let mut projector = Projection::default();
    let mut residual = String::new();
    for name in [
        "api",
        "marker_api",
        "markers",
        "paths",
        "links",
        "data",
        "refresh",
        "logs",
        "once",
    ] {
        let text = fs::read_to_string(format!("{name}.rs")).unwrap();
        let mut syntax = syn::parse_file(&text).unwrap();
        if name != "once" {
            projector.visit_file_mut(&mut syntax);
        }
        writeln!(residual, "{name} {syntax:?}").unwrap();
    }
    fs::write("Residual.txt", residual).unwrap();
    fs::write("ExtractedData.lean", projector.render()).unwrap();
}
