//! Read the fixed-width copy plan, scalar rules, public preparation
//! guards, destinations and ordered leaf operands. No digest evaluation.
use std::{collections::BTreeMap, fs};
use syn::{BinOp, Block, Expr, ExprBinary, ImplItem, Item, Lit, Stmt, parse_str};

fn expr(text: &str) -> Expr {
    parse_str(text).expect("reviewed expression")
}

fn stmt(block: &Block, i: usize) -> &Expr {
    match &block.stmts[i] {
        Stmt::Expr(e, _) => e,
        Stmt::Local(l) => &l.init.as_ref().unwrap().expr,
        _ => panic!("expected statement {i}"),
    }
}

fn call(x: &Expr) -> &syn::ExprCall {
    let Expr::Call(c) = x else { panic!("call") };
    c
}

fn method<'a>(x: &'a Expr, name: &str) -> &'a syn::ExprMethodCall {
    let Expr::MethodCall(c) = x else {
        panic!("method {name}")
    };
    assert_eq!(c.method, name);
    c
}

fn condition(x: &Expr) -> &ExprBinary {
    let Expr::If(i) = x else { panic!("if") };
    let Expr::Binary(b) = &*i.cond else {
        panic!("binary")
    };
    b
}

fn comparison(e: &ExprBinary, left: &str, right: &str) -> &'static str {
    assert_eq!(*e.left, expr(left));
    assert_eq!(*e.right, expr(right));
    match e.op {
        BinOp::Gt(_) => ">",
        BinOp::Ge(_) => "≥",
        BinOp::Eq(_) => "=",
        BinOp::Ne(_) => "≠",
        _ => panic!("comparison"),
    }
}

fn uint(e: &Expr) -> u128 {
    let Expr::Lit(k) = e else { panic!("literal") };
    let Lit::Int(value) = &k.lit else {
        panic!("integer")
    };
    value.base10_parse().unwrap()
}

fn array(e: &Expr) -> Vec<u8> {
    let Expr::Array(v) = e else { panic!("array") };
    v.elems
        .iter()
        .map(|n| uint(n).try_into().unwrap())
        .collect()
}

fn bytes(b: &[u8]) -> String {
    format!("{b:?}").replace(' ', "")
}

#[derive(Default)]
struct Unit {
    constants: BTreeMap<String, Expr>,
    functions: BTreeMap<String, Block>,
}

impl Unit {
    fn load(&mut self, path: &str) {
        let file = syn::parse_file(&fs::read_to_string(path).unwrap()).unwrap();
        for item in file.items {
            match item {
                Item::Const(c) if c.ident != "_" => {
                    assert!(
                        self.constants
                            .insert(c.ident.to_string(), *c.expr)
                            .is_none()
                    );
                }
                Item::Fn(f) => {
                    assert!(
                        self.functions
                            .insert(f.sig.ident.to_string(), *f.block)
                            .is_none()
                    );
                }
                Item::Impl(i) => {
                    let syn::Type::Path(t) = &*i.self_ty else {
                        panic!("impl")
                    };
                    let name = t.path.get_ident().unwrap();
                    for part in i.items {
                        if let ImplItem::Fn(f) = part {
                            let id = format!("{name}.{}", f.sig.ident);
                            assert!(self.functions.insert(id, f.block).is_none());
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn size(&self, e: &Expr) -> u128 {
        match e {
            Expr::Lit(_) => uint(e),
            Expr::Paren(p) => self.size(&p.expr),
            Expr::Path(p) => self.size(&self.constants[&p.path.get_ident().unwrap().to_string()]),
            Expr::MethodCall(m)
                if m.method == "len" && *m.receiver == expr("SALTED_COMMIT_FORMAT_VERSION") =>
            {
                array(&self.constants["SALTED_COMMIT_FORMAT_VERSION"]).len() as u128
            }
            Expr::Binary(b) => {
                let (x, y) = (self.size(&b.left), self.size(&b.right));
                match b.op {
                    BinOp::Add(_) => x.checked_add(y),
                    BinOp::Sub(_) => x.checked_sub(y),
                    BinOp::Shl(_) => x.checked_shl(y.try_into().unwrap()),
                    _ => panic!("width operator"),
                }
                .unwrap()
            }
            _ => panic!("width"),
        }
    }

    fn writer(&self) {
        let b = &self.functions["salted_commit_data"];
        let Expr::Repeat(rep) = stmt(b, 0) else {
            panic!("output buffer")
        };
        let mut remaining = self.size(&rep.len);
        let mut copies = Vec::new();
        assert_eq!(b.stmts.len(), 11);
        for (i, name) in [(1, "version"), (3, "f"), (5, "s"), (7, "n"), (9, "rest")] {
            let width = if i == 9 {
                remaining
            } else {
                let split = method(stmt(b, i), "split_at_mut");
                assert_eq!(*split.receiver, expr(if i == 1 { "out" } else { "rest" }));
                let Stmt::Local(local) = &b.stmts[i] else {
                    panic!("split")
                };
                let syn::Pat::Tuple(t) = &local.pat else {
                    panic!("tuple")
                };
                assert_eq!(t.elems.len(), 2);
                for (field, target) in t.elems.iter().zip([name, "rest"]) {
                    let syn::Pat::Ident(x) = field else {
                        panic!("binding")
                    };
                    assert_eq!(x.ident, target);
                }
                self.size(&split.args[0])
            };
            remaining = remaining.checked_sub(width).unwrap();
            let dst = method(stmt(b, if i == 9 { i } else { i + 1 }), "copy_from_slice");
            assert_eq!(*dst.receiver, expr(name));
            let src = operand(
                &dst.args[0],
                &[
                    ("&SALTED_COMMIT_FORMAT_VERSION", "rustVersion"),
                    ("fingerprint.as_bytes()", "p.fp"),
                    ("salt.as_bytes()", "p.salt"),
                    ("note", "p.note"),
                    ("tag", "p.tag"),
                ],
            );
            copies.push(format!("({width},{src})"));
        }
        println!(
            "def rustCopies (p : Parts) : Copies :=\n  [{}]",
            copies.join(",")
        );
        println!("def rustPayload (p : Parts) := flatten (rustCopies p)");
    }

    fn slices(&mut self) {
        let b = &self.functions["salted_commit_note"];
        let Stmt::Item(Item::Const(c)) = &b.stmts[0] else {
            panic!("START")
        };
        self.constants
            .insert(c.ident.to_string(), (*c.expr).clone());
        let index = &method(&method(stmt(b, 1), "expect").receiver, "try_into").receiver;
        let range = slice(index, "payload");
        let lo = self.size(range.start.as_ref().unwrap());
        let hi = self.size(range.end.as_ref().unwrap());
        println!("def rustNote (w : Wire) := piece w {lo} {hi}");
        let b = &self.functions["Amount.to_bytes"];
        let Expr::Repeat(out) = stmt(b, 0) else {
            panic!("word")
        };
        assert_eq!(uint(&out.expr), 0);
        let copy = method(stmt(b, 1), "copy_from_slice");
        assert_eq!(copy.args[0], expr("&self.0.to_be_bytes()"));
        let range = slice(&copy.receiver, "out");
        assert!(range.end.is_none());
        let offset = self.size(range.start.as_ref().unwrap());
        let width = self.size(&out.len).checked_sub(offset).unwrap();
        assert_eq!(width, 16);
        let max = self.size(&self.constants["V_MAX"]);
        let reserve = self.size(&self.constants["DATA_RESERVE_WEI"]);
        let cap = comparison(
            condition(stmt(&self.functions["Amount.new"], 0)),
            "wei",
            "V_MAX",
        );
        let fee = comparison(
            condition(stmt(&self.functions["check_data_commit_value"], 0)),
            "value",
            "DATA_RESERVE_WEI",
        );
        println!("def rustMax : Nat := {max}\ndef rustReserve : Nat := {reserve}");
        println!("def rustAmount (v : Nat) := decide (¬(v {cap} rustMax))");
        println!("def rustData (v : Nat) := decide (v {fee} rustReserve)");
        println!("def rustWord (v : Nat) := List.replicate {offset} 0 ++ fixed {width} v");
    }

    fn prepare(&self) {
        for (prefix, label, entry, amount, wire) in [
            (
                "PreparedCoinCommit",
                "Coin",
                "COIN_COMMIT_ENTRY",
                "self.amount",
                "&self.payload",
            ),
            (
                "PreparedDataCommit",
                "Data",
                "DATA_COMMIT_ENTRY",
                "self.value()",
                "self.payload()",
            ),
        ] {
            let funding = call(stmt(&self.functions[&format!("{prefix}.funding")], 0));
            assert_eq!(funding.args[1], expr(entry));
            assert_eq!(funding.args[2], expr(amount));
            assert_eq!(funding.args[3], expr(wire));
            let address = array(&self.constants[entry]);
            assert_eq!(address.len(), 20);
            let hex: String = address.iter().map(|b| format!("{b:02x}")).collect();
            println!("def rust{label}Entry : Nat := 0x{hex}");
        }
        let data = &self.functions["prepare_fingerprint"];
        let coin = &self.functions["prepare_coin_commit"];
        let empty = comparison(condition(stmt(coin, 0)), "amount.wei()", "0");
        let cg = reserved(condition(stmt(coin, 5)));
        let dg = reserved(condition(stmt(data, 4)));
        let Expr::Struct(init) = stmt(coin, 8) else {
            panic!("prepared")
        };
        let payload = expr("salted_commit_data(&commit.fingerprint, &commit.salt, &note, &tag)");
        assert_eq!(init.fields[2].expr, payload);
        assert_eq!(*stmt(data, 7), payload);
        let reserve = method(
            stmt(&self.functions["PreparedDataCommit.value"], 0),
            "expect",
        );
        assert_eq!(*reserve.receiver, expr("Amount::new(DATA_RESERVE_WEI)"));
        println!(
            "def rustPrepare (k : Kind) (p : Parts) (v : Nat) : Option Body :=
  match k with
  | .coinV2 =>
    if !rustAmount v || decide (v {empty} 0) then none
    else if {cg} then none
    else some ⟨rustCoinEntry, v, rustPayload p⟩
  | .dataV2 =>
    if {dg} then none
    else some ⟨rustDataEntry, rustReserve, rustPayload p⟩"
        );
    }

    fn leaf(&self) {
        println!(
            "def rustLeaf (K : Hash) (k : Kind) (p : Parts) (v : Nat) : Digest :=\n  match k with"
        );
        for (name, i, kind) in [("coin", 0, "coinV2"), ("data", 1, "dataV2")] {
            let block = &self.functions[&format!("salted_{name}_commitment")];
            let q = call(&call(stmt(block, i)).args[0]);
            assert_eq!(*q.func, expr("hash::k"));
            let Expr::Path(path) = &q.args[0] else {
                panic!("label")
            };
            let Expr::Lit(l) = &self.constants[&path.path.get_ident().unwrap().to_string()] else {
                panic!("tag")
            };
            let Lit::Str(text) = &l.lit else {
                panic!("str")
            };
            let tag = match &*text.value() {
                "ghost/coin-commitment/v1" => "nodeCoinTag",
                "ghost/data-commitment/v1" => "nodeDataTag",
                _ => panic!("tag"),
            };
            let Expr::Reference(r) = &q.args[1] else {
                panic!("parts")
            };
            let Expr::Array(a) = &*r.expr else {
                panic!("array")
            };
            let mut operands = vec![tag.to_owned()];
            for field in &a.elems {
                let operand = if field == &expr("&COIN_V2") {
                    bytes(&array(&self.constants["COIN_V2"]))
                } else if field == &expr("&DATA_V2") {
                    bytes(&array(&self.constants["DATA_V2"]))
                } else {
                    operand(
                        field,
                        &[
                            ("fingerprint.as_bytes()", "p.fp"),
                            ("&amount.to_bytes()", "rustWord v"),
                            ("&reserve", "rustWord rustReserve"),
                        ],
                    )
                    .to_owned()
                };
                operands.push(operand);
            }
            println!("  | .{kind} => K ({})", operands.join(" ++ "));
        }
    }
}

fn operand<'a>(e: &Expr, choices: &[(&str, &'a str)]) -> &'a str {
    choices
        .iter()
        .find(|(pattern, _)| e == &expr(pattern))
        .expect("unsupported operand")
        .1
}

fn slice<'a>(e: &'a Expr, source: &str) -> &'a syn::ExprRange {
    let Expr::Index(index) = e else {
        panic!("slice")
    };
    assert_eq!(*index.expr, expr(source));
    let Expr::Range(r) = &*index.index else {
        panic!("range")
    };
    assert!(matches!(r.limits, syn::RangeLimits::HalfOpen(_)));
    r
}

fn reserved(e: &ExprBinary) -> String {
    let op = match e.op {
        BinOp::Or(_) => "||",
        BinOp::And(_) => "&&",
        _ => panic!("reserved"),
    };
    assert_eq!(*e.left, expr("commit.fingerprint.as_bytes() == &[0; 32]"));
    assert_eq!(*e.right, expr("tag == ZERO_TAG"));
    format!("!nonzero p.fp {op} !nonzero p.tag")
}

fn main() {
    let mut unit = Unit::default();
    unit.load("native.rs");
    unit.load("prepare.rs");
    let version = bytes(&array(&unit.constants["SALTED_COMMIT_FORMAT_VERSION"]));
    let width = unit.size(&unit.constants["SALTED_COMMIT_DATA_BYTES"]);
    println!("import BodyTypes\nnamespace Ghost.CommitBody\nopen Opening\n");
    println!("def rustVersion : Wire := {version}\ndef rustSize : Nat := {width}");
    unit.writer();
    unit.slices();
    unit.prepare();
    unit.leaf();
    println!("end Ghost.CommitBody");
}
