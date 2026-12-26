//! Inspect the same Rust public prefixes that are compiled for the fixtures.
//! Preserve short-circuit order and derive bounds, field sources, padding,
//! conditions and error variants. The full excerpts also have a separate pin.
use std::{collections::BTreeMap, fs};
use syn::{BinOp, Block, Expr, ExprIf, ImplItem, Item, Lit, RangeLimits, Stmt, UnOp, parse_str};

fn expr(text: &str) -> Expr {
    parse_str(text).unwrap()
}
fn integer(e: &Expr) -> u128 {
    let Expr::Lit(x) = e else { panic!("literal") };
    let Lit::Int(n) = &x.lit else {
        panic!("integer")
    };
    n.base10_parse().unwrap()
}
fn repeat(e: &Expr) -> (u128, u128) {
    let Expr::Repeat(rep) = e else {
        panic!("array fill")
    };
    (integer(&rep.len), integer(&rep.expr))
}
fn value(st: &Stmt) -> &Expr {
    match st {
        Stmt::Expr(e, _) => e,
        Stmt::Local(x) => &x.init.as_ref().unwrap().expr,
        _ => panic!("statement"),
    }
}
fn field<'a>(e: &'a Expr, field: &str) -> &'a Expr {
    let Expr::Struct(x) = e else { panic!("struct") };
    let found = x
        .fields
        .iter()
        .find(|x| matches!(&x.member,syn::Member::Named(name) if name==field))
        .unwrap();
    &found.expr
}
fn reason(i: &ExprIf) -> &'static str {
    assert!(i.else_branch.is_none());
    assert_eq!(i.then_branch.stmts.len(), 1);
    let e = value(&i.then_branch.stmts[0]);
    for (name, result) in [
        ("Fee", "fee"),
        ("RecordMismatch", "recordMismatch"),
        ("WrongKey", "wrongKey"),
    ] {
        if e == &expr(&format!("return Err(DataError::{name})")) {
            return result;
        }
    }
    panic!("error variant")
}
fn disjunction(e: &Expr, why: &str, gates: &mut Vec<String>) {
    let Expr::Binary(b) = e else {
        panic!("comparison")
    };
    let op = match b.op {
        BinOp::Or(_) => {
            disjunction(&b.left, why, gates);
            disjunction(&b.right, why, gates);
            return;
        }
        BinOp::Eq(_) => "==",
        BinOp::Ne(_) => "!=",
        _ => panic!("operator"),
    };
    for (left, right, call, l, r) in [
        (
            "*params",
            "current.data_params(self.chain_id())",
            "some .domain",
            "q.params",
            "parameters s",
        ),
        ("context.root", "self.root()", "none", "q.root", "s.root"),
        (
            "context.cf",
            "*commit.content_fingerprint.as_bytes()",
            "none",
            "q.fingerprint",
            "s.fingerprint",
        ),
        (
            "absence.root()",
            "Some(context.marker_set_root)",
            "some .witness",
            "q.observedRoot",
            "some q.markerRoot",
        ),
    ] {
        if *b.left == expr(left) && *b.right == expr(right) {
            gates.push(format!("⟨{call},reject ({l} {op} {r}) .{why}⟩"));
            return;
        }
    }
    panic!("unknown comparison")
}
fn guards(block: &Block, reserve: u128, fee: &mut Option<String>) -> String {
    let mut gates = Vec::new();
    for st in &block.stmts {
        let e = value(st);
        let gate = if e == &expr("self.require_unspent(current)?")
            || e == &expr("self.absence_at(current)?")
        {
            "status s"
        } else if e == &expr("current.check_data_reveal_fee(terms.fee)?") {
            "⟨some (.price t.fee.val),feeError (s.now.quote .data t.fee.val)⟩"
        } else if e == &expr("current.data_params(self.chain_id())") {
            "⟨some .domain,none⟩"
        } else if e == &expr("context.check().map_err(DataError::Proof)?") {
            "⟨some .context,reject (!q.valid) .invalidContext⟩"
        } else if let Expr::If(i) = e {
            let why = reason(i);
            let (neg, x) = match &*i.cond {
                Expr::Unary(n) if matches!(n.op, UnOp::Not(_)) => ("!", &*n.expr),
                c => ("", c),
            };
            if x == &expr("self.matches_key(key)") {
                gates.push(format!("⟨some .owner,reject ({neg}s.owns) .{why}⟩"));
            } else if let Expr::MethodCall(call) = x {
                assert_eq!(call.method, "contains");
                assert_eq!(call.args.len(), 1);
                assert_eq!(call.args[0], expr("&terms.fee.wei()"));
                let Expr::Paren(p) = &*call.receiver else {
                    panic!("fee range")
                };
                let Expr::Range(range) = &*p.expr else {
                    panic!("range")
                };
                let min = integer(range.start.as_ref().unwrap());
                assert_eq!(**range.end.as_ref().unwrap(), expr("DATA_RESERVE_WEI"));
                let op = match range.limits {
                    RangeLimits::Closed(_) => "≤",
                    RangeLimits::HalfOpen(_) => "<",
                };
                assert!(
                    fee.replace(format!("{min} ≤ n ∧ n {op} {reserve}"))
                        .is_none()
                );
                gates.push(format!(
                    "⟨none,reject ({neg}allowedFee (HeaderParse.integer t.fee.val)) .{why}⟩"
                ));
            } else {
                assert!(neg.is_empty());
                disjunction(x, why, &mut gates);
            }
            continue;
        } else {
            // These have no external gate. The value-producing statements
            // are checked again below when building the public request.
            assert!(
                matches!(e, Expr::Repeat(_) | Expr::Struct(_))
                    || [
                        "self.commit()",
                        "party[12..].copy_from_slice(&terms.party)",
                        "commit",
                        "Ok((params, request))",
                        "Ok(())"
                    ]
                    .iter()
                    .any(|s| e == &expr(s))
            );
            continue;
        };
        gates.push(String::from(gate))
    }
    gates.join(",\n  ")
}

fn main() {
    let mut methods = BTreeMap::new();
    let mut constants = BTreeMap::new();
    for item in syn::parse_file(&fs::read_to_string("admission.rs").unwrap())
        .unwrap()
        .items
    {
        match item {
            Item::Impl(imp) => {
                for member in imp.items {
                    if let ImplItem::Fn(f) = member {
                        assert!(methods.insert(f.sig.ident.to_string(), f.block).is_none());
                    }
                }
            }
            Item::Const(c) => assert!(constants.insert(c.ident.to_string(), *c.expr).is_none()),
            Item::Struct(_) => (),
            _ => panic!("declaration"),
        }
    }
    assert_eq!(methods.len(), 4);
    let reserve = integer(&constants["DATA_RESERVE_WEI"]);
    let Expr::Array(v) = &constants["PROTOCOL_VERSION_1"] else {
        panic!("version")
    };
    let version = v
        .elems
        .iter()
        .map(|e| integer(e).to_string())
        .collect::<Vec<_>>()
        .join(",");
    let params = value(&methods["data_params"].stmts[0]);
    assert_eq!(*field(params, "version"), expr("PROTOCOL_VERSION_1"));
    assert_eq!(
        *field(params, "domain"),
        expr("self.expected_genesis_hash()")
    );
    let id = field(params, "chain_id");
    let order = if *id == expr("chain_id.to_be_bytes()") {
        ""
    } else {
        assert_eq!(*id, expr("chain_id.to_le_bytes()"));
        ".reverse"
    };
    assert_eq!(
        *value(&methods["check_data_reveal_fee"].stmts[0]),
        expr("self.data_fee(Some(fee.wei())).map(|_| ())")
    );
    let release = &methods["public_release"];
    let mut fee = None;
    let gates = guards(release, reserve, &mut fee);
    let hold = guards(&methods["public_hold"], reserve, &mut fee);
    let range = fee.unwrap();
    let (len, fill) = repeat(value(&release.stmts[6]));
    let Expr::MethodCall(copy) = value(&release.stmts[7]) else {
        panic!("party")
    };
    let Expr::Index(target) = &*copy.receiver else {
        panic!("destination")
    };
    let Expr::Range(r) = &*target.index else {
        panic!("offset")
    };
    let offset = integer(r.start.as_ref().unwrap());
    assert_eq!(offset + 20, len);
    let req = value(&release.stmts[8]);
    let purpose = field(req, "purpose");
    let purpose = if *purpose == expr("terms.purpose") {
        "t.purpose"
    } else {
        assert_eq!(*purpose, expr("DataPurpose::Revoke"));
        ".revoke"
    };
    assert_eq!(*field(req, "root"), expr("self.root()"));
    assert_eq!(*field(req, "party"), expr("party"));
    assert_eq!(*field(req, "fee"), expr("terms.fee.to_bytes()"));
    assert_eq!(*field(req, "rule"), expr("EMPTY_RULE"));
    let (width, empty) = repeat(&constants["EMPTY_RULE"]);
    println!("import AdmissionTypes

namespace Ghost.DataAdmission
open RevealEncoding

def parameters (s : Snapshot) : Parameters :=
  ⟨s.chainId{order},[{version}],s.genesis⟩

def request (s : Snapshot) (t : Terms) : Request :=
  ⟨{purpose},s.root,List.replicate {offset} {fill} ++ t.party,feeWord t.fee,List.replicate {width} {empty}⟩

def allowedFee (n : Nat) := decide ({range})

def release (s : Snapshot) (t : Terms) : List Gate := [
  {gates}]

def hold (s : Snapshot) (q : Question) : List Gate := [
  {hold}]

end Ghost.DataAdmission");
}
