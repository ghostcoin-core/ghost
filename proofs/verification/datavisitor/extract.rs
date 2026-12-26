//! Translate the typed data visitor's match patterns, comparisons,
//! purpose cases and field read order. Input consists of the same native
//! sections staged by datarecovery. The complete source is pinned too.
use std::{collections::BTreeMap, fs};
use syn::{Arm, BinOp, Block, Expr, ExprBinary, Item, Lit, Pat, Stmt, parse_str};

fn expr(text: &str) -> Expr {
    parse_str(text).unwrap()
}
fn binary(e: &Expr) -> &ExprBinary {
    let Expr::Binary(b) = e else {
        panic!("binary expression")
    };
    b
}
fn value(b: &Block, i: usize) -> &Expr {
    match &b.stmts[i] {
        Stmt::Local(x) => &x.init.as_ref().unwrap().expr,
        Stmt::Expr(e, _) => e,
        _ => panic!("statement {i}"),
    }
}
fn literal(lit: &Lit) -> usize {
    let Lit::Int(n) = lit else { panic!("integer") };
    n.base10_parse().unwrap()
}
fn size(e: &Expr, names: &BTreeMap<String, Expr>) -> usize {
    match e {
        Expr::Lit(n) => literal(&n.lit),
        Expr::Path(p) => size(&names[&p.path.get_ident().unwrap().to_string()], names),
        Expr::Binary(b) if matches!(b.op, BinOp::Add(_)) => size(&b.left, names)
            .checked_add(size(&b.right, names))
            .unwrap(),
        _ => panic!("width"),
    }
}

fn relation(op: &BinOp) -> &'static str {
    match op {
        BinOp::Eq(_) => "=",
        BinOp::Ne(_) => "≠",
        BinOp::Gt(_) => ">",
        BinOp::Ge(_) => "≥",
        _ => panic!("comparison"),
    }
}

fn gate(arm: &Arm, commit: bool, names: &BTreeMap<String, Expr>) -> (String, String) {
    let Pat::Slice(s) = &arm.pat else {
        panic!("topic pattern")
    };
    let pat = s
        .elems
        .iter()
        .map(|p| {
            let Pat::Ident(id) = p else { panic!("topic") };
            assert!(id.ident == "tag" || id.ident == "marker");
            id.ident.to_string()
        })
        .collect::<Vec<_>>();
    assert_eq!(pat.len(), if commit { 1 } else { 2 });
    let both = binary(&arm.guard.as_ref().unwrap().1);
    assert!(matches!(both.op, BinOp::And(_)));
    let tag = binary(&both.left);
    let width = binary(&both.right);
    assert_eq!(*tag.left, expr("tag"));
    assert_eq!(*tag.right, expr(if commit { "&commit" } else { "&reveal" }));
    assert_eq!(*width.left, expr("bytes.len()"));
    let name = if commit { "commitTag" } else { "spendTag" };
    let rule = format!(
        "tag {} o.{name} ∧ d.length {} {}",
        relation(&tag.op),
        relation(&width.op),
        size(&width.right, names)
    );
    (pat.join(","), rule)
}

fn purpose(a: &Arm) -> String {
    let Pat::Lit(pattern) = &a.pat else {
        panic!("purpose byte")
    };
    let n = literal(&pattern.lit);
    let code = if *a.body == expr("DataPurpose::Reveal") {
        1
    } else {
        assert_eq!(*a.body, expr("DataPurpose::Revoke"));
        2
    };
    format!("if n = {n} then some {code} else")
}

fn main() {
    let mut sizes = BTreeMap::new();
    let mut reader = None;
    for file in ["api.rs", "logs.rs"] {
        for item in syn::parse_file(&fs::read_to_string(file).unwrap())
            .unwrap()
            .items
        {
            match item {
                Item::Fn(f) if f.sig.ident == "read_data_block" => {
                    assert!(reader.replace(f.block).is_none())
                }
                Item::Const(c) if c.ident != "_" => {
                    assert!(sizes.insert(c.ident.to_string(), *c.expr).is_none())
                }
                _ => (),
            }
        }
    }
    let block = reader.unwrap();
    let Stmt::Item(Item::Const(c)) = &block.stmts[1] else {
        panic!("commit length")
    };
    assert_eq!(c.ident, "COMMIT_BYTES");
    assert!(sizes.insert(c.ident.to_string(), *c.expr.clone()).is_none());
    assert_eq!(*value(&block, 2), expr("checked_bytes(receipts, root)?"));
    let Expr::ForLoop(f) = value(&block, 6) else {
        panic!("for")
    };
    let Expr::Try(t) = value(&f.body, 0) else {
        panic!("return on error")
    };
    let Expr::Call(call) = &*t.expr else {
        panic!("read")
    };
    assert_eq!(*call.func, expr("read_receipt"));
    assert_eq!(call.args[2], expr("&DATA_TREE_ACCOUNT"));
    let Expr::Closure(handler) = &call.args[3] else {
        panic!("handler")
    };
    let Expr::Block(body) = &*handler.body else {
        panic!("body")
    };
    let Expr::If(paid) = value(&body.block, 1) else {
        panic!("status")
    };
    let status = if *paid.cond == expr("!succeeded") {
        "s"
    } else {
        assert_eq!(*paid.cond, expr("succeeded"));
        "!s"
    };
    let Expr::Match(m) = value(&body.block, 2) else {
        panic!("topics")
    };
    assert_eq!(*m.expr, expr("topics"));
    assert_eq!(m.arms.len(), 3);
    let (commit_pat, commit_gate) = gate(&m.arms[0], true, &sizes);
    let (spend_pat, spend_gate) = gate(&m.arms[1], false, &sizes);

    let Expr::Block(deposit) = &*m.arms[0].body else {
        panic!("append branch")
    };
    assert_eq!(*value(&deposit.block, 0), expr("Fields(bytes)"));
    assert_eq!(*value(&deposit.block, 1), expr("data.appended_head()"));
    let Expr::Call(append) = value(&deposit.block, 2) else {
        panic!("append")
    };
    assert_eq!(*append.func, expr("append"));
    let Expr::Struct(row) = &append.args[0] else {
        panic!("row")
    };
    assert_eq!(**row.rest.as_ref().unwrap(), expr("head"));
    // ReadRecords proves the length of Fields::appended_head.
    let mut cursor = 4 + 4 + 32;
    let mut offsets = BTreeMap::new();
    for field in &row.fields {
        let syn::Member::Named(k) = &field.member else {
            panic!("field")
        };
        let name = k.to_string();
        let n = match name.as_str() {
            "note" => {
                assert_eq!(field.expr, expr("data.take()"));
                size(&sizes["NOTE_BYTES"], &sizes)
            }
            "salt" => {
                assert_eq!(field.expr, expr("Some(Salt::from_bytes(data.take()))"));
                size(&sizes["SALT_BYTES"], &sizes)
            }
            _ => panic!("row field"),
        };
        assert!(offsets.insert(name, cursor).is_none());
        cursor += n;
    }
    assert_eq!(cursor, 436);
    let note = offsets["note"];
    let salt = offsets["salt"];

    let Expr::Block(spend) = &*m.arms[1].body else {
        panic!("spend branch")
    };
    let Expr::Match(choice) = value(&spend.block, 0) else {
        panic!("purpose match")
    };
    assert_eq!(*value(&spend.block, 1), expr("spend(*marker, purpose)"));
    let Expr::Index(pos) = &*choice.expr else {
        panic!("purpose offset")
    };
    assert_eq!(*pos.expr, expr("bytes"));
    let offset = size(&pos.index, &sizes);
    let code = if offset == 0 {
        "code d".to_owned()
    } else {
        format!("code (d.drop {offset})")
    };
    let a = purpose(&choice.arms[0]);
    let b = purpose(&choice.arms[1]);
    print!(
        "import VisitTypes

namespace Ghost.DataVisitor
open HeaderParse ReceiptRead

def paidData (s : Bool) := {status}
def dataRow (bs : Bytes) : Appended :=
  head bs (part bs {note} noteBytes) (some (part bs {salt} saltBytes))
def spendCode (n : Nat) : Option Nat :=
  {a} {b} none

def callback (o : Inputs) (v : Visit) : Callback :=
  if !paidData v.success then .bad else
  let d := v.log.data
  match v.log.topics with
  | [{commit_pat}] => if {commit_gate} then .append (dataRow d) else .bad
  | [{spend_pat}] =>
    if {spend_gate} then
      match spendCode ({code}) with
      | some p => .spend marker p
      | none => .bad
    else .bad
  | _ => .bad

end Ghost.DataVisitor\n"
    );
}
