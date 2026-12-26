//! Lower the native transfer from checked receipt records into the recovery
//! observations. The parent projections check the parser and the recovery
//! algorithm separately. Unsupported syntax stops this translation.
use std::{collections::BTreeMap, fs};
use syn::{BinOp, Block, Expr, ExprIf, ImplItem, Item, Lit, Stmt, Type, parse_str};

fn expr(text: &str) -> Expr {
    parse_str(text).unwrap()
}

fn value(statement: &Stmt) -> &Expr {
    match statement {
        Stmt::Expr(e, _) => e,
        Stmt::Local(v) => &v.init.as_ref().unwrap().expr,
        _ => panic!("expression"),
    }
}

fn guard(e: &Expr) -> &ExprIf {
    let Expr::If(i) = e else { panic!("guard") };
    assert!(i.else_branch.is_none());
    i
}

fn number(e: &Expr) -> u64 {
    match e {
        Expr::Paren(x) => number(&x.expr),
        Expr::Lit(x) => {
            let Lit::Int(n) = &x.lit else { panic!("width") };
            n.base10_parse().unwrap()
        }
        Expr::Binary(x) => match x.op {
            BinOp::Shl(_) => number(&x.left)
                .checked_shl(number(&x.right).try_into().unwrap())
                .unwrap(),
            BinOp::Sub(_) => number(&x.left).checked_sub(number(&x.right)).unwrap(),
            _ => panic!("constant operator"),
        },
        _ => panic!("constant"),
    }
}

fn methods(path: &str, find: &str) -> (BTreeMap<String, Block>, BTreeMap<String, Expr>) {
    let mut methods = BTreeMap::new();
    let mut constants = BTreeMap::new();
    for item in syn::parse_file(&fs::read_to_string(path).unwrap())
        .unwrap()
        .items
    {
        match item {
            Item::Const(c) => {
                constants.insert(c.ident.to_string(), *c.expr);
            }
            Item::Fn(f) => {
                methods.insert(format!("::{}", f.sig.ident), *f.block);
            }
            Item::Impl(imp) => {
                let Type::Path(t) = &*imp.self_ty else {
                    continue;
                };
                if t.path.segments.last().unwrap().ident != find {
                    continue;
                }
                for part in imp.items {
                    if let ImplItem::Fn(f) = part {
                        assert!(methods.insert(f.sig.ident.to_string(), f.block).is_none());
                    }
                }
            }
            _ => (),
        }
    }
    (methods, constants)
}

fn order(read: &Block) -> &'static str {
    let Expr::Try(visit) = value(&read.stmts[6]) else {
        panic!("visit")
    };
    let Expr::Call(call) = &*visit.expr else {
        panic!("visit call")
    };
    assert_eq!(*call.func, expr("visit_blocks"));
    let Expr::Closure(callback) = &call.args[5] else {
        panic!("visitor")
    };
    let Expr::Block(step) = &*callback.body else {
        panic!("visitor block")
    };
    let parts = &step.block.stmts;
    assert_eq!(
        *value(&parts[3]),
        expr("checked_coin_records(receipts,root).map_err(bad)?")
    );
    assert_eq!(
        *value(&parts[4]),
        expr("HeaderRoot {height,root: roots.coin_tree_root,}")
    );
    let Expr::ForLoop(rows) = value(&parts[5]) else {
        panic!("checked records")
    };
    assert_eq!(rows.body.stmts.len(), 1);
    assert_eq!(
        *value(&rows.body.stmts[0]),
        expr("self.append(block,&record,&note_key,markers)?")
    );
    assert_eq!(
        *value(&parts[6]),
        expr("self.check_block(block,markers,roots.coin_marker_root)?")
    );
    if *rows.expr == expr("checked") {
        ""
    } else {
        assert_eq!(*rows.expr, expr("checked.collect::<Vec<_>>().into_iter().rev()"));
        ".reverse"
    }
}

fn padding(body: &Block) -> (String, &'static str, &'static str) {
    let condition = guard(value(&body.stmts[0]));
    let Expr::MethodCall(any) = &*condition.cond else {
        panic!("padding check")
    };
    assert_eq!(any.method, "any");
    let start = if *any.receiver == expr("note[REVEAL_NOTE_BYTES..].iter()") {
        "156".into()
    } else {
        let Expr::MethodCall(iter) = &*any.receiver else {
            panic!("iterator")
        };
        let Expr::Index(slice) = &*iter.receiver else {
            panic!("slice")
        };
        let Expr::Range(range) = &*slice.index else {
            panic!("range")
        };
        assert_eq!(*slice.expr, expr("note"));
        assert!(range.end.is_none());
        number(range.start.as_ref().unwrap()).to_string()
    };
    let test = if any.args[0] == expr("|&byte| byte != 0") {
        "!="
    } else {
        assert_eq!(any.args[0], expr("|&byte| byte == 0"));
        "=="
    };
    assert_eq!(*value(&condition.then_branch.stmts[0]), expr("return None"));
    let payload = value(&body.stmts[1]);
    let read = if *payload == expr("Some(read(&note[..REVEAL_NOTE_BYTES]))") {
        "a.note.take 156"
    } else {
        assert_eq!(*payload, expr("Some(read(&note[1..REVEAL_NOTE_BYTES+1]))"));
        "(a.note.drop 1).take 156"
    };
    (start, test, read)
}

fn positions(body: &Block, constants: &BTreeMap<String, Expr>) -> (u64, String, &'static str, u64) {
    let width = number(&constants["TREE_POSITIONS"]);
    let limit = number(&constants["NO_POSITION"]);
    let Expr::Try(add) = value(&body.stmts[0]) else {
        panic!("addition")
    };
    let Expr::MethodCall(sum) = &*add.expr else {
        panic!("checked sum")
    };
    assert_eq!(sum.method, "checked_add");
    assert_eq!(
        *sum.receiver,
        expr("tree_index.checked_mul(TREE_POSITIONS)?")
    );
    let offset = if sum.args[0] == expr("u64::from(position)") {
        String::new()
    } else {
        let Expr::Binary(plus) = &sum.args[0] else {
            panic!("offset")
        };
        assert_eq!(*plus.left, expr("u64::from(position)"));
        assert!(matches!(plus.op, BinOp::Add(_)));
        format!(" + {}", number(&plus.right))
    };
    let result = value(&body.stmts[1]);
    let op = if *result == expr("(g < NO_POSITION).then_some(g)") {
        "<"
    } else {
        assert_eq!(*result, expr("(g <= NO_POSITION).then_some(g)"));
        "≤"
    };
    (width, offset, op, limit)
}

// A transferred word or a uniform constant word in a changed-source test.
fn word(e: &Expr, expected: &str, output: &str) -> String {
    if *e == expr(expected) {
        return output.to_string();
    }
    let Expr::MethodCall(map) = e else {
        panic!("byte array")
    };
    assert_eq!(map.method, "map");
    let Expr::Closure(element) = &map.args[0] else {
        panic!("byte element")
    };
    assert_eq!(*map.receiver, expr(expected.trim_start_matches('*')));
    format!("(List.replicate 32 {})", number(&element.body))
}

fn inserted(append: &Block) -> String {
    let s = &append.stmts;
    assert_eq!(*value(&s[1]), expr("record.appended()"));
    assert_eq!(
        *value(&s[2]),
        expr(
            "self.sequence.check(height,leaf.tree_index,leaf.position).map_err(|source| CoinHistoryError::Block {height,source})?"
        )
    );
    assert_eq!(
        *value(&s[4]),
        expr("global_position(u64::from(leaf.tree_index),leaf.position).ok_or(bad)?")
    );
    assert_eq!(*value(&s[6]), expr("*leaf.leaf.as_bytes()"));
    let mark = guard(value(&s[8]));
    assert_eq!(*mark.cond, expr("let Some(marker) = record.marker()"));
    let Expr::Try(add) = value(&mark.then_branch.stmts[0]) else {
        panic!("marker insertion")
    };
    let Expr::MethodCall(map) = &*add.expr else {
        panic!("map insertion error")
    };
    assert_eq!(map.method, "map_err");
    let Expr::MethodCall(insert) = &*map.receiver else {
        panic!("insert")
    };
    assert_eq!(insert.method, "insert");
    assert_eq!(*insert.receiver, expr("markers"));
    assert_eq!(insert.args[1], expr("Some(global)"));
    assert_eq!(*value(&s[9]), expr("self.open(block,record,note_key)"));
    assert_eq!(*value(&s[10]), expr("self.paths.push(hash,opened)"));
    word(&insert.args[0], "*marker.as_bytes()", "((mark r).getD [])")
}

fn opening(open: &Block) -> (String, String, String) {
    let s = &open.stmts;
    assert_eq!(*value(&s[0]), expr("record.appended()"));
    assert_eq!(*value(&s[1]), expr("leaf.tree_index"));
    let Expr::Try(result) = value(&s[2]) else {
        panic!("open")
    };
    let Expr::Call(call) = &*result.expr else {
        panic!("open call")
    };
    assert_eq!(*call.func, expr("open_coin_note"));
    assert_eq!(call.args[3], expr("tree"));
    assert_eq!(call.args[4], expr("leaf.position"));
    let Expr::Reference(item) = &call.args[5] else {
        panic!("leaf reference")
    };
    let Expr::Struct(leaf) = &*item.expr else {
        panic!("leaf")
    };
    assert!(leaf.path.is_ident("TreeLeaf"));
    assert_eq!(leaf.fields.len(), 3);
    let field = |key: &str| {
        &leaf
            .fields
            .iter()
            .find(|f| f.member == syn::Member::Named(parse_str(key).unwrap()))
            .unwrap()
            .expr
    };
    assert_eq!(*field("commitment"), expr("leaf.leaf"));
    let note = if *field("note") == expr("leaf.note") {
        "a".into()
    } else {
        let Expr::Repeat(xs) = field("note") else {
            panic!("note input")
        };
        assert_eq!(*xs.len, expr("NOTE_BYTES"));
        format!("{{a with note := List.replicate 380 {}}}", number(&xs.expr))
    };
    let salt = if *field("salt") == expr("leaf.salt") {
        "(a.salt.getD [])".into()
    } else {
        let Expr::MethodCall(map) = field("salt") else {
            panic!("salt")
        };
        assert_eq!(*map.receiver, expr("leaf.salt"));
        assert_eq!(map.method, "map");
        let Expr::Closure(f) = &map.args[0] else {
            panic!("salt conversion")
        };
        let Expr::Call(convert) = &*f.body else {
            panic!("salt bytes")
        };
        assert_eq!(*convert.func, expr("Salt::from_bytes"));
        let Expr::Repeat(xs) = &convert.args[0] else {
            panic!("salt value")
        };
        assert_eq!(number(&xs.len), 16);
        format!("(List.replicate 16 {})", number(&xs.expr))
    };
    let commit = guard(value(&s[4]));
    assert_eq!(
        *commit.cond,
        expr("let CoinRecord::Commit { v, .. } = record")
    );
    let test = guard(value(&commit.then_branch.stmts[0]));
    let Expr::Binary(ne) = &*test.cond else {
        panic!("amount comparison")
    };
    assert!(matches!(ne.op, BinOp::Ne(_)));
    assert_eq!(*ne.right, expr("coin.amount.to_bytes()"));
    (note, salt, word(&ne.left, "*v", "v"))
}

fn main() {
    let (reader, _) = methods("native.rs", "CoinRecord");
    assert_eq!(
        *value(&reader["appended"].stmts[0]),
        expr(
            "match self {
        Self::Commit { appended, .. } => appended, Self::Reveal { remainder, .. } => remainder,
    }"
        )
    );
    assert_eq!(
        *value(&reader["marker"].stmts[0]),
        expr(
            "match self {
        Self::Commit { .. } => None, Self::Reveal { marker, .. } => Some(marker),
    }"
        )
    );
    let (scan, constants) = methods("scan.rs", "Scan");
    let reverse = order(&scan["read"]);
    let (skip, test, read) = padding(&scan["::unpad_reveal_note"]);
    let (width, offset, op, limit) = positions(&scan["::global_position"], &constants);
    let marker = inserted(&scan["append"]);
    let (note, salt, value) = opening(&scan["open"]);
    print!(
        r#"import WireTypes

namespace Ghost.CoinVisitor
open HeaderParse CoinRecovery
open ReceiptRead (Appended)

def appended : ReceiptRead.Record → Appended
  | .commit a _ => a
  | .reveal a _ _ _ => a

def mark : ReceiptRead.Record → Option Bytes
  | .commit _ _ => none
  | .reveal _ m _ _ => some m

def attempts (o : Inputs) (a : Appended) : Attempts :=
  ⟨o.current a, !((a.note.drop {skip}).any (· {test} 0)), o.legacy a ({read})⟩

def lower (o : Inputs) (r : ReceiptRead.Record) : Record :=
  let a := appended r
  let event := match r with
    | .commit _ v => Event.commit (integer {salt}) (integer {value})
    | .reveal .. => Event.reveal (integer {marker})
  ⟨a.tree,a.position,integer a.leaf,event,attempts o {note}⟩

def insertAt (a : Appended) := a.tree * {width} + a.position{offset}
def admitted (a : Appended) := decide (insertAt a {op} {limit})

def transfer (o : Inputs) (rs : List ReceiptRead.Record) := rs{reverse}.map (lower o)

def packet (o : Inputs) (b : InputBlock) : Packet :=
  let rs := recoveredRows o b
  ⟨b.atBlock,b.parent,b.root,transfer o (rs.getD []),b.header,b.recovered,
    rs.isSome,b.coinOK,b.markerOK⟩

end Ghost.CoinVisitor
"#
    );
}
