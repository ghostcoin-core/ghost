//! Extract the receipt reader's RLP boundaries, validation comparisons,
//! inline topic limit and fixed-width take order. The projection checks
//! the complete staged syntax separately, including all residual branches.
use std::{collections::BTreeMap, fs};
use syn::{
    BinOp, Block, Expr, ExprBinary, ExprIf, ExprMatch, ImplItem, Item, Lit, Pat, Stmt, parse_str,
};

fn expr(text: &str) -> Expr {
    parse_str(text).unwrap()
}
fn number(e: &Expr) -> usize {
    let Expr::Lit(l) = e else { panic!("literal") };
    let Lit::Int(n) = &l.lit else {
        panic!("integer")
    };
    n.base10_parse().unwrap()
}
fn stmt(b: &Block, i: usize) -> &Expr {
    match &b.stmts[i] {
        Stmt::Local(l) => &l.init.as_ref().unwrap().expr,
        Stmt::Expr(e, _) => e,
        _ => panic!("statement {i}"),
    }
}
fn branch(e: &Expr) -> &ExprIf {
    let Expr::If(x) = e else { panic!("if") };
    x
}
fn arms(e: &Expr) -> &ExprMatch {
    let Expr::Match(x) = e else { panic!("match") };
    x
}
fn binary(e: &Expr) -> &ExprBinary {
    let Expr::Binary(x) = e else {
        panic!("comparison")
    };
    x
}
fn check(e: &Expr) -> &ExprBinary {
    binary(&branch(e).cond)
}
fn range(pat: &Pat) -> (usize, usize) {
    match pat {
        Pat::TupleStruct(t) => range(&t.elems[0]),
        Pat::Range(r) if matches!(r.limits, syn::RangeLimits::Closed(_)) => (
            number(r.start.as_ref().unwrap()),
            number(r.end.as_ref().unwrap()),
        ),
        _ => panic!("range"),
    }
}
fn relation(op: &BinOp, flipped: bool) -> &'static str {
    match (op, flipped) {
        (BinOp::Gt(_), false) | (BinOp::Le(_), true) => ">",
        (BinOp::Lt(_), false) | (BinOp::Ge(_), true) => "<",
        (BinOp::Le(_), false) | (BinOp::Gt(_), true) => "≤",
        (BinOp::Ge(_), false) | (BinOp::Lt(_), true) => "≥",
        (BinOp::Eq(_), false) | (BinOp::Ne(_), true) => "=",
        (BinOp::Ne(_), false) | (BinOp::Eq(_), true) => "≠",
        _ => panic!("operator"),
    }
}
fn stmt_name(s: &Stmt) -> String {
    let Stmt::Local(x) = s else { panic!("local") };
    let pat = match &x.pat {
        Pat::Type(t) => &*t.pat,
        p => p,
    };
    let Pat::Ident(i) = pat else {
        panic!("binding")
    };
    i.ident.to_string()
}

#[derive(Default)]
struct Unit {
    methods: BTreeMap<String, Block>,
    constants: BTreeMap<String, Expr>,
    payloads: BTreeMap<String, Expr>,
}
impl Unit {
    fn load(&mut self, items: Vec<Item>) {
        for item in items {
            match item {
                Item::Const(c) if c.ident != "_" => {
                    assert!(
                        self.constants
                            .insert(c.ident.to_string(), *c.expr)
                            .is_none()
                    );
                }
                Item::Enum(e) if e.ident == "CoinLog" => {
                    assert_eq!(e.variants.len(), 4);
                    for v in e.variants {
                        assert_eq!(v.fields.len(), if v.ident == "Commit" { 1 } else { 2 });
                        let syn::Type::Reference(r) = &v.fields.iter().next().unwrap().ty else {
                            panic!("borrowed data")
                        };
                        assert!(r.mutability.is_none());
                        let syn::Type::Array(a) = &*r.elem else {
                            panic!("fixed payload")
                        };
                        assert_eq!(*a.elem, parse_str::<syn::Type>("u8").unwrap());
                        assert!(
                            self.payloads
                                .insert(v.ident.to_string(), a.len.clone())
                                .is_none()
                        );
                    }
                }
                Item::Fn(f) => {
                    assert!(
                        self.methods
                            .insert(f.sig.ident.to_string(), *f.block)
                            .is_none()
                    );
                }
                Item::Impl(i) => {
                    let syn::Type::Path(path) = &*i.self_ty else {
                        panic!("impl")
                    };
                    let name = &path.path.segments[0].ident;
                    for p in i.items {
                        if let ImplItem::Fn(f) = p {
                            assert!(
                                self.methods
                                    .insert(format!("{name}.{}", f.sig.ident), f.block)
                                    .is_none()
                            );
                        }
                    }
                }
                Item::Mod(m) => self.load(m.content.unwrap().1),
                _ => {}
            }
        }
    }
    fn width(&self, e: &Expr) -> usize {
        match e {
            Expr::Lit(_) => number(e),
            Expr::Path(p) => self.constant(&p.path.get_ident().unwrap().to_string()),
            Expr::Binary(b) if matches!(b.op, BinOp::Add(_)) => self
                .width(&b.left)
                .checked_add(self.width(&b.right))
                .unwrap(),
            _ => panic!("unknown width"),
        }
    }
    fn constant(&self, name: &str) -> usize {
        self.width(&self.constants[name])
    }

    fn rlp(&self) -> String {
        let item = &self.methods["Reader.item"];
        let atom = check(stmt(item, 1));
        assert_eq!(*atom.left, expr("prefix"));
        assert!(matches!(atom.op, BinOp::Lt(_)));
        let limit = number(&atom.right);
        let m = arms(stmt(item, 3));
        let (lo, last_short) = range(&m.arms[0].pat);
        let (long, hi) = range(&m.arms[1].pat);
        let (list, last_list) = range(&m.arms[2].pat);
        assert_eq!((limit, last_short + 1, hi + 1), (lo, long, list));
        let Expr::Block(short) = &*m.arms[0].body else {
            panic!("short form")
        };
        let guard = check(stmt(&short.block, 2));
        let word = binary(&guard.left);
        let first = binary(&guard.right);
        assert!(matches!(guard.op, BinOp::And(_)));
        let long = &self.methods["Reader.long"];
        let zeros = check(stmt(long, 1));
        let width = check(stmt(long, 2));
        let min = check(stmt(long, 4));
        assert_eq!(*zeros.left, expr("size[0]"));
        assert_eq!(*width.left, expr("size.len()"));
        assert_eq!(*min.left, expr("n"));
        format!(
            "import HeaderTypes\n\nnamespace Ghost.HeaderParse\n\n\
def base (list : Bool) : Nat := if list then {list} else {lo}
def longTag (list : Bool) : Nat := if list then {last_list} else {last_short}
abbrev literal (tag : Nat) := tag ≤ {}
def isList (tag : Nat) := decide ({hi} < tag)
abbrev short (list : Bool) (tag : Nat) := tag ≤ longTag list
abbrev redundant (list : Bool) (len first : Nat) := list = false ∧ len {} {} ∧ first {} {}
abbrev invalidLength (first width : Nat) := first {} {} ∨ width {} {}
abbrev tooSmall (len : Nat) := len {} {}

end Ghost.HeaderParse\n",
            limit - 1,
            relation(&word.op, false),
            number(&word.right),
            relation(&first.op, false),
            number(&first.right),
            relation(&zeros.op, false),
            number(&zeros.right),
            relation(&width.op, false),
            number(&width.right),
            relation(&min.op, false),
            number(&min.right)
        )
    }

    fn visitor(&self) -> String {
        let read = &self.methods["read_receipt"];
        let head = arms(stmt(read, 1));
        let (start, end) = range(&head.arms[1].pat);
        let (list, last) = range(&head.arms[2].pat);
        let state = arms(stmt(read, 6));
        let Pat::Slice(ok) = &state.arms[1].pat else {
            panic!("success")
        };
        let Pat::Lit(l) = &ok.elems[0] else {
            panic!("code")
        };
        let code = number(&Expr::Lit(l.clone()));
        assert_eq!(*state.arms[0].body, expr("false"));
        assert_eq!(*state.arms[1].body, expr("true"));
        let gas = &self.methods["Reader.uint_u64"];
        let nonzero = check(stmt(gas, 1));
        assert_eq!(*nonzero.right, expr("Some(&0)"));
        let length = check(stmt(gas, 2));
        let bloom = check(stmt(read, 8));
        let Expr::While(logs) = stmt(read, 12) else {
            panic!("log loop")
        };
        let Expr::Repeat(pair) = stmt(&logs.body, 3) else {
            panic!("inline storage")
        };
        let Expr::Repeat(entry) = &*pair.expr else {
            panic!("entry")
        };
        let Expr::While(topics) = stmt(&logs.body, 6) else {
            panic!("topic loop")
        };
        let Stmt::Local(t) = &topics.body.stmts[0] else {
            panic!("topic binding")
        };
        let Pat::Type(tp) = &t.pat else {
            panic!("topic type")
        };
        let syn::Type::Array(size) = &*tp.ty else {
            panic!("array")
        };
        assert_eq!(number(&size.len), number(&entry.len));
        let room = check(stmt(&topics.body, 1));
        assert_eq!(*room.right, expr("pair.len()"));
        let address = check(stmt(&logs.body, 9));
        let account = check(stmt(&logs.body, 10));
        assert_eq!(*account.left, expr("address"));
        assert_eq!(*account.right, expr("account"));
        let increment = binary(stmt(&logs.body, 11));
        assert!(matches!(increment.op, BinOp::AddAssign(_)));
        let visitor = &self.methods["checked_bytes"];
        let root = check(stmt(visitor, 1));
        assert_eq!(*root.left, expr("&receipts_root(&bytes)"));
        assert_eq!(*root.right, expr("expected"));
        let root_gate = relation(&root.op, true);
        assert_eq!(
            *stmt(&self.methods["check_block_receipts"], 0),
            expr("collect_coin_logs(receipts, receipts_root, CoinLog::record)?")
        );
        assert_eq!(
            *stmt(&self.methods["checked_coin_records"], 0),
            expr("collect_coin_logs(receipts, root, |log| log)?")
        );
        let returned = stmt(&self.methods["checked_coin_records"], 1);
        let order = if *returned == expr("Ok(logs.into_iter().map(CoinLog::record))") {
            ""
        } else {
            assert_eq!(
                *returned,
                expr("Ok(logs.into_iter().rev().map(CoinLog::record))")
            );
            ".reverse"
        };
        let visit = &self.methods["collect_coin_logs"];
        let Expr::ForLoop(f) = stmt(visit, 1) else {
            panic!("block")
        };
        let Expr::Try(tr) = stmt(&f.body, 0) else {
            panic!("receipt")
        };
        let Expr::Call(call) = &*tr.expr else {
            panic!("callback")
        };
        let Expr::Closure(cb) = &call.args[3] else {
            panic!("closure")
        };
        let Expr::Block(body) = &*cb.body else {
            panic!("visitor")
        };
        let paid = &branch(stmt(&body.block, 1)).cond;
        let pass = if **paid == expr("!succeeded") {
            "succeeded"
        } else {
            assert_eq!(**paid, expr("succeeded"));
            "!succeeded"
        };
        let coin = branch(stmt(&self.methods["CoinLog.parse"], 1));
        let reveal = branch(&coin.else_branch.as_ref().unwrap().1);
        let policy = branch(&reveal.else_branch.as_ref().unwrap().1);
        let count = |cond: &ExprIf| {
            let op = check(stmt(&cond.then_branch, 0));
            assert_eq!(*op.left, expr("topics.len()"));
            format!("{} {}", relation(&op.op, true), number(&op.right))
        };
        assert_eq!(
            *stmt(&body.block, 2),
            expr("records.push(store(CoinLog::parse(topics, data).map_err(bad)?))")
        );
        let marker = |e: &Expr| {
            let Expr::Call(m) = e else { panic!("marker") };
            assert_eq!(*m.func, expr("Marker::from_bytes"));
            let Expr::Index(i) = &m.args[0] else {
                panic!("index")
            };
            assert_eq!(*i.expr, expr("topics"));
            number(&i.index)
        };
        let slot = marker(stmt(&reveal.then_branch, 1));
        let Expr::Call(ok) = stmt(&policy.then_branch, 2) else {
            panic!("policy")
        };
        let Expr::Call(p) = &ok.args[0] else {
            panic!("policy data")
        };
        assert_eq!(*p.func, expr("Self::Policy"));
        assert_eq!(slot, marker(&p.args[1]));
        format!(
            "import HeaderTypes\n\nnamespace Ghost.ReceiptRead\nopen HeaderParse\n\n\
def typed (x : Nat) := decide ({start} ≤ x ∧ x ≤ {end})
def legacy (x : Nat) := decide ({list} ≤ x ∧ x ≤ {last})
def status (b : Bytes) : Option Bool :=
  match b with
  | [] => some false
  | [{code}] => some true
  | _ => none
def gasValid (b : Bytes) := decide (b.head? {} some 0 ∧ b.length {} {})
def bloomValid (b : Bytes) := decide (b.length {} {})
def addressValid (b : Bytes) := decide (b.length {} {})
def topicValid (b : Bytes) := decide (b.length = {})
def slots : Nat := {}
def room (used : Nat) := decide (used {} slots)
def selected (address account : Bytes) := decide (address {} account)
def nextLog (i : Nat) := i + {}
def commitBytes : Nat := {}
def revealBytes : Nat := {}
def currentBytes : Nat := {}
def policyBytes : Nat := {}
def noteBytes : Nat := {}
def oldNote : Nat := {}
def saltBytes : Nat := {}
def commitTopics (n : Nat) := decide (n {})
def revealTopics (n : Nat) := decide (n {})
def policyTopics (n : Nat) := decide (n {})
def markerSlot : Nat := {}
def heldOrder {{α : Type}} (xs : List α) := xs{order}
def paid (succeeded : Bool) := {pass}
def rootAgrees (actual expected : Bytes) := decide (actual {root_gate} expected)

end Ghost.ReceiptRead\n",
            relation(&nonzero.op, true),
            relation(&length.op, true),
            number(&length.right),
            relation(&bloom.op, true),
            self.width(&bloom.right),
            relation(&address.op, true),
            number(&address.right),
            number(&entry.len),
            number(&pair.len),
            relation(&room.op, false),
            relation(&account.op, false),
            number(&increment.right),
            self.width(&self.payloads["Commit"]),
            self.width(&self.payloads["ShortReveal"]),
            self.width(&self.payloads["Reveal"]),
            self.width(&self.payloads["Policy"]),
            self.constant("NOTE_BYTES"),
            self.constant("REVEAL_NOTE_BYTES"),
            self.constant("SALT_BYTES"),
            count(coin),
            count(reveal),
            count(policy),
            slot
        )
    }

    fn fields(&self) -> String {
        let head = &self.methods["Fields.appended_head"];
        let Expr::Struct(row) = stmt(head, 0) else {
            panic!("head")
        };
        let mut offsets = BTreeMap::new();
        let mut size = 0;
        for field in &row.fields {
            let syn::Member::Named(id) = &field.member else {
                panic!("field")
            };
            let name = id.to_string();
            let n = match name.as_str() {
                "tree_index" | "position" => {
                    assert_eq!(field.expr, expr("u32::from_be_bytes(self.take())"));
                    4
                }
                "leaf" => {
                    assert_eq!(field.expr, expr("Commitment::from_bytes(self.take())"));
                    32
                }
                "note" | "salt" => continue,
                _ => panic!("head field"),
            };
            offsets.insert(name, size);
            size += n;
        }
        let record = &self.methods["CoinLog.record"];
        let variants = arms(stmt(record, 0));
        assert_eq!(variants.arms.len(), 4);
        let Expr::Block(commit) = &*variants.arms[0].body else {
            panic!("commit")
        };
        assert_eq!(*stmt(&commit.block, 0), expr("Fields(bytes)"));
        assert_eq!(*stmt(&commit.block, 1), expr("data.appended_head()"));
        for (arm, name, full) in [
            (1, "ShortReveal", false),
            (2, "Reveal", true),
            (3, "Policy", true),
        ] {
            let Pat::TupleStruct(pat) = &variants.arms[arm].pat else {
                panic!("reveal")
            };
            assert_eq!(pat.path.segments.last().unwrap().ident, name);
            assert_eq!(
                *variants.arms[arm].body,
                expr(&format!("(bytes, marker, {full})"))
            );
        }
        assert_eq!(*stmt(record, 1), expr("Fields(bytes)"));
        assert_eq!(*stmt(record, 2), expr("data.appended_head()"));
        let plan = |fields: &[Stmt], short: bool, total: &str| {
            let mut cursor = size;
            let mut positions = BTreeMap::new();
            for field in fields {
                let name = stmt_name(field);
                let Stmt::Local(l) = field else {
                    panic!("take")
                };
                let e = &l.init.as_ref().unwrap().expr;
                let n = match name.as_str() {
                    "v" | "out" => 32,
                    "note" if short => self.constant("REVEAL_NOTE_BYTES"),
                    "note" => self.constant("NOTE_BYTES"),
                    "recipient" => 20,
                    "salt" => self.constant("SALT_BYTES"),
                    _ => panic!("field"),
                };
                if name == "salt" {
                    assert_eq!(**e, expr("Some(Salt::from_bytes(data.take()))"));
                } else if name == "note" && matches!(**e, Expr::If(_)) {
                    assert_eq!(
                        **e,
                        expr("if version_2 { data.take() } else { pad_reveal_note(&data.take()) }")
                    );
                } else {
                    assert_eq!(**e, expr("data.take()"));
                }
                positions.insert(name, cursor);
                cursor += n;
            }
            assert_eq!(cursor, self.constant(total));
            positions
        };
        let c = plan(
            &commit.block.stmts[2..commit.block.stmts.len() - 1],
            false,
            "SALTED_COMMIT_LOG_BYTES",
        );
        let reveal = &record.stmts[3..record.stmts.len() - 1];
        let v1 = plan(reveal, true, "REVEAL_LOG_BYTES");
        let v2 = plan(reveal, false, "REVEAL_V2_LOG_BYTES");
        // Policy uses the same full fields, followed by an instruction
        // validated by the borrowed array's width and absent from CoinRecord.
        assert_eq!(
            self.constant("POLICY_REVEAL_LOG_BYTES"),
            self.constant("REVEAL_V2_LOG_BYTES") + 32
        );
        format!(
            "import ReadKinds\n\nnamespace Ghost.ReceiptRead\nopen HeaderParse\n\n\
def head (bs note : Bytes) (salt : Option Bytes) : Appended :=
  ⟨integer (part bs {} 4),integer (part bs {} 4),part bs {} 32,note,salt⟩

def decode (mode : Layout) (ts : List Bytes) (d : Bytes) : Record :=
  let marker := ts[markerSlot]?.getD []
  match mode with
  | .commit =>
    .commit (head d (part d {} noteBytes) (some (part d {} saltBytes))) (part d {} 32)
  | .shortReveal =>
    let note := part d {} oldNote ++ List.replicate (noteBytes-oldNote) 0
    .reveal (head d note none) marker (part d {} 20) (part d {} 32)
  | .reveal | .policy =>
    .reveal (head d (part d {} noteBytes) none) marker (part d {} 20) (part d {} 32)

end Ghost.ReceiptRead\n",
            offsets["tree_index"],
            offsets["position"],
            offsets["leaf"],
            c["note"],
            c["salt"],
            c["v"],
            v1["note"],
            v1["recipient"],
            v1["out"],
            v2["note"],
            v2["recipient"],
            v2["out"]
        )
    }
}

fn main() {
    let mut source = Unit::default();
    source.load(
        syn::parse_file(&fs::read_to_string("native.rs").unwrap())
            .unwrap()
            .items,
    );
    fs::write("ExtractedHeader.lean", source.rlp()).unwrap();
    fs::write("ExtractedRead.lean", source.visitor()).unwrap();
    fs::write("ExtractedFields.lean", source.fields()).unwrap();
}
