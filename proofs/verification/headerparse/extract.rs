//! Project the Rust field table, reader indices and guard expressions.
//! Keep all other statements fixed, including early returns and exact slices.
use std::{collections::BTreeMap, fmt::Write, fs};
use syn::{
    BinOp, Block, Expr, File, ImplItem, Item, Lit, Pat, Stmt, parse_str,
    visit_mut::{self, VisitMut},
};

fn body<'a>(f: &'a File, name: &str) -> &'a [Stmt] {
    let mut found = Vec::new();
    for item in &f.items {
        match item {
            Item::Fn(f) if f.sig.ident == name => found.push(&f.block.stmts[..]),
            Item::Impl(i) => {
                for m in &i.items {
                    if let ImplItem::Fn(f) = m
                        && f.sig.ident == name
                    {
                        found.push(&f.block.stmts[..]);
                    }
                }
            }
            _ => {}
        }
    }
    assert_eq!(found.len(), 1, "expected one {name}");
    found[0]
}
fn expect(stmts: &[Stmt], template: &str) {
    assert_eq!(stmts, parse_str::<Block>(&format!("{{{template}}}")).unwrap().stmts);
}
fn eq(e: &Expr, s: &str) -> bool {
    *e == parse_str::<Expr>(s).unwrap()
}

fn number(e: &Expr) -> u64 {
    let Expr::Lit(x) = e else { panic!("expected literal") };
    let Lit::Int(n) = &x.lit else {
        panic!("expected integer")
    };
    n.base10_parse().unwrap()
}

fn table(f: &File, out: &mut String) {
    let mut constants = BTreeMap::new();
    for item in &f.items {
        if let Item::Const(c) = item {
            assert!(constants.insert(c.ident.to_string(), &*c.expr).is_none());
        }
    }
    for (rust, lean) in [
        ("HEADER_FIELDS", "fieldCount"),
        ("PARENT_HASH", "parentSlot"),
        ("DIFFICULTY", "difficultySlot"),
        ("NUMBER", "numberSlot"),
        ("TIMESTAMP", "timeSlot"),
    ] {
        writeln!(out, "def {lean} : Nat := {}", number(constants[rust])).unwrap();
    }
    let Expr::Array(a) = constants["FIELDS"] else {
        panic!("expected field table")
    };
    assert_eq!(a.elems.len() as u64, number(constants["HEADER_FIELDS"]));
    let mut fields = Vec::new();
    for item in &a.elems {
        let Expr::Call(c) = item else {
            panic!("expected field rule")
        };
        let name = if eq(&c.func, "Field::Fixed") {
            "fixed"
        } else if eq(&c.func, "Field::Int") {
            "int"
        } else {
            assert!(eq(&c.func, "Field::Bytes"));
            "bytes"
        };
        assert_eq!(c.args.len(), 1);
        fields.push(format!(".{name} {}", number(&c.args[0])));
    }
    writeln!(out, "\ndef rules : List Rule :=\n  [{}]\n", fields.join(",")).unwrap();
}

fn comparison(op: &BinOp, negate: bool) -> &'static str {
    let (yes, no) = match op {
        BinOp::Eq(_) => ("=", "≠"),
        BinOp::Ne(_) => ("≠", "="),
        BinOp::Lt(_) => ("<", "≥"),
        BinOp::Le(_) => ("≤", ">"),
        BinOp::Gt(_) => (">", "≤"),
        BinOp::Ge(_) => ("≥", "<"),
        _ => panic!("unsupported comparison"),
    };
    if negate { no } else { yes }
}

fn tag_range(p: &Pat) -> (u64, u64) {
    let Pat::Range(range) = p else {
        panic!("expected tag range")
    };
    assert!(matches!(range.limits, syn::RangeLimits::Closed(_)));
    (
        number(range.start.as_ref().unwrap()),
        number(range.end.as_ref().unwrap()),
    )
}

fn bases(e: &Expr, list: bool) -> (u64, u64) {
    let Expr::Tuple(t) = e else {
        panic!("expected tag bases")
    };
    assert_eq!(t.elems.len(), 3);
    assert!(eq(&t.elems[0], if list { "true" } else { "false" }));
    (number(&t.elems[1]), number(&t.elems[2]))
}

#[derive(Default)]
struct Gates {
    terms: BTreeMap<&'static str, String>,
    reads: Vec<u64>,
}

impl Gates {
    fn normalized(&mut self, f: &File, name: &str, template: &str) {
        let mut stmts = body(f, name).to_vec();
        for stmt in &mut stmts {
            self.visit_stmt_mut(stmt);
        }
        expect(&stmts, template);
    }
    fn tags(&mut self, m: &syn::ExprMatch) {
        assert!(m.arms.iter().all(|a| a.guard.is_none()));
        let [atom, bytes, list] = &m.arms[..] else {
            panic!("expected three tag cases")
        };
        let (start, low) = tag_range(&atom.pat);
        let (middle, high) = tag_range(&bytes.pat);
        assert_eq!(start, 0);
        assert_eq!(middle, low + 1);
        assert!(matches!(list.pat, Pat::Wild(_)));
        assert!(eq(&atom.body, "return Ok((false,0,1))"));
        let (short, long) = bases(&bytes.body, false);
        let (list_short, list_long) = bases(&list.body, true);
        let text = format!(
            "def base (list : Bool) : Nat := if list then {list_short} else {short}
def longTag (list : Bool) : Nat := if list then {list_long} else {long}
abbrev literal (tag : Nat) := tag ≤ {low}
def isList (tag : Nat) := decide ({high} < tag)"
        );
        assert!(self.terms.insert("tag_ranges", text).is_none());
    }
}

impl VisitMut for Gates {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Expr::Match(m) = &*e
            && eq(&m.expr, "first")
        {
            self.tags(m);
            *e = parse_str("tag_ranges").unwrap();
            return;
        }
        if let Expr::Call(c) = &*e
            && eq(&c.func, "field")
        {
            assert_eq!(c.args.len(), 1);
            *e = {
                let n = self.reads.len();
                self.reads.push(number(&c.args[0]));
                parse_str(&format!("read{n}")).unwrap()
            };
            return;
        }
        if let Expr::Binary(b) = &*e {
            let l = &b.left;
            let r = &b.right;
            let guard = if eq(l, "first") && eq(r, "long_base") && !matches!(b.op, BinOp::Sub(_)) {
                Some(("short_test", format!("tag {} longTag list", comparison(&b.op, false))))
            } else if eq(l, "*bytes.get(at+1).ok_or(HeaderError::NonCanonicalRlp)?") {
                Some((
                    "literal_test",
                    format!("first {} {}", comparison(&b.op, false), number(r)),
                ))
            } else if eq(l, "size") {
                Some(("size_test", format!("width {} {}", comparison(&b.op, false), number(r))))
            } else if eq(l, "next") && eq(r, "end") {
                Some(("span_test", format!("next {} endPos", comparison(&b.op, false))))
            } else if eq(l, "end") && eq(r, "bytes.len()") {
                let name = if self.terms.contains_key("outer_test") {
                    "tail_test"
                } else {
                    "outer_test"
                };
                Some((name, format!("endPos {} total", comparison(&b.op, false))))
            } else if eq(l, "count") && eq(r, "HEADER_FIELDS") {
                Some(("count_test", format!("count {} fieldCount", comparison(&b.op, false))))
            } else if eq(l, "len") && eq(r, "width") {
                Some(("width_test", format!("v.length {} width", comparison(&b.op, false))))
            } else if eq(l, "len") && eq(r, "size") {
                let name = if self.terms.contains_key("fixed_test") {
                    "bytes_test"
                } else {
                    "fixed_test"
                };
                Some((name, format!("v.length {} size", comparison(&b.op, true))))
            } else if eq(l, "len") && matches!(b.op, BinOp::Lt(_) | BinOp::Le(_)) {
                Some(("length_test", format!("len {} {}", comparison(&b.op, false), number(r))))
            } else {
                None
            };
            if let Some((key, value)) = guard {
                assert!(self.terms.insert(key, value).is_none(), "duplicate {key}");
                *e = parse_str(key).unwrap();
                return;
            }
        }
        visit_mut::visit_expr_mut(self, e)
    }
}

fn main() {
    let f = syn::parse_file(&fs::read_to_string("header.rs").unwrap()).unwrap();
    let mut g = Gates::default();
    expect(
        body(&f, "value"),
        r#"
        let (start, len) = self.fields[index]; &bytes[start..start + len]"#,
    );
    expect(
        body(&f, "integer"),
        r#"
        be.iter().fold(0u64, |acc, &b| (acc << 8) | u64::from(b))"#,
    );
    expect(
        body(&f, "parse"),
        r#"
        Ok(Self { bytes, fields: header_fields(bytes)? })"#,
    );
    expect(
        body(&f, "fields"),
        r#"
        &self.fields"#,
    );
    expect(
        body(&f, "receipt_header"),
        r#"
        let decoded = decode(header)?; let root = decoded.value(header, 5).try_into().map_err(|_|
        HeaderError::FieldSize)?; Ok((link_fields(header, &decoded), root))"#,
    );
    expect(
        body(&f, "link_fields"),
        r#"
        HeaderFields { hash: keccak256(header), parent_hash: decoded.value(header,
        PARENT_HASH).try_into().expect("a fixed 32-byte field"), difficulty: decoded.value(header,
        DIFFICULTY).to_vec(), number: integer(decoded.value(header, NUMBER)), timestamp:
        integer(decoded.value(header, TIMESTAMP)), }"#,
    );
    expect(
        body(&f, "header_fields"),
        r#"
        let decoded = decode(header)?; Ok(link_fields(header, &decoded))"#,
    );
    g.normalized(
        &f,
        "prefix",
        r#"
        let first = *bytes.get(at).ok_or(HeaderError::NonCanonicalRlp)?; let (list, short_base, long_base) =
        tag_ranges; if short_test { let len = usize::from(first - short_base); if !list && len == 1 &&
        literal_test { return Err(HeaderError::NonCanonicalRlp); } return Ok((list, 1, len)); } let size =
        usize::from(first - long_base); let digits = bytes.get(at + 1..at + 1 +
        size).ok_or(HeaderError::NonCanonicalRlp)?; if digits[0] == 0 || size_test { return
        Err(HeaderError::NonCanonicalRlp); } let len = digits.iter().fold(0usize, |acc, &d| (acc << 8) |
        usize::from(d)); if length_test { return Err(HeaderError::NonCanonicalRlp); } Ok((list, 1 + size, len))"#,
    );
    g.normalized(
        &f,
        "item_span",
        r#"
        let start = at.checked_add(header)?; let next = start.checked_add(len).filter(|&next| span_test)?;
        Some((start, next))"#,
    );
    g.normalized(
        &f,
        "decode",
        r#"
        let (list, header, len) = prefix(bytes, 0)?; if !list { return Err(HeaderError::NonCanonicalRlp); } let
        end = header.checked_add(len).filter(|&end| outer_test).ok_or(HeaderError::NonCanonicalRlp)?; let
        mut fields = [(0, 0); HEADER_FIELDS]; let mut count = 0; let mut at = header; let mut nested = false;
        while at < end { let (is_list, item_header, item_len) = prefix(bytes, at)?; let (start, next) =
        item_span(at, item_header, item_len, end).ok_or(HeaderError::NonCanonicalRlp)?; nested |= is_list; if let
        Some(field) = fields.get_mut(count) { *field = (start, item_len); } count += 1; at = next; } if tail_test
        { return Err(HeaderError::TrailingBytes); } if nested || count_test { return Err(HeaderError::ItemCount);
        } for (&(_, len), rule) in fields.iter().zip(FIELDS) { match rule { Field::Fixed(size) if fixed_test =>
        return Err(HeaderError::FieldSize), Field::Bytes(size) if bytes_test => return
        Err(HeaderError::FieldSize), _ => {} } } for (&(start, len), rule) in fields.iter().zip(FIELDS) { if let
        Field::Int(width) = rule { if len > 0 && bytes[start] == 0 { return
        Err(HeaderError::NonCanonicalInteger); } if width_test { return Err(HeaderError::IntegerRange); } } }
        Ok(Decoded { fields })"#,
    );
    g.normalized(
        &f,
        "execution_roots",
        r#"
        let decoded = decode(header)?; let field = |i| decoded.value(header, i).try_into().map_err(|_|
        HeaderError::FieldSize); Ok((read0?, read1?))"#,
    );
    g.normalized(
        &f,
        "fee_fields",
        r#"
        let decoded = decode(header).ok()?; let field = |index| decoded.value(header, index); let mut fee = [0;
        16]; let base = read2; let start = fee.len().checked_sub(base.len())?;
        fee[start..].copy_from_slice(base); Some((integer(read3), integer(read4), u128::from_be_bytes(fee)))"#,
    );
    let [tx, receipt, fee, limit, used] = g.reads[..] else {
        panic!("expected five field reads")
    };
    assert_eq!(receipt, 5, "receipt_header uses field 5");
    let mut out = String::from("import HeaderTypes\n\nnamespace Ghost.HeaderParse\n\n");
    table(&f, &mut out);
    writeln!(
        out,
        "def txSlot : Nat := {tx}
def receiptSlot : Nat := {receipt}
def gasLimitSlot : Nat := {limit}
def gasUsedSlot : Nat := {used}
def feeSlot : Nat := {fee}\n"
    )
    .unwrap();

    let t = g.terms;
    writeln!(
        out,
        "{}
abbrev short (list : Bool) (tag : Nat) := {}
abbrev redundant (list : Bool) (len first : Nat) := list = false ∧ len = 1 ∧ {}
abbrev invalidLength (first width : Nat) := first = 0 ∨ {}
abbrev tooSmall (len : Nat) := {}
abbrev fitsEnd (next endPos : Nat) := {}
abbrev fitsOuter (endPos total : Nat) := {}
abbrev trailing (endPos total : Nat) := {}
abbrev badCount (nested : Bool) (count : Nat) := nested = true ∨ {}

def sizeOK (r : Rule) (v : Bytes) : Bool :=
  match r with
  | .fixed size => decide ({})
  | .bytes size => decide ({})
  | .int _ => true

def intError (r : Rule) (v : Bytes) : Option Error :=
  match r with
  | .int width =>
    if v.length > 0 ∧ v.headD 0 = 0 then some .nonCanonicalInteger
    else if {} then some .integerRange else none
  | _ => none

end Ghost.HeaderParse",
        t["tag_ranges"],
        t["short_test"],
        t["literal_test"],
        t["size_test"],
        t["length_test"],
        t["span_test"],
        t["outer_test"],
        t["tail_test"],
        t["count_test"],
        t["fixed_test"],
        t["bytes_test"],
        t["width_test"]
    )
    .unwrap();
    fs::write("ExtractedHeader.lean", out).unwrap();
}
