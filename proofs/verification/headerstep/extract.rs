//! Project the header admission guards from syn's typed expression tree.
//! Match the exact mutation order and check both sequential and grouped paths.
use std::{collections::BTreeMap, fs};
use syn::{
    BinOp, Block, Expr, File, ImplItem, Item, Lit, Stmt, parse_str,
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
#[derive(Default)]
struct Gates {
    terms: BTreeMap<&'static str, String>,
    flags: Vec<bool>,
}
impl Gates {
    fn normalized(&mut self, f: &File, name: &str, template: &str) {
        let mut stmts = body(f, name).to_vec();
        for stmt in &mut stmts {
            self.visit_stmt_mut(stmt);
        }
        expect(&stmts, template);
    }
    fn save(&mut self, e: &mut Expr, key: &'static str, value: String) {
        assert!(self.terms.insert(key, value).is_none());
        *e = parse_str(key).unwrap();
    }
}
impl VisitMut for Gates {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Expr::MethodCall(call) = e {
            if call.method == "add" && eq(&call.receiver, "self") {
                assert_eq!(call.args.len(), 3);
                let Expr::Lit(lit) = &call.args[2] else {
                    panic!("expected seal flag")
                };
                let Lit::Bool(flag) = &lit.lit else {
                    panic!("expected boolean")
                };
                self.flags.push(flag.value);
                call.args[2] = parse_str("flag").unwrap();
                return;
            }
            if call.method == "take" && eq(&call.receiver, "headers.iter()") {
                assert_eq!(call.args.len(), 1);
                let limit = number(&call.args[0]);
                self.save(e, "window", limit.to_string());
                return;
            }
        }
        if let Expr::Binary(b) = &*e {
            let l = &b.left;
            let r = &b.right;
            let guard = if eq(l, "parent_number.checked_add(1)") && eq(r, "Some(fields.number)") {
                Some((
                    "number_test",
                    format!(
                        "(if height + 1 < 2^64 then some (height+1) else none) {} some number",
                        cmp(&b.op)
                    ),
                ))
            } else if eq(l, "fields.timestamp") && eq(r, "parent_time") {
                Some(("time_test", format!("time {} prev", cmp(&b.op))))
            } else if eq(l, "fields.timestamp") && eq(r, "TIMESTAMP_LIMIT") {
                Some(("cap_test", format!("time {} timeLimit", cmp(&b.op))))
            } else if eq(l, "U256::from_be_bytes(&fields.difficulty)") && eq(r, "Some(required)") {
                Some(("value_test", format!("value {} required", cmp(&b.op))))
            } else if eq(r, "now.saturating_add(self.params.future_drift)") {
                let name = if eq(l, "time") {
                    "run_time"
                } else {
                    assert!(eq(l, "fields.timestamp"));
                    "ahead_test"
                };
                Some((name, format!("time {} min (c.now + c.drift) (2^64-1)", cmp(&b.op))))
            } else if eq(l, "total_work") && eq(r, "best_work") {
                Some(("score_test", format!("total {} best", cmp(&b.op))))
            } else if eq(l, "self.best_hash()") && eq(r, "fields.parent_hash") {
                Some(("extends_test", format!("tip {} parent", cmp(&b.op))))
            } else if eq(l, "headers.len()") {
                Some(("input_test", format!("count {} {}", cmp(&b.op), number(r))))
            } else if eq(l, "rayon::current_num_threads()") {
                Some(("workers_test", format!("workers {} {}", cmp(&b.op), number(r))))
            } else if eq(l, "run.len()") {
                Some(("run_test", format!("count {} {}", cmp(&b.op), number(r))))
            } else if eq(l, "fields.parent_hash") && eq(r, "previous") {
                Some(("parent_test", format!("id {} previous", cmp(&b.op))))
            } else if eq(l, "seed_height(fields.number)") && eq(r, "seed") {
                Some(("seed_test", format!("current {} seed", cmp(&b.op))))
            } else {
                None
            };
            if let Some((key, value)) = guard {
                self.save(e, key, value);
                return;
            }
        }
        visit_mut::visit_expr_mut(self, e);
    }
}

fn main() {
    let f = syn::parse_file(&fs::read_to_string("chain.rs").unwrap()).unwrap();
    let mut g = Gates::default();
    expect(
        body(&f, "from_be_bytes"),
        r#"
        let first = be.iter().position(|&b| b != 0).unwrap_or(be.len()); let digits = &be[first..]; if
        digits.len() > 32 { return None; } let mut padded = [0u8; 32]; padded[32 -
        digits.len()..].copy_from_slice(digits); let mut limbs = [0u64; 4]; for (i, chunk) in
        padded.chunks_exact(8).enumerate() { limbs[3 - i] = u64::from_be_bytes(chunk.try_into().expect("8 bytes")); } Some(Self(limbs))"#,
    );
    expect(
        body(&f, "to_be_bytes"),
        r#"
        let mut out = [0u8; 32]; for (i, chunk) in out.chunks_exact_mut(8).enumerate() {
        chunk.copy_from_slice(&self.0[3 - i].to_be_bytes()); } out"#,
    );
    expect(
        body(&f, "checked_add"),
        r#"
        let mut out = [0u64; 4]; let mut carry = false; for (i, limb) in out.iter_mut().enumerate() { let (sum,
        c1) = self.0[i].overflowing_add(other.0[i]); let (sum, c2) = sum.overflowing_add(u64::from(carry)); *limb
        = sum; carry = c1 || c2; } if carry { None } else { Some(Self(out)) }"#,
    );
    expect(
        body(&f, "cmp"),
        r#"
        self.0.iter().rev().cmp(other.0.iter().rev())"#,
    );
    expect(
        body(&f, "partial_cmp"),
        r#"
        Some(self.cmp(other))"#,
    );
    expect(
        body(&f, "best_hash"),
        r#"
        *self.best.last().expect("the trusted start is always held")"#,
    );
    expect(
        body(&f, "best_height"),
        r#"
        self.start_height + (self.best.len() - 1) as u64"#,
    );
    expect(
        body(&f, "best_total_work"),
        r#"
        self.headers[&self.best_hash()].total_work"#,
    );
    expect(
        body(&f, "contains"),
        r#"
        self.headers.contains_key(hash)"#,
    );
    expect(
        body(&f, "best_hash_at"),
        r#"
        let offset = usize::try_from(height.checked_sub(self.start_height)?).ok()?;
        self.best.get(offset).copied()"#,
    );
    expect(
        body(&f, "add_header"),
        r#"
        self.add_parsed_header(&ParsedHeader::parse(header).map_err(ChainError::Header)?, now)"#,
    );
    expect(
        body(&f, "add_saved_header"),
        r#"
        self.add_saved_parsed_header(&ParsedHeader::parse(header).map_err(ChainError::Header)?, now)"#,
    );
    expect(
        body(&f, "add_parsed_headers"),
        r#"
        let mut added = Vec::new(); while added.len() < headers.len() { #[cfg(feature = "parallel-headers")]
        match self.add_run(&headers[added.len()..], now, &mut added) { Ok(true) => continue, Ok(false) => {}
        Err(e) => return (added, Some(e)), } match self.add_parsed_header(&headers[added.len()], now) {
        Ok(outcome) => added.push(outcome), Err(e) => return (added, Some(e)), } } (added, None)"#,
    );
    expect(
        body(&f, "add"),
        r#"
        let fields = parsed.fields(); if self.headers.contains_key(&fields.hash) { return Ok(Added::AlreadyHeld);
        } let parent = self.headers.get(&fields.parent_hash).ok_or(ChainError::UnknownParent)?; let (required,
        total_work) = self.extension(fields, parent.number, parent.timestamp, parent.total_work)?; if seal { let
        key = self.key_block(&fields.parent_hash, fields.number).ok_or(ChainError::MissingKeyBlock)?;
        verify_seal(parsed.bytes, &required.to_be_bytes(), self.seal_key(key)).map_err(ChainError::Seal)?; }
        self.admit(parsed, total_work, now)"#,
    );
    g.normalized(
        &f,
        "add_parsed_header",
        r#"
        self.add(header, now, flag)"#,
    );
    g.normalized(
        &f,
        "add_saved_parsed_header",
        r#"
        self.add(header, now, flag)"#,
    );
    g.normalized(
        &f,
        "extension",
        r#"
        if number_test { return Err(ChainError::Number); } if time_test { return
        Err(ChainError::TimestampNotAfterParent); } if cap_test { return Err(ChainError::TimestampOutOfRange); }
        let required = required_difficulty(&self.params, self.genesis_timestamp, fields.number,
        fields.timestamp); if value_test { return Err(ChainError::Difficulty); } let total_work =
        work.checked_add(required).ok_or(ChainError::WorkOverflow)?; Ok((required, total_work))"#,
    );
    g.normalized(
        &f,
        "admit",
        r#"
        let header = parsed.bytes; let fields = parsed.fields(); if ahead_test { return
        Err(ChainError::TooFarAhead); } let best_work = self.best_total_work(); self.headers.insert( fields.hash,
        Held { rlp: header.to_vec(), parent: fields.parent_hash, number: fields.number, timestamp:
        fields.timestamp, total_work, }, ); if score_test { return Ok(Added::SideBranch); } if extends_test {
        self.best.push(fields.hash); return Ok(Added::Extended); } let mut suffix = Vec::new(); let mut hash =
        fields.hash; let mut height = fields.number; while self.best_hash_at(height) != Some(hash) {
        suffix.push(hash); hash = self.headers[&hash].parent; height -= 1; } let removed = self.best_height() -
        height; let added = suffix.len() as u64; self.best.truncate(self.best.len() - removed as usize);
        self.best.extend(suffix.into_iter().rev()); Ok(Added::Reorganised { removed, added })"#,
    );
    g.normalized(
        &f,
        "add_run",
        r#"
        use rayon::prelude::*; if input_test || workers_test { return Ok(false); } let first =
        headers[0].fields(); let Some(parent) = self.headers.get(&first.parent_hash) else { return Ok(false); };
        let seed = seed_height(first.number); let mut previous = first.parent_hash; let mut height =
        parent.number; let mut time = parent.timestamp; let mut work = parent.total_work; let mut run =
        Vec::with_capacity(8); for h in window { let fields = h.fields(); if parent_test || seed_test ||
        self.contains(&fields.hash) || headers[..run.len()].iter().any(|other| other.fields().hash ==
        fields.hash) { break; } let Ok((required, total)) = self.extension(fields, height, time, work) else {
        break; }; run.push((h, required, total)); previous = fields.hash; height = fields.number; time =
        fields.timestamp; work = total; if run_time { break; } } if run_test { return Ok(false); } let key =
        self.key_block(&first.parent_hash, first.number).ok_or(ChainError::MissingKeyBlock)?; let cache =
        self.seal_key(key); let checked: Vec<_> = run.par_iter() .map(|(h, required, _)| verify_seal(h.bytes,
        &required.to_be_bytes(), cache)) .collect(); for ((header, _, total), result) in
        run.into_iter().zip(checked) { result.map_err(ChainError::Seal)?; added.push(self.admit(header, total,
        now)?); } Ok(true)"#,
    );
    let [regular, saved] = g.flags[..] else {
        panic!("expected two parse routes")
    };
    let limits: Vec<_> = f
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Const(c) if c.ident == "TIMESTAMP_LIMIT" => Some(&*c.expr),
            _ => None,
        })
        .collect();
    let [Expr::Binary(b)] = limits[..] else {
        panic!("timestamp limit")
    };
    assert!(matches!(b.op, BinOp::Shl(_)));
    let cap = format!("{} <<< {}", number(&b.left), number(&b.right));
    let t = g.terms;
    assert_eq!(t["ahead_test"], t["run_time"]);
    let result = format!(
        "import StepTypes

namespace Ghost.HeaderStep

open Ghost.HeaderParse

def timeLimit : Nat := {cap}
def batchLimit : Nat := {}
def regular : Bool := {regular}
def saved : Bool := {saved}
abbrev badNumber (height number : Nat) :=
  {}
abbrev badTime (time prev : Nat) := {}
abbrev outOfRange (time : Nat) := {}
abbrev wrong (value required : Nat) := {}
abbrev ahead (c : Inputs) (time : Nat) := {}
abbrev loses (total best : Nat) := {}
abbrev direct (tip parent : Nat) := {}
abbrev shortInput (count workers : Nat) := {} ∨ {}
abbrev shortRun (count : Nat) := {}
abbrev unrelated (id previous : Nat) := {}
abbrev changedSeed (current seed : Nat) := {}

def extension (c : Inputs) (p : Block) (h : Parsed) : Decision Nat :=
  if badNumber p.number h.fields.number then .error .number
  else if badTime h.fields.timestamp p.time then .error .timestampNotAfterParent
  else if outOfRange h.fields.timestamp then .error .timestampOutOfRange
  else if wrong (amount h) (threshold c h) then .error .difficulty
  else
    match Clock.checkedSum p.total (threshold c h) with
    | none => .error .workOverflow
    | some total => .ok total

end Ghost.HeaderStep\n",
        t["window"],
        t["number_test"],
        t["time_test"],
        t["cap_test"],
        t["value_test"],
        t["ahead_test"],
        t["score_test"],
        t["extends_test"],
        t["input_test"],
        t["workers_test"],
        t["run_test"],
        t["parent_test"],
        t["seed_test"]
    );
    fs::write("ExtractedStep.lean", result).unwrap();
}
