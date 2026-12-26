//! Project the supported fee expressions and guards onto the shared quote
//! model. Changed residual syntax is checked by the source pin in project.py.
use std::{collections::BTreeMap, fs};
use syn::{BinOp, Block, Expr, ExprIf, ImplItem, Item, Lit, Stmt, parse_str};

type Values = BTreeMap<String, u128>;

fn number(e: &Expr, vars: &Values) -> u128 {
    match e {
        Expr::Paren(p) => number(&p.expr, vars),
        Expr::Cast(c) if *c.ty == parse_str::<syn::Type>("u64").unwrap() => {
            u64::try_from(number(&c.expr, vars)).unwrap().into()
        }
        Expr::Path(p) => vars[&p.path.get_ident().unwrap().to_string()],
        Expr::Lit(l) => {
            let Lit::Int(n) = &l.lit else {
                panic!("integer")
            };
            n.base10_parse().unwrap()
        }
        Expr::Binary(b) => {
            let x = number(&b.left, vars);
            let y = number(&b.right, vars);
            match b.op {
                BinOp::Add(_) => x.checked_add(y).unwrap(),
                BinOp::Sub(_) => x.checked_sub(y).unwrap(),
                BinOp::Mul(_) => x.checked_mul(y).unwrap(),
                BinOp::Shl(_) => x.checked_shl(y.try_into().unwrap()).unwrap(),
                _ => panic!("constant operation"),
            }
        }
        _ => panic!("constant expression"),
    }
}

fn constants(items: &[Item], vars: &mut Values) {
    for item in items {
        if let Item::Const(c) = item {
            if c.ident != "_" {
                let value = number(&c.expr, vars);
                assert!(vars.insert(c.ident.to_string(), value).is_none());
            }
        }
        if let Item::Mod(m) = item {
            assert_eq!(m.ident, "data");
            let mut local = Values::from([("PROOF_FIELD_BYTES".into(), vars["PROOF_FIELD_BYTES"])]);
            constants(&m.content.as_ref().unwrap().1, &mut local);
            vars.insert("DATA_REVEAL_GAS".into(), local["DATA_REVEAL_GAS"]);
        }
    }
}

fn value(s: &Stmt) -> &Expr {
    match s {
        Stmt::Expr(e, _) => e,
        Stmt::Local(l) => &l.init.as_ref().unwrap().expr,
        _ => panic!("fee statement"),
    }
}

fn expect(e: &Expr, pattern: &str) {
    assert_eq!(e, &parse_str::<Expr>(pattern).unwrap());
}

fn branch(s: &Stmt) -> &ExprIf {
    let Expr::If(i) = value(s) else {
        panic!("fee guard")
    };
    i
}

fn class(e: &Expr, vars: &Values) -> (u128, u128) {
    let Expr::Match(m) = e else {
        panic!("fee class")
    };
    expect(&m.expr, "self");
    let [coin, data] = &m.arms[..] else {
        panic!("two classes")
    };
    for (arm, name) in [(coin, "Coin"), (data, "Data")] {
        let syn::Pat::Path(path) = &arm.pat else {
            panic!("class name")
        };
        assert_eq!(
            path.path,
            parse_str::<syn::Path>(&format!("Self::{name}")).unwrap()
        );
        assert!(arm.guard.is_none());
    }
    (number(&coin.body, vars), number(&data.body, vars))
}

fn compare(e: &Expr, left: &str, right: &str) -> &'static str {
    let Expr::Binary(b) = e else {
        panic!("comparison")
    };
    expect(&b.left, left);
    expect(&b.right, right);
    match b.op {
        BinOp::Gt(_) => ">",
        BinOp::Ge(_) => "≥",
        BinOp::Lt(_) => "<",
        BinOp::Le(_) => "≤",
        BinOp::Eq(_) => "=",
        BinOp::Ne(_) => "≠",
        _ => panic!("comparison"),
    }
}

fn failure(i: &ExprIf) -> String {
    assert!(i.else_branch.is_none());
    let [s] = &i.then_branch.stmts[..] else {
        panic!("failure")
    };
    for name in ["Range", "Amount", "Cover", "Header", "Window"] {
        if value(s) == &parse_str::<Expr>(&format!("return Err(FeeError::{name})")).unwrap() {
            return name.to_lowercase();
        }
    }
    panic!("unknown fee error")
}

// Translate only exact operands with a literal divisor or positive additive step.
fn binary(e: &Expr, div: bool) -> (&Expr, u128) {
    let Expr::Binary(b) = e else {
        panic!("binary fee expression")
    };
    assert!(matches!(
        (&b.op, div),
        (BinOp::Div(_), true) | (BinOp::Add(_), false)
    ));
    (&b.left, number(&b.right, &Values::new()))
}

fn divisor(e: &Expr, input: &str) -> u128 {
    let (lhs, d) = binary(e, true);
    expect(lhs, input);
    assert!(d > 0);
    d
}

fn method<'a>(e: &'a Expr, name: &str) -> (&'a Expr, &'a Expr) {
    let Expr::MethodCall(m) = e else {
        panic!("fee method")
    };
    assert_eq!(m.method, name);
    assert_eq!(m.args.len(), 1);
    (&m.receiver, &m.args[0])
}

fn checked<'a>(e: &'a Expr, input: &str) -> &'a Expr {
    let (add, err) = method(e, "ok_or");
    expect(err, "FeeError::Range");
    let (base, argument) = method(add, "checked_add");
    expect(base, input);
    argument
}

fn main() {
    let items = syn::parse_file(&fs::read_to_string("native.rs").unwrap())
        .unwrap()
        .items;
    let mut vars = Values::new();
    constants(&items, &mut vars);
    let width = vars["WINDOW"];
    assert!(width > 0);
    let mut methods = BTreeMap::new();
    for item in &items {
        match item {
            Item::Fn(f) if f.sig.ident == "child_base_fee" => {
                methods.insert(f.sig.ident.to_string(), &*f.block);
            }
            Item::Impl(i) if i.trait_.is_none() => {
                for entry in &i.items {
                    if let ImplItem::Fn(f) = entry {
                        assert!(methods.insert(f.sig.ident.to_string(), &f.block).is_none());
                    }
                }
            }
            _ => (),
        }
    }
    let body = |name: &str| &methods[name].stmts[..];
    let exact =
        |name: &str, text: &str| assert_eq!(methods[name], &parse_str::<Block>(text).unwrap());
    exact("tip_height", "{ self.tail.tip_height }");
    exact(
        "first_height",
        "{ self.tail.leaf_count - self.tail.headers.len() as u64 }",
    );
    exact(
        "header_at",
        r#"{
        let index = usize::try_from(height.checked_sub(self.first_height())?).ok()?;
        self.tail.headers.get(index).map(Vec::as_slice)
    }"#,
    );
    let Expr::Call(call) = value(&body("gas")[0]) else {
        panic!("gas")
    };
    expect(&call.func, "u128::from");
    let (coin_gas, data_gas) = class(&call.args[0], &vars);
    let (coin_max, data_max) = class(value(&body("maximum")[0]), &vars);

    let [target, bad, change, rise] = body("child_base_fee") else {
        panic!("child fee")
    };
    let half = divisor(value(target), "limit");
    let bad = branch(bad);
    let Expr::Binary(invalid) = &*bad.cond else {
        panic!("invalid parent")
    };
    assert!(matches!(invalid.op, BinOp::Or(_)));
    expect(&invalid.left, "target == 0");
    let used = compare(&invalid.right, "used", "limit");
    let invalid_error = failure(bad);
    let down = divisor(
        value(change),
        "base.checked_mul(u128::from(used.abs_diff(target))).ok_or(FeeError::Range)? / u128::from(target)",
    );
    let rise = branch(rise);
    let higher = compare(&rise.cond, "used", "target");
    let incr = checked(value(&rise.then_branch.stmts[0]), "base");
    let (v, minimum) = method(incr, "max");
    expect(v, "change");
    let min_step = number(minimum, &vars);
    expect(
        &rise.else_branch.as_ref().unwrap().1,
        "{base.checked_sub(change).ok_or(FeeError::Range)}",
    );

    let [step, price, base, total] = body("window_fee") else {
        panic!("window fee")
    };
    let (terms, extra) = binary(value(step), false);
    let Expr::Binary(sum) = terms else {
        panic!("window sum")
    };
    assert!(matches!(sum.op, BinOp::Add(_)));
    let growth = divisor(&sum.left, "reference");
    let rounding = divisor(&sum.right, "reference");
    expect(
        value(price),
        "reference.checked_add(step).ok_or(FeeError::Range)?",
    );
    expect(
        value(base),
        "price.checked_mul(self.gas()).ok_or(FeeError::Range)?",
    );
    let (base, scale) = method(checked(value(total), "base"), "div_ceil");
    expect(base, "base");
    let den = number(scale, &vars);
    let pad = den.checked_sub(1).unwrap();

    let [amount, cover, ok] = body("covered") else {
        panic!("coverage")
    };
    expect(
        &branch(amount).cond,
        "!(1..=self.maximum()).contains(&total)",
    );
    let amount_error = failure(branch(amount));
    let cover_error = failure(branch(cover));
    let cover_op = compare(&branch(cover).cond, "next_base", "total / self.gas()");
    expect(value(ok), "Amount::new(total).map_err(|_| FeeError::Range)");

    let [
        fields,
        tip,
        next,
        parent,
        beta,
        start,
        reference,
        quote,
        ask,
        finish,
    ] = body("quote")
    else {
        panic!("fee quote")
    };
    expect(
        value(fields),
        r#"|height| {
        let header = chain.header_at(height).ok_or(FeeError::Header)?;
        fee_fields(header).ok_or(FeeError::Header)
    }"#,
    );
    expect(value(tip), "chain.tip_height()");
    expect(value(next), "tip.checked_add(1).ok_or(FeeError::Range)?");
    expect(value(parent), "fields(tip)?");
    expect(value(beta), "child_base_fee(limit, used, base)?");
    expect(value(start), "next - next % WINDOW");
    expect(
        value(reference),
        "if start == next {next_base} else {fields(start)?.2}",
    );
    expect(value(quote), "self.window_fee(reference)?");
    expect(value(finish), "self.covered(total,next_base)");
    let ask = branch(ask);
    let Expr::Let(requested) = &*ask.cond else {
        panic!("payment option")
    };
    expect(&requested.expr, "requested");
    let [bounds, other] = &ask.then_branch.stmts[..] else {
        panic!("request")
    };
    expect(
        &branch(bounds).cond,
        "!(1..=self.maximum()).contains(&paid)",
    );
    let request_error = failure(branch(bounds));
    let other = branch(other);
    let current_op = compare(&other.cond, "paid", "total");
    let [prior, again, reject] = &other.then_branch.stmts[..] else {
        panic!("prior")
    };
    expect(
        value(prior),
        "start.checked_sub(WINDOW).ok_or(FeeError::Window)?",
    );
    expect(
        value(again),
        "total = self.window_fee(fields(previous)?.2)?",
    );
    let prior_op = compare(&branch(reject).cond, "paid", "total");
    let prior_error = failure(branch(reject));
    print!(
        r#"import FeeTypes

namespace Ghost.AdmissionFees
open Quote RevealEncoding

def headerAt (t : Tail) (h : Nat) :=
  let initial := t.count - t.headers.length
  if h < initial then none else t.headers[h-initial]?

def profile (t : Tail) : Profile :=
  ⟨t.tip,fun h => (headerAt t h).bind fun raw =>
    (HeaderParse.feeFields raw).map fun (limit,used,base) => ⟨limit,used,base⟩⟩

def gas : Kind → Nat
  | .coin => {coin_gas}
  | .data => {data_gas}

def maximum : Kind → Nat
  | .coin => {coin_max}
  | .data => {data_max}

def width : Nat := {width}
def first (p : Profile) := p.height - p.height % width
def earlier (p : Profile) := first p - width
def targetOf (p : Parent) := p.limit / {half}
def difference (p : Parent) := max (p.used - targetOf p) (targetOf p - p.used)
def change (p : Parent) := p.base * difference p / targetOf p / {down}
def childOf (p : Parent) :=
  if p.used {higher} targetOf p then p.base + max (change p) {min_step} else p.base - change p

def total (k : Kind) (ref : Nat) :=
  let step := ref / {growth} + ref / {rounding} + {extra}
  let base := (ref + step) * gas k
  base + (base + {pad}) / {den}

def currentRef (p : Profile) :=
  if first p = p.height then childOf p.parent else ((p.fields (first p)).map Parent.base).getD 0
def priorRef (p : Profile) := ((p.fields (earlier p)).map Parent.base).getD 0

def prepare (p : Profile) : Option QuoteFault :=
  let v := p.parent
  if 2^64 ≤ p.height then some .range
  else if (p.fields p.tip).isNone then some .header
  else if targetOf v = 0 ∨ v.used {used} v.limit then some .{invalid_error}
  else if 2^128 ≤ v.base * difference v ∨ 2^128 ≤ childOf v then some .range
  else if first p ≠ p.height ∧ (p.fields (first p)).isNone then some .header
  else none

def allowed (k : Kind) (fee : Nat) := decide (1 ≤ fee ∧ fee ≤ maximum k)

def covered (k : Kind) (v beta : Nat) : Outcome :=
  if !allowed k v then .failed .{amount_error}
  else if beta {cover_op} v / gas k then .failed .{cover_error}
  else .fee v

def prior (k : Kind) (p : Profile) (paid : Nat) : Outcome :=
  let v := total k (priorRef p)
  if first p < width then .failed .window
  else if (p.fields (earlier p)).isNone then .failed .header
  else if 2^128 ≤ v then .failed .range
  else if paid {prior_op} v then .failed .{prior_error}
  else covered k v (childOf p.parent)

def request (k : Kind) (p : Profile) (paid : Nat) : Outcome :=
  let v := total k (currentRef p)
  if !allowed k paid then .failed .{request_error}
  else if paid {current_op} v then prior k p paid
  else covered k v (childOf p.parent)

def quote (k : Kind) (p : Profile) (wanted : Option Nat) : Outcome :=
  match prepare p with
  | some why => .failed why
  | none =>
    let v := total k (currentRef p)
    if 2^128 ≤ v then .failed .range
    else match wanted with
      | none => covered k v (childOf p.parent)
      | some paid => request k p paid

end Ghost.AdmissionFees
"#
    );
}
