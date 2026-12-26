//! Lower the two public coin choices and their checked arithmetic from
//! the exact Rust syntax staged for native compilation. Auxiliary methods
//! are also compiled, tied to their parent proofs and pinned in full.
use std::{collections::BTreeMap, fs};
use syn::{
    BinOp, Block, Expr, ExprBinary, ExprIf, ImplItem, Item, Lit, RangeLimits, Stmt, parse_str,
};

fn expr(text: &str) -> Expr {
    parse_str(text).unwrap()
}
fn get(st: &Stmt) -> &Expr {
    match st {
        Stmt::Expr(e, _) => e,
        Stmt::Local(v) => &v.init.as_ref().unwrap().expr,
        _ => panic!("value"),
    }
}
fn lit(e: &Expr) -> u64 {
    let Expr::Lit(v) = e else { panic!("literal") };
    let Lit::Int(x) = &v.lit else {
        panic!("unsigned integer")
    };
    x.base10_parse().unwrap()
}
fn binary(e: &Expr) -> &ExprBinary {
    let Expr::Binary(b) = e else { panic!("binary") };
    b
}
fn guard(e: &Expr) -> &ExprIf {
    let Expr::If(i) = e else { panic!("condition") };
    assert!(i.else_branch.is_none());
    i
}
fn op(op: &BinOp) -> &'static str {
    match op {
        BinOp::Eq(_) => "=",
        BinOp::Ne(_) => "≠",
        BinOp::Ge(_) => "≥",
        BinOp::Gt(_) => ">",
        BinOp::Lt(_) => "<",
        BinOp::Le(_) => "≤",
        _ => panic!("comparison"),
    }
}
fn error(i: &ExprIf) -> &'static str {
    assert_eq!(i.then_branch.stmts.len(), 1);
    let e = get(&i.then_branch.stmts[0]);
    for (rust, lean) in [
        ("FeeLimit", "feeLimit"),
        ("Amount", "amount"),
        ("Recipient", "recipient"),
        ("WrongKey", "wrongKey"),
        ("Rule", "rule"),
        ("ReservedField", "reserved"),
        ("Reveal(RevealError::NumbersExhausted)", "numbers"),
    ] {
        if *e == expr(&format!("return Err(CoinSpendError::{rust})")) {
            return lean;
        }
    }
    panic!("error")
}
fn add(e: &Expr, receiver: &str) -> u64 {
    let Expr::MethodCall(c) = e else {
        panic!("step")
    };
    assert_eq!(c.method, "checked_add");
    assert_eq!(*c.receiver, expr(receiver));
    assert_eq!(c.args.len(), 1);
    lit(&c.args[0])
}
fn compare(i: &ExprIf) -> String {
    let b = binary(&i.cond);
    let err = error(i);
    for (left, right, l, r) in [
        ("fee", "max_fee", "s.fee", "t.limit"),
        ("fee", "coin.amount", "s.fee", "s.coin.amount"),
        ("coin.marker.as_bytes()", "&[0;32]", "s.coin.marker", "0"),
        ("*recipient", "[0;20]", "t.recipient", "0"),
    ] {
        if *b.left == expr(left) && *b.right == expr(right) {
            return format!("⟨none,failIf ({l} {} {r}) .{err}⟩", op(&b.op));
        }
    }
    panic!("guard")
}
fn part(i: &ExprIf) -> String {
    let Expr::Let(l) = &*i.cond else {
        panic!("partial branch")
    };
    assert_eq!(*l.expr, expr("&action"));
    assert_eq!(i.then_branch.stmts.len(), 1);
    let check = guard(get(&i.then_branch.stmts[0]));
    let Expr::Unary(n) = &*check.cond else {
        panic!("negative guard")
    };
    assert!(matches!(n.op, syn::UnOp::Not(_)));
    let Expr::MethodCall(c) = &*n.expr else {
        panic!("contains")
    };
    assert_eq!(c.method, "contains");
    assert_eq!(c.args.len(), 1);
    assert_eq!(c.args[0], expr("&amount.wei()"));
    let Expr::Paren(p) = &*c.receiver else {
        panic!("parenthesized range")
    };
    let Expr::Range(r) = &*p.expr else {
        panic!("range")
    };
    let lower = lit(r.start.as_ref().unwrap());
    assert_eq!(**r.end.as_ref().unwrap(), expr("available"));
    let upper = match r.limits {
        RangeLimits::Closed(_) => "≤",
        RangeLimits::HalfOpen(_) => "<",
    };
    format!(
        "⟨none,match t.partialAmount with
    | some n => failIf (¬ ({lower} ≤ n ∧ n {upper} s.coin.amount - s.fee)) .{}
    | none => none⟩",
        error(check)
    )
}
fn actions(e: &Expr, step: u64, gates: &mut Vec<String>) {
    let Expr::Match(m) = e else { panic!("action") };
    assert_eq!(*m.expr, expr("&action"));
    assert_eq!(m.arms.len(), 1);
    let Expr::Block(b) = &*m.arms[0].body else {
        panic!("choices")
    };
    let stmts = &b.block.stmts;
    assert_eq!(stmts.len(), 4);
    for s in &stmts[..3] {
        let i = guard(get(s));
        if *i.cond == expr("coin.next_number().is_none()") {
            gates.push(format!(
                "⟨none,failIf (2^64 ≤ s.coin.number + {step}) .{}⟩",
                error(i)
            ));
        } else if matches!(*i.cond, Expr::Let(_)) {
            gates.push(part(i));
        } else {
            gates.push(compare(i));
        }
    }
    assert_eq!(*get(&stmts[3]), expr("*recipient"));
}

fn public(s: &[Stmt], steps: u64) -> (String, String) {
    assert_eq!(s.len(), 19);
    assert_eq!(*get(&s[0]), expr("terms"));
    assert_eq!(*get(&s[1]), expr("self.settled(current,chain_id)?"));
    assert_eq!(*get(&s[2]), expr("self.coin()"));
    assert_eq!(
        *get(&s[3]),
        expr("supplied.open().map_err(|_| CoinSpendError::Rule)?")
    );
    let ownership = guard(get(&s[4]));
    assert_eq!(
        *ownership.cond,
        expr("opening.commitment!=coin.commitment||opening.marker!=coin.marker")
    );
    let mut gates = vec![
        String::from("⟨none,settled s t⟩"),
        format!(
            "⟨some .opening,if s.opening = none then some .rule else
    failIf (s.opening ≠ some (s.coin.leaf,s.coin.marker)) .{}⟩",
            error(ownership)
        ),
    ];
    for st in &s[5..9] {
        let e = get(st);
        if *e == expr("current.coin_reveal_fee()?") {
            gates.push("⟨some .price,priceError s⟩".to_string());
        } else {
            gates.push(compare(guard(e)));
        }
    }
    assert_eq!(*get(&s[9]), expr("coin.amount.wei() - fee.wei()"));
    actions(get(&s[10]), steps, &mut gates);
    assert_eq!(*get(&s[11]), expr(r#"event(".owned")"#));
    assert_eq!(
        *get(&s[12]),
        expr(
            "self.owned_at(current, chain_id)
        .map_err(|_| CoinSpendError::WrongContext)?.ok_or(CoinSpendError::Waiting)?"
        )
    );
    gates.push("⟨some .owned,failIf (s.path = none) (.chain .waiting)⟩".into());
    assert_eq!(
        *get(&s[13]),
        expr("reveal_params(chain_id,current.expected_genesis_hash())")
    );
    gates.push("⟨some .domain,none⟩".into());
    assert_eq!(
        *get(&s[14]),
        expr("RevealTerms {root:root.root, recipient, fee,}")
    );
    assert_eq!(
        *get(&s[15]),
        expr(
            "match action {
        CoinSpend::Partial {amount,..} => {partial_reveal(&params,&input,&choices,amount,supplied)}
        CoinSpend::Full {..} => full_reveal(&params,&input,&choices,supplied),
    }"
        )
    );
    assert_eq!(
        *get(&s[16]),
        expr("result.map_err(CoinSpendError::Reveal)?")
    );
    let post = guard(get(&s[17]));
    let or = binary(&post.cond);
    assert!(matches!(or.op, BinOp::Or(_)));
    let tag = binary(&or.left);
    let marker = binary(&or.right);
    assert_eq!(*tag.left, expr("built.reveal.remainder_tag"));
    assert_eq!(*tag.right, expr("ZERO_TAG"));
    assert_eq!(*marker.left, expr("built.remainder.marker.as_bytes()"));
    assert_eq!(*marker.right, expr("&[0;32]"));
    assert_eq!(
        *get(&s[18]),
        expr(
            "Ok(BuiltCoinReveal {
        params,network:current.network(),commitment:coin.commitment,tree:coin.tree_index,
        position:coin.position,height:root.height,fee,built,
    })"
        )
    );
    let last = format!(
        "failIf (r.tag {} List.replicate 16 0 ∨ r.nextMarker {} List.replicate 32 0) .{}",
        op(&tag.op),
        op(&marker.op),
        error(post)
    );
    (gates.join(",\n  "), last)
}

fn arithmetic(functions: &BTreeMap<String, Block>) -> u64 {
    let find = |name: &str, index: usize| get(&functions[name].stmts[index]);
    let Expr::MethodCall(next) = find("next_number", 0) else {
        panic!("checked successor")
    };
    assert_eq!(next.method, "ok_or");
    assert_eq!(next.args[0], expr("RevealError::NumbersExhausted"));
    let increment = add(&next.receiver, "coin.number");
    for (name, offset) in [("partial_reveal", 0), ("full_reveal", 1)] {
        assert_eq!(*find(name, offset), expr("next_number(coin)?"));
        assert_eq!(
            *find(name, offset + 1),
            expr("build(params,coin,terms,out,number,supplied)")
        );
    }
    assert_eq!(
        *find("full_reveal", 0),
        expr(
            "coin.amount.wei().checked_sub(terms.fee.wei())
        .and_then(|wei| Amount::new(wei).ok())
        .ok_or(RevealError::Proof(ProofError::ConservationFails))?"
        )
    );
    assert_eq!(
        *guard(find("build", 0)).cond,
        expr("params.version != REVEAL_VERSION")
    );
    assert_eq!(
        *find("build", 1),
        expr(
            "coin.amount.wei().checked_sub(out.wei())
        .and_then(|wei| wei.checked_sub(terms.fee.wei()))
        .and_then(|wei| Amount::new(wei).ok())
        .ok_or(RevealError::Proof(ProofError::ConservationFails))?"
        )
    );
    assert_eq!(*find("build", 2), expr("supplied.note"));
    assert_eq!(
        *find("build", 3),
        expr(
            "CoinRevealV2Request {
        root:terms.root,recipient:terms.recipient,out:out.to_bytes(),fee:terms.fee.to_bytes(),
        remainder_note,remainder_tag:supplied.tag,
    }"
        )
    );
    assert_eq!(
        *find("build", 4),
        expr("supplied.respond(params,request,left,number)")
    );
    increment
}

fn main() {
    let mut f = BTreeMap::new();
    let mut constants = BTreeMap::new();
    let file = syn::parse_file(&fs::read_to_string("payment.rs").unwrap()).unwrap();
    for item in file.items {
        match item {
            Item::Const(c) => assert!(constants.insert(c.ident.to_string(), *c.expr).is_none()),
            Item::Fn(func) => assert!(f.insert(func.sig.ident.to_string(), *func.block).is_none()),
            Item::Impl(imp) => {
                for member in imp.items {
                    let ImplItem::Fn(method) = member else {
                        panic!("method")
                    };
                    let name = method.sig.ident.to_string();
                    let name = if name == "next_number" {
                        String::from("next_number_public")
                    } else {
                        name
                    };
                    assert!(f.insert(name, method.block).is_none());
                }
            }
            Item::Enum(_) | Item::Struct(_) => (),
            _ => panic!("declaration"),
        }
    }
    let find = |name: &str| get(&f[name].stmts[0]);
    let Expr::If(i) = find("new") else {
        panic!("amount bound")
    };
    let amount = binary(&i.cond);
    assert_eq!(*amount.left, expr("wei"));
    assert_eq!(*amount.right, expr("V_MAX"));
    let test = op(&amount.op);
    let max = binary(&constants["V_MAX"]);
    assert!(matches!(max.op, BinOp::Sub(_)));
    assert_eq!(lit(&max.right), 1);
    let Expr::Paren(p) = &*max.left else {
        panic!("bound")
    };
    let bits = binary(&p.expr);
    assert!(matches!(bits.op, BinOp::Shl(_)));
    assert_eq!(lit(&bits.left), 1);
    let size = lit(&bits.right);
    assert_eq!(constants["ZERO_TAG"], expr("[0;LOOKUP_TAG_BYTES]"));
    assert_eq!(constants["REVEAL_VERSION"], expr("PROTOCOL_VERSION_2"));
    let Expr::Array(v) = &constants["PROTOCOL_VERSION_2"] else {
        panic!("version")
    };
    let version = v
        .elems
        .iter()
        .map(|e| lit(e).to_string())
        .collect::<Vec<_>>()
        .join(",");
    let params = find("reveal_params");
    let order = if *params
        == expr("ChainParams {chain_id:chain_id.to_be_bytes(),version:REVEAL_VERSION,domain,}")
    {
        "pack 8 t.chain"
    } else {
        assert_eq!(
            *params,
            expr("ChainParams {chain_id:chain_id.to_le_bytes(),version:REVEAL_VERSION,domain,}")
        );
        "(pack 8 t.chain).reverse"
    };
    assert_eq!(
        *find("coin_reveal_fee"),
        expr("FeeClass::Coin.quote(self,None).map_err(Into::into)")
    );
    assert_eq!(
        *find("owned_at"),
        expr(
            "Ok(match (self.status_at(current, chain_id)?, &self.path) {
        (CoinStatus::Settled(root),Some(path)) => Some((root,self.coin.owned(**path))),
        _ => None,
    })"
        )
    );
    let step = add(find("next_number_public"), "self.number");
    let (gates, post) = public(&f["public_payment"].stmts, step);
    let increment = arithmetic(&f);
    println!(
        "import PayTypes

namespace Ghost.CoinAdmission

def limit : Nat := 2^{size} - 1

def approval (s : Snapshot) (t : Terms) : List Gate := [
  {gates}]

def request (s : Snapshot) (t : Terms) : Request :=
  let out := t.partialAmount.getD (s.coin.amount - s.fee)
  ⟨[{version}],{order},s.domain,s.selected.height,pack 32 s.selected.root,
    pack 20 t.recipient,s.fee,out,s.coin.amount - out - s.fee,s.coin.number + {increment}⟩

def checkedSub (x n : Nat) : Option Nat := if n ≤ x then some (x-n) else none

def checkedAmount (n : Nat) : Option Nat := if n {test} limit then none else some n

def checkedPayout (s : Snapshot) (t : Terms) : Option Nat :=
  match t.partialAmount with
  | some n => some n
  | none => (checkedSub s.coin.amount s.fee).bind checkedAmount

def checkedChange (s : Snapshot) (paid : Nat) : Option Nat :=
  ((checkedSub s.coin.amount paid).bind fun n => checkedSub n s.fee).bind checkedAmount

def post (r : Reply) : Option Error :=
  if !r.success then some .proof else
  {post}

end Ghost.CoinAdmission"
    );
}
