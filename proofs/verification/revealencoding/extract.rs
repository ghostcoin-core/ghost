//! Translate the small, closed Rust fragment used by both encode_for methods.
//! Unknown syntax is a projection failure. No fallback from syntax to source lines.
use std::collections::BTreeMap;
use std::{env, fs};
use syn::{BinOp, Block, Expr, ExprIf, File, ImplItem, Item, Lit, Stmt, Type, parse_str};

fn method<'a>(file: &'a File, owner: &str, name: &str) -> &'a [Stmt] {
    let mut blocks = vec![];
    for item in &file.items {
        if let Item::Impl(impl_) = item
            && matches!(&*impl_.self_ty, Type::Path(p) if p.path.is_ident(owner))
        {
            for member in &impl_.items {
                if let ImplItem::Fn(f) = member
                    && f.sig.ident == name
                {
                    blocks.push(&f.block.stmts[..]);
                }
            }
        }
    }
    assert_eq!(blocks.len(), 1, "{owner}::{name}");
    blocks[0]
}

fn literal(e: &Expr) -> usize {
    let Expr::Lit(expr) = e else { panic!("literal required") };
    let Lit::Int(n) = &expr.lit else {
        panic!("integer required")
    };
    n.base10_parse().unwrap()
}

type Constants = BTreeMap<String, usize>;

fn value(e: &Expr, constants: &Constants) -> usize {
    match e {
        Expr::Lit(_) => literal(e),
        Expr::Path(p) => constants[&p.path.get_ident().unwrap().to_string()],
        Expr::Binary(b) => {
            let l = value(&b.left, constants);
            let r = value(&b.right, constants);
            match b.op {
                BinOp::Add(_) => l.checked_add(r).unwrap(),
                BinOp::Mul(_) => l.checked_mul(r).unwrap(),
                _ => panic!("unexpected constant operator"),
            }
        }
        _ => panic!("unexpected constant"),
    }
}

fn is(e: &Expr, src: &str) -> bool {
    *e == parse_str::<Expr>(src).unwrap()
}

fn body(stmts: &[Stmt], src: &str) -> bool {
    stmts == parse_str::<Block>(&format!("{{{src}}}")).unwrap().stmts
}

fn guard(condition: &Expr) -> String {
    if let Expr::Binary(b) = condition
        && matches!(b.op, BinOp::Or(_))
    {
        return format!("{} || {}", guard(&b.left), guard(&b.right));
    }
    for (src, term) in [
        ("current.checked_tip() != self.tip", "x.now.tip != x.recordTip"),
        ("chain_id != self.chain_id", "x.chain != x.recordChain"),
        ("current.network() != self.network", "x.now.tip.network != x.network"),
        ("self.network != current.network()", "x.network != x.now.tip.network"),
        (
            "self.commitment != coin.commitment",
            "x.commitment != x.recordCommitment",
        ),
        ("self.tree != coin.tree_index", "x.tree != x.recordTree"),
        ("self.position != coin.position", "x.position != x.recordPosition"),
        ("&tx.marker != coin.marker.as_bytes()", "x.marker != x.recordMarker"),
        ("tx.fee != self.fee.to_bytes()", "x.fee != feeWord x.approved"),
        ("root.root != tx.root", "x.status.root != x.root"),
        (
            "settled.is_none_or(|h| h < self.height)",
            "missingOr (checkedSub x.now.height depth) (fun h => decide (h < x.height))",
        ),
        (
            "current.recovery_roots_at(self.height).is_none_or(|roots| roots.coin_tree_root != tx.root)",
            "missingOr (x.now.roots x.height) (fun r => r != x.root)",
        ),
        (
            "self.params.chain_id != record.chain_id().to_be_bytes()",
            "x.chain != x.recordChain",
        ),
        ("tx.root != record.root()", "x.root != x.recordRoot"),
        (
            "&tx.marker != record.commit().marker.as_bytes()",
            "x.marker != x.recordMarker",
        ),
        (
            "&tx.cf != record.commit().content_fingerprint.as_bytes()",
            "x.cf != x.recordCF",
        ),
        ("proof.len() > PROOF_FIELD_BYTES", "decide (size > capacity)"),
    ] {
        if is(condition, src) {
            return term.to_owned();
        }
    }
    panic!("unrecognized predicate {condition:?}");
}

fn failure(i: &ExprIf) -> &'static str {
    assert!(i.else_branch.is_none());
    for (name, value) in [
        ("WrongContext", ".wrongContext"),
        ("WrongTip", ".wrongTip"),
        ("ProofSize", ".proofSize"),
        ("RecordMismatch", ".recordMismatch"),
        ("Fee", ".fee"),
    ] {
        for kind in ["CoinSpendError", "DataError", "DataMarkerError", "CoinHistoryError"] {
            if body(&i.then_branch.stmts, &format!("return Err({kind}::{name});")) {
                return value;
            }
        }
    }
    panic!("unknown return");
}

fn status(file: &File, coin: bool) {
    let (record, kind, result) = if coin {
        ("RecoveredCoin", "Coin", "Ok(self.status)")
    } else {
        ("FoundData", "Data", "Ok(&self.status)")
    };
    let [Stmt::Expr(Expr::If(i), None), ok] = method(file, record, "status_at") else {
        panic!("status_at")
    };
    assert!(body(std::slice::from_ref(ok), result));
    println!("def {kind}.recover (x : {kind}) : Option Fault :=");
    println!("  if {} then some {} else", guard(&i.cond), failure(i));
    if coin {
        assert!(body(
            method(file, record, "settled"),
            r#"
            match self.status_at(current, chain_id) {
                Ok(CoinStatus::Settled(root)) => Ok(root),
                Ok(CoinStatus::Empty) => Err(CoinSpendError::Empty),
                Ok(CoinStatus::Waiting) => Err(CoinSpendError::Waiting),
                Ok(CoinStatus::Spent) => Err(CoinSpendError::Spent),
                Err(_) => Err(CoinSpendError::WrongContext),
            }"#
        ));
        println!(
            "  match x.status with\n  | .settled _ => none\n  | .empty => some .empty\n  | .waiting => some .waiting\n  | .spent => some .spent\n"
        );
    } else {
        assert!(body(
            method(file, record, "require_unspent"),
            "self.absence_at(current).map(|_| ())"
        ));
        assert!(body(
            method(file, record, "absence_at"),
            r#"
            match self.status_at(current).map_err(|_| DataError::WrongTip)? {
                DataMarkerStatus::Unspent { witness } => Ok(witness),
                DataMarkerStatus::Spent { .. } => Err(DataError::Spent),
            }"#
        ));
        println!("  stop x.spent .spent\n");
    }
}

// Map each concrete From<FeeError> arm, including the coin or-pattern.
fn price(file: &File, coin: bool) {
    let (kind, error) = if coin {
        ("Coin", "CoinSpendError")
    } else {
        ("Data", "DataError")
    };
    let [Stmt::Expr(Expr::Match(m), None)] = method(file, error, "from") else {
        panic!("fee errors")
    };
    assert!(is(&m.expr, "error"));
    println!("def {kind}.failure : QuoteFault → Fault");
    for arm in &m.arms {
        assert!(arm.guard.is_none());
        let patterns: Vec<_> = match &arm.pat {
            syn::Pat::Or(or) => or.cases.iter().collect(),
            pattern => vec![pattern],
        };
        for pattern in patterns {
            let syn::Pat::Path(p) = pattern else {
                panic!("fee pattern")
            };
            let key = p.path.segments.last().unwrap().ident.to_string();
            assert!(p.path == parse_str::<syn::Path>(&format!("FeeError::{key}")).unwrap());
            let Expr::Path(target) = &*arm.body else {
                panic!("fee return")
            };
            let val = target.path.segments.last().unwrap().ident.to_string();
            assert!(is(&arm.body, &format!("Self::{val}")));
            println!(
                "  | .{} => .fee{}",
                key.to_lowercase(),
                val.strip_prefix("Fee").unwrap()
            );
        }
    }
    println!();
    if coin {
        assert!(body(
            method(file, "ProvenChain", "check_coin_reveal_fee"),
            "FeeClass::Coin.quote(self, Some(fee.wei()))?; Ok(())"
        ));
    } else {
        assert!(body(
            method(file, "ProvenChain", "data_fee"),
            "FeeClass::Data.quote(self, requested).map_err(Into::into)"
        ));
    }
}

fn check(i: &ExprIf) -> String {
    if is(&i.cond, "root.root != tx.root") {
        assert!(i.else_branch.is_none());
        let [height, Stmt::Expr(Expr::If(inner), None)] = &i.then_branch.stmts[..] else {
            panic!("ancestor guard")
        };
        assert!(body(
            std::slice::from_ref(height),
            "let settled = current.tip_height().checked_sub(SETTLE_DEPTH);"
        ));
        return format!("if {} then {} else none", guard(&i.cond), check(inner));
    }
    if is(&i.cond, "current.data_fee(Some(amount))?.to_bytes() != tx.fee") {
        return format!(
            "match x.now.quote .data (x.fee.drop 16) with | .error e => some (Data.failure e) | .ok a => stop (feeWord a != x.fee) {}",
            failure(i)
        );
    }
    format!("stop ({}) {}", guard(&i.cond), failure(i))
}

fn purpose(e: &Expr) {
    let Expr::Assign(a) = e else { panic!("assignment") };
    assert!(is(&a.left, "purpose[31]"));
    let Expr::Match(m) = &*a.right else { panic!("purpose") };
    assert!(is(&m.expr, "tx.purpose"));
    println!("def purposeCode : Purpose → UInt8");
    for arm in &m.arms {
        assert!(arm.guard.is_none());
        let syn::Pat::Path(path) = &arm.pat else {
            panic!("purpose arm")
        };
        let variant = path.path.segments.last().unwrap().ident.to_string();
        assert!(path.path == parse_str::<syn::Path>(&format!("DataPurpose::{variant}")).unwrap());
        let code = u8::try_from(literal(&arm.body)).unwrap();
        println!("  | .{} => {code}", variant.to_lowercase());
    }
    println!();
}

fn write(e: &Expr, constants: &Constants) -> String {
    let Expr::MethodCall(call) = e else {
        panic!("wire instruction")
    };
    assert!(is(&call.receiver, "out") && call.turbofish.is_none());
    let args: Vec<_> = call.args.iter().collect();
    match (call.method.to_string().as_str(), &args[..]) {
        ("push", [ty]) => format!(".put [{}]", value(ty, constants)),
        ("resize", [n, b]) => format!(".resize {} {}", value(n, constants), literal(b)),
        ("extend_from_slice", [slice]) => {
            for (src, field) in [
                ("&self.params.version", "x.version"),
                ("&self.params.chain_id", "x.chain"),
                ("&tx.marker", "x.marker"),
                ("&tx.root", "x.root"),
                ("&tx.remainder", "x.remainder"),
                ("&tx.recipient", "x.recipient"),
                ("&tx.out", "x.out"),
                ("&tx.fee", "x.fee"),
                ("proof", "proof"),
                ("&tx.remainder_note", "x.note"),
                ("&tx.remainder_tag", "x.tag"),
                ("&purpose", "(List.replicate 31 0 ++ [purposeCode x.purpose])"),
                ("&tx.party[12..]", "(x.party.drop 12)"),
                ("&[0; 32]", "(List.replicate 32 0)"),
                ("&tx.cf", "x.cf"),
            ] {
                if is(slice, src) {
                    return format!(".put {field}");
                }
            }
            panic!("unrecognized slice")
        }
        _ => panic!("unrecognized write"),
    }
}

fn lower(file: &File, constants: &Constants, coin: bool) {
    let kind = if coin { "Coin" } else { "Data" };
    let owner = format!("Built{kind}Reveal");
    let all = method(file, &owner, "encode_for");
    let (last, stmts) = all.split_last().unwrap();
    assert!(body(std::slice::from_ref(last), "Ok(out)"));
    let mut checks = vec![];
    let mut calls = vec![];
    let mut writes = vec![];
    let mut writing = false;
    for stmt in stmts {
        let same = |s: &str| body(std::slice::from_ref(stmt), s);
        if writing {
            if same("debug_assert_eq!(out.len(), PROOF_START);")
                || same("debug_assert_eq!(out.len(), COIN_REVEAL_BYTES);")
            {
                continue;
            }
            let Stmt::Expr(e, Some(_)) = stmt else {
                panic!("expected wire write")
            };
            writes.push(write(e, constants));
        } else if let Stmt::Expr(Expr::If(i), None) = stmt {
            // A lookup or fee request is reached only when the preceding checks passed.
            // Rust || skips the lookup when the depth comparison is already true.
            if is(&i.cond, "root.root != tx.root") {
                let [_, Stmt::Expr(Expr::If(inner), None)] = &i.then_branch.stmts[..] else {
                    panic!("root checks")
                };
                let Expr::Binary(expr) = &*inner.cond else {
                    panic!("root guard")
                };
                assert!(matches!(expr.op, BinOp::Or(_)));
                assert!(is(
                    &expr.right,
                    "current.recovery_roots_at(self.height).is_none_or(|roots| roots.coin_tree_root != tx.root)"
                ));
                calls.push(format!(
                    "(if (first (checks.take {})).isNone && ({}) && !({}) then [.ancestor x.height] else [])",
                    checks.len(),
                    guard(&i.cond),
                    guard(&expr.left)
                ));
            } else if is(&i.cond, "current.data_fee(Some(amount))?.to_bytes() != tx.fee") {
                calls.push(format!(
                    "(if (first (checks.take {})).isNone then [.price .data (x.fee.drop 16)] else [])",
                    checks.len()
                ));
            }
            checks.push(check(i));
        } else if same("let root = record.settled(current, u64::from_be_bytes(self.params.chain_id))?;")
            || same("record.require_unspent(current)?;")
        {
            checks.push("x.recover".to_string());
        } else if same("current.check_coin_reveal_fee(self.fee)?;") {
            calls.push(format!(
                "(if (first (checks.take {})).isNone then [.price .coin x.approved.val] else [])",
                checks.len()
            ));
            checks.push(
                "match x.now.quote .coin x.approved.val with | .error e => some (Coin.failure e) | .ok _ => none"
                    .to_owned(),
            );
        } else if same(&format!(
            "let mut out = Vec::with_capacity({}_REVEAL_BYTES);",
            kind.to_uppercase()
        )) {
            writing = true;
        } else if let Stmt::Expr(e @ Expr::Assign(_), Some(_)) = stmt {
            purpose(e);
        } else {
            // These bindings are the source of the names translated by guard and write.
            let bindings = [
                "let coin = record.coin();",
                "let tx = self.statement();",
                "let proof = self.proof().as_bytes();",
                "let tx = &self.statement;",
                r#"let amount = u128::from_be_bytes(tx.fee[16..].try_into().expect("half a word"));"#,
                "let proof = self.proof.as_bytes();",
                "let mut purpose = [0; 32];",
            ];
            assert!(bindings.into_iter().any(same), "unknown statement: {stmt:?}");
        }
    }
    println!(
        "def {kind}.checks (x : {kind}) (size : Nat) : List (Option Fault) :=\n  [({})]\n",
        checks.join("),\n   (")
    );
    println!(
        "def {kind}.writes (x : {kind}) (proof : Bytes) : List Write :=\n  [{}]\n",
        writes.join(",\n   ")
    );
    println!("def {kind}.encode (x : {kind}) (proof : Bytes) := finish (x.checks proof.length) (x.writes proof)\n");
    assert!(body(
        method(file, &owner, "encode_tracked"),
        "let bytes = self.encode_for(current, record)?; Ok(PendingReveal::track(current, bytes))"
    ));
    calls.push("(if (first checks).isNone then [.track] else [])".to_owned());
    println!(
        "def {kind}.calls (x : {kind}) (n : Nat) : List Call :=\n  let checks := x.checks n\n  {}\n",
        calls.join(" ++\n  ")
    );
    println!(
        "def {kind}.tracked (x : {kind}) (digest : Bytes → Bytes) (proof : Bytes) :=\n  track x.now digest (x.encode proof)\n"
    );
}

fn main() {
    let source = fs::read_to_string(env::args().nth(1).unwrap()).unwrap();
    let file = syn::parse_file(&source).unwrap();
    let mut constants = Constants::new();
    for item in &file.items {
        if let Item::Const(c) = item {
            let n = value(&c.expr, &constants);
            assert!(constants.insert(c.ident.to_string(), n).is_none());
        }
    }
    println!("import EncodingTypes\n\nnamespace Ghost.RevealEncoding\n");
    for (name, key) in [
        ("capacity", "PROOF_FIELD_BYTES"),
        ("depth", "SETTLE_DEPTH"),
        ("proofStart", "PROOF_START"),
        ("noteStart", "NOTE_START"),
        ("coinSize", "COIN_REVEAL_BYTES"),
        ("dataSize", "DATA_REVEAL_BYTES"),
    ] {
        println!("def {name} : Nat := {}", constants[key]);
    }
    assert!(body(
        method(&file, "PendingReveal", "track"),
        r#"
        let pending = Self { network: current.network(), hash: keccak256(&bytes), };
        (bytes, pending)"#
    ));
    println!(
        "\ndef track (now : Chain) (digest : Bytes → Bytes) : Except Fault Bytes → Except Fault (Bytes × Pending)\n  | .error e => .error e\n  | .ok b => .ok (b, ⟨now.tip.network, digest b⟩)\n"
    );
    for coin in [true, false] {
        status(&file, coin);
        price(&file, coin);
        lower(&file, &constants, coin);
    }
    println!("end Ghost.RevealEncoding");
}
