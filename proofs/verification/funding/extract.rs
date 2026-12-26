//! Translate the native account funding decisions. Stop on unknown syntax.
use std::{collections::BTreeMap, fs};
use syn::{BinOp, Block, Expr, File, ImplItem, Item, Lit, Pat, Stmt, Type, parse_str};

fn file(name: &str) -> File {
    syn::parse_file(&fs::read_to_string(format!("{name}.rs")).unwrap()).unwrap()
}

fn method<'a>(source: &'a File, owner: &str, name: &str) -> &'a [Stmt] {
    let mut matches = vec![];
    for item in &source.items {
        match item {
            Item::Fn(f) if owner.is_empty() && f.sig.ident == name => matches.push(&f.block.stmts[..]),
            Item::Impl(imp) if matches!(&*imp.self_ty, Type::Path(p) if p.path.is_ident(owner)) => {
                for member in &imp.items {
                    if let ImplItem::Fn(f) = member
                        && f.sig.ident == name
                    {
                        matches.push(&f.block.stmts[..]);
                    }
                }
            }
            _ => {}
        }
    }
    assert_eq!(matches.len(), 1, "expected one {owner}::{name}");
    matches[0]
}

fn expect(stmts: &[Stmt], source: &str) {
    assert_eq!(stmts, parse_str::<Block>(&format!("{{{source}}}")).unwrap().stmts);
}

fn eq(e: &Expr, source: &str) -> bool {
    *e == parse_str::<Expr>(source).unwrap()
}

fn binding<'a>(stmt: &'a Stmt, name: &str) -> &'a Expr {
    let Stmt::Local(loc) = stmt else {
        panic!("expected binding of {name}")
    };
    let Stmt::Local(pattern) = parse_str::<Stmt>(&format!("let {name} = 0;")).unwrap() else {
        unreachable!()
    };
    assert_eq!(loc.pat, pattern.pat);
    let init = loc.init.as_ref().unwrap();
    assert!(init.diverge.is_none());
    &init.expr
}

fn one(stmts: &[Stmt]) -> &Expr {
    let [Stmt::Expr(expr, None)] = stmts else {
        panic!("expected single result")
    };
    expr
}

fn number(e: &Expr) -> u128 {
    let Expr::Lit(lit) = e else { panic!("expected literal") };
    let Lit::Int(n) = &lit.lit else {
        panic!("expected integer")
    };
    n.base10_parse().unwrap()
}

type Constants = BTreeMap<String, u128>;

fn evaluate(e: &Expr, values: &Constants) -> u128 {
    match e {
        Expr::Lit(_) => number(e),
        Expr::Array(a) => a.elems.len() as u128,
        Expr::Path(p) => {
            values[&p
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::")]
        }
        Expr::MethodCall(_) if eq(e, "SALTED_COMMIT_FORMAT_VERSION.len()") => values["SALTED_COMMIT_FORMAT_VERSION"],
        Expr::Paren(p) => evaluate(&p.expr, values),
        Expr::Block(b) => evaluate(one(&b.block.stmts), values),
        Expr::Cast(c) if matches!(&*c.ty, Type::Path(p) if p.path.is_ident("u64")) => {
            u64::try_from(evaluate(&c.expr, values)).unwrap().into()
        }
        Expr::Binary(b) => {
            let l = evaluate(&b.left, values);
            let r = evaluate(&b.right, values);
            match b.op {
                BinOp::Add(_) => l.checked_add(r),
                BinOp::Sub(_) => l.checked_sub(r),
                BinOp::Mul(_) => l.checked_mul(r),
                BinOp::Shl(_) => l.checked_shl(r.try_into().unwrap()),
                _ => panic!("unknown constant operation"),
            }
            .unwrap()
        }
        _ => panic!("unknown constant"),
    }
}

fn constants(values: &mut Constants, src: &File, prefix: &str) {
    for item in &src.items {
        if let Item::Const(c) = item
            && c.ident != "_"
        {
            let n = evaluate(&c.expr, values);
            assert!(values.insert(format!("{prefix}{}", c.ident), n).is_none());
        }
    }
}

fn entry(src: &File, name: &str) -> Vec<u128> {
    let [Expr::Array(a)] = src
        .items
        .iter()
        .filter_map(|x| match x {
            Item::Const(c) if c.ident == name => Some(&*c.expr),
            _ => None,
        })
        .collect::<Vec<_>>()[..]
    else {
        panic!("expected {name}")
    };
    assert_eq!(a.elems.len(), 20);
    a.elems.iter().map(number).collect()
}

fn lower(e: &Expr) -> String {
    lower_in(e, "i.chain")
}

fn lower_in(e: &Expr, chain: &str) -> String {
    // Abstract each external operation only at its observed result.
    for (rust, lean) in [
        (
            "contents != NoteContents::salted_coin(0, amount, Rule::EMPTY, contents.salt)",
            "matchesNote = false",
        ),
        ("capsule != Capsule::empty()", "o.capsuleEmpty = false"),
        ("!capsule.is_empty()", "o.capsuleEmpty = false"),
        ("commit.commitment != self.leaf", "o.leafMatches = false"),
        ("commit.commitment != coin.leaf", "o.leafMatches = false"),
        (
            "salted_commit_data(&commit.fingerprint, &commit.salt, note, &tag) != self.payload",
            "o.payloadMatches = false",
        ),
        (
            "salted_commit_data(&commit.fingerprint, &commit.salt, note, &tag) != coin.payload",
            "o.payloadMatches = false",
        ),
        ("contents.type_tag != DATA_V2", "c.tagMatches = false"),
        ("contents.number", "c.number"),
        ("contents.amount.wei()", "c.noteAmount"),
        ("!contents.rule.is_empty()", "c.ruleEmpty = false"),
        (
            "commit.fingerprint.as_bytes() == &[0;32]",
            "c.fingerprintPresent = false",
        ),
        ("tag == ZERO_TAG", "c.lookupPresent = false"),
    ] {
        if eq(e, rust) {
            return format!("({lean})");
        }
    }
    if let Expr::Binary(b) = e {
        let op = match b.op {
            BinOp::Add(_) => "+",
            BinOp::Or(_) => "∨",
            BinOp::And(_) => "∧",
            BinOp::Eq(_) => "=",
            BinOp::Ne(_) => "≠",
            BinOp::Gt(_) => ">",
            BinOp::Ge(_) => "≥",
            BinOp::Lt(_) => "<",
            BinOp::Le(_) => "≤",
            _ => panic!("unsupported operation"),
        };
        return format!("({} {op} {})", lower_in(&b.left, chain), lower_in(&b.right, chain));
    }
    if matches!(e, Expr::Lit(_)) {
        return number(e).to_string();
    }
    for (rust, lean) in [
        ("terms.chain_id", "t.chain"),
        ("chain_id", chain),
        ("terms.genesis_hash", "t.genesis"),
        ("[0; 32]", "zeroGenesis"),
        ("terms.nonce", "t.nonce"),
        ("u64::MAX", "max64"),
        ("terms.max_priority_fee_per_gas", "t.tip"),
        ("terms.max_fee_per_gas", "t.fee"),
        ("b", "b"),
        ("bytes", "bytes"),
        ("extra", "extra"),
        ("COMMIT_EXECUTION_GAS", "execution"),
        ("debit", "debit"),
        ("terms.debit_limit", "t.limit"),
        ("envelope.len()", "size"),
        ("MAX_ENVELOPE", "maxEnvelope"),
        ("signed.sender", "s.sender"),
        ("signed.scheme", "s.scheme"),
        ("signed.tx", "s.tx"),
        ("self.terms.sender", "r.terms.sender"),
        ("self.terms.scheme", "r.terms.scheme"),
        ("self.tx", "r.tx"),
        ("wei", "wei"),
        ("V_MAX", "maxAmount"),
        ("amount.wei()", "amount"),
        ("coin.chain_id", "i.chain"),
        ("amount", "expectedValue"),
        ("coin.amount", "i.value"),
        ("gas_limit", "gas"),
        ("Some(entry)", "some i.entry"),
        ("value", "i.value"),
        ("payload.to_vec()", "i.payload"),
        ("Vec::new()", "[]"),
        ("note.content_length", "refLen"),
        ("content.len() as u64", "actualLen"),
        ("note.content_fingerprint", "expected"),
        ("content.fingerprint()", "actual"),
        ("fingerprint", "observed"),
        ("Some(note.content_fingerprint)", "some expected"),
    ] {
        if eq(e, rust) {
            return lean.to_string();
        }
    }
    panic!("unknown operand {e:?}");
}

fn guard(stmt: &Stmt, result: &str) -> String {
    let Stmt::Expr(Expr::If(cond), None) = stmt else {
        panic!("if guard")
    };
    assert!(cond.else_branch.is_none());
    expect(&cond.then_branch.stmts, &format!("return Err({result});"));
    let chain = if result == "CoinCommitError::Intent" {
        "expectedChain"
    } else {
        "i.chain"
    };
    lower_in(&cond.cond, chain)
}

fn emit_gas(stmts: &[Stmt], v: &Constants) {
    let Expr::Match(m) = binding(&stmts[3], "extra") else {
        panic!("expected scheme match")
    };
    assert!(eq(&m.expr, "terms.scheme"));
    assert_eq!(m.arms.len(), 4);
    println!("def surcharge (scheme : Nat) : Option Nat :=\n  match scheme with");
    for (i, arm) in m.arms.iter().enumerate() {
        assert!(arm.guard.is_none());
        if i == 3 {
            assert!(matches!(arm.pat, Pat::Wild(_)) && eq(&arm.body, "return Err(CommitFundingError::Scheme)"));
            println!("  | _ => none\n");
        } else {
            let Pat::Ident(p) = &arm.pat else { panic!("scheme id") };
            assert!(p.subpat.is_none());
            println!("  | {} => some {}", v[&p.ident.to_string()], evaluate(&arm.body, v));
        }
    }
    let Expr::MethodCall(sum) = binding(&stmts[4], "bytes: u64") else {
        panic!("payload sum")
    };
    let Expr::MethodCall(map) = &*sum.receiver else {
        panic!("map bytes")
    };
    assert!(sum.method == "sum" && sum.args.is_empty() && map.method == "map" && eq(&map.receiver, "payload.iter()"));
    let Expr::Closure(cost) = &map.args[0] else {
        panic!("byte charge")
    };
    assert!(map.args.len() == 1 && cost.inputs.len() == 1);
    let Expr::Closure(template) = parse_str::<Expr>("|&b| 0").unwrap() else {
        unreachable!()
    };
    assert_eq!(cost.inputs, template.inputs);
    let Expr::If(cond) = &*cost.body else {
        panic!("byte test")
    };
    let Expr::Block(alt) = &*cond.else_branch.as_ref().unwrap().1 else {
        panic!("missing byte cost")
    };
    println!(
        "def price (b : UInt8) : Nat := if {} then {} else {}",
        lower(&cond.cond),
        number(one(&cond.then_branch.stmts)),
        number(one(&alt.block.stmts))
    );
    println!("def payloadGas (p : Bytes) := (p.map price).sum");
    println!(
        "def gasLimit (bytes extra : Nat) := {}\n",
        lower(binding(&stmts[5], "gas_limit"))
    );
}

fn emit_debit(stmt: &Stmt) {
    let Expr::Try(err) = binding(stmt, "max_debit") else {
        panic!("checked debit")
    };
    let Expr::MethodCall(ok) = &*err.expr else {
        panic!("debit result")
    };
    assert!(ok.method == "ok_or" && ok.args.len() == 1 && eq(&ok.args[0], "CommitFundingError::DebitLimit"));
    let Expr::MethodCall(filter) = &*ok.receiver else {
        panic!("debit filter")
    };
    assert!(filter.method == "filter" && filter.args.len() == 1);
    let Expr::Closure(gate) = &filter.args[0] else {
        panic!("debit closure")
    };
    let Expr::Closure(sample) = parse_str::<Expr>("|&debit| true").unwrap() else {
        unreachable!()
    };
    assert_eq!(gate.inputs, sample.inputs);
    assert!(eq(
        &filter.receiver,
        "terms.max_fee_per_gas.checked_mul(u128::from(gas_limit)).and_then(|cost| value.checked_add(cost))"
    ));
    println!(
        "def debitCheck (t : Terms) (value gas : Nat) : Option Nat :=
  ((checked (t.fee * gas)).bind fun cost => checked (value + cost)).filter
    (fun debit => decide {})\n",
        lower(&gate.body)
    );
}

fn emit_funding(f: &File, v: &Constants) {
    let new = method(f, "CommitFunding", "new");
    assert_eq!(new.len(), 10);
    let domain = guard(&new[0], "CommitFundingError::Network");
    let nonce = guard(&new[1], "CommitFundingError::Nonce");
    let fees = guard(&new[2], "CommitFundingError::Fee");
    emit_gas(new, v);
    expect(&new[6..7], "let value = amount.wei();");
    emit_debit(&new[7]);
    let Expr::Struct(tx) = binding(&new[8], "tx") else {
        panic!("transaction fields")
    };
    assert!(tx.path.is_ident("AccountTx") && tx.rest.is_none() && tx.fields.len() == 9);
    let names = [
        "chain_id",
        "nonce",
        "max_priority_fee_per_gas",
        "max_fee_per_gas",
        "gas_limit",
        "to",
        "value",
        "data",
        "access_list",
    ];
    let values = tx
        .fields
        .iter()
        .zip(names)
        .map(|(f, n)| {
            assert_eq!(f.member, parse_str::<syn::Member>(n).unwrap());
            lower(&f.expr)
        })
        .collect::<Vec<_>>()
        .join(", ");
    expect(&new[9..], "Ok(Self { tx, terms, max_debit })");
    println!(
        "def retain (i : Intent) (t : Terms) (gas debit : Nat) : Request :=
  ⟨⟨{values}⟩, t, debit⟩

def plan (i : Intent) (t : Terms) (units : Nat → Nat) : Quote :=
  if {domain} then .error .network
  else if {nonce} then .error .nonce
  else if {fees} then .error .fee
  else match surcharge t.scheme with
  | none => .error .scheme
  | some extra =>
    let gas := units extra
    match debitCheck t i.value gas with
    | none => .error .debit
    | some debit => .ok (retain i t gas debit)

def quoteWith (i : Intent) (t : Terms) (bytes : Nat) := plan i t (gasLimit bytes)
def quote (i : Intent) (t : Terms) := quoteWith i t (payloadGas i.payload)\n"
    );
    expect(method(f, "CommitFunding", "transaction"), "&self.tx");
    expect(method(f, "CommitFunding", "genesis_hash"), "&self.terms.genesis_hash");
    expect(method(f, "CommitFunding", "max_debit"), "self.max_debit");
    let [limit, call, mismatch, result] = method(f, "CommitFunding", "verify") else {
        panic!("verify")
    };
    let oversize = guard(limit, "CommitFundingError::Envelope(AccountTxError::Length)");
    expect(
        std::slice::from_ref(call),
        "let signed = verify_envelope(envelope, self.tx.chain_id, self.genesis_hash()).map_err(CommitFundingError::Envelope)?;",
    );
    let different = guard(mismatch, "CommitFundingError::Mismatch");
    expect(std::slice::from_ref(result), "Ok(signed.hash)");
    println!(
        "def compareSigned (r : Request) (decoded : Decoded) : Decision :=
  match decoded with
  | .error e => .error (.envelope e)
  | .ok s => if {different} then .error .mismatch else .ok s.hash

def dispatch (r : Request) (size : Nat) (read : Domain → Decoded) : Observed :=
  if {oversize} then ⟨none, .error (.envelope .length)⟩ else
  let domain := (⟨r.tx.chain, r.terms.genesis⟩ : Domain)
  ⟨some domain, compareSigned r (read domain)⟩

def verify (r : Request) (envelope : Bytes) (read : Verifier) :=
  dispatch r envelope.length (read envelope)\n"
    );
}

fn emit_callers() {
    let amount = file("amount");
    let Expr::If(limit) = one(method(&amount, "Amount", "new")) else {
        panic!("amount")
    };
    expect(&limit.then_branch.stmts, "Err(CommitError::AmountTooLarge)");
    assert!(eq(&limit.else_branch.as_ref().unwrap().1, "{ Ok(Self(wei)) }"));
    expect(method(&amount, "Amount", "wei"), "self.0");
    println!(
        "def amountOf (wei : Nat) : Option Nat := if {} then none else some wei",
        lower(&limit.cond)
    );
    let coin = file("coin");
    let data = file("data");
    let df = file("data_funding");
    expect(
        method(&coin, "PreparedCoinCommit", "funding"),
        "CommitFunding::new(self.chain_id, COIN_COMMIT_ENTRY, self.amount, &self.payload, terms,)",
    );
    expect(
        method(&df, "PreparedDataCommit", "funding"),
        "DataFunding::new(self.chain_id(), DATA_COMMIT_ENTRY, self.value(), self.payload(), terms,)",
    );
    expect(
        method(&data, "PreparedDataCommit", "value"),
        r#"Amount::new(DATA_RESERVE_WEI).expect("the data reserve fits an amount")"#,
    );
    expect(method(&data, "PreparedDataCommit", "chain_id"), "self.chain_id");
    expect(method(&data, "PreparedDataCommit", "payload"), "&self.payload");
    println!(
        "def coinEntry : Bytes := {:?}\ndef dataEntry : Bytes := {:?}",
        entry(&coin, "COIN_COMMIT_ENTRY"),
        entry(&df, "DATA_COMMIT_ENTRY")
    );
    println!(
        "def coinIntent (chain amount : Nat) (payload : Bytes) : Intent := ⟨chain, coinEntry, amount, payload⟩
def dataIntent (chain : Nat) (payload : Bytes) : Intent := ⟨chain, dataEntry, reserve, payload⟩\n"
    );

    let draft = file("draft");
    let prepare = method(&draft, "", "prepare_coin_commit");
    let empty = guard(&prepare[0], "CoinCommitError::Empty");
    expect(
        &prepare[5..6],
        "if commit.fingerprint.as_bytes() == &[0; 32] || tag == ZERO_TAG { return Err(CoinCommitError::ReservedField); }",
    );
    expect(
        &prepare[8..],
        "let coin = PreparedCoinCommit { chain_id, amount, payload: salted_commit_data(&commit.fingerprint, &commit.salt, &note, &tag), leaf: commit.commitment, }; Ok((key, CoinDraft { coin }))",
    );
    let check = method(&draft, "CoinDraft", "check_backup");
    expect(&check[..1], "let coin = &self.coin;");
    expect(&check[check.len() - 1..], "Ok(coin)");
    let changed = guard(&check[1], "CoinCommitError::Intent");
    println!(
        "def approval (i : Intent) (expectedChain expectedValue : Nat) (reserved recovered : Bool) :
    Result CoinFault Intent :=
  let amount := i.value
  if {empty} then .error .empty
  else if reserved then .error .reserved
  else if {changed} then .error .intent
  else if recovered then .ok i else .error .backup\n"
    );
}

fn emit_recovery() {
    let coin = file("draft");
    let data = file("open");
    for (owner, error, steps) in [
        (
            "coin",
            "CoinCommitError::Backup",
            &method(&coin, "CoinDraft", "check_backup")[2..],
        ),
        (
            "self",
            "DataBackupError::Backup",
            method(&data, "PreparedDataCommit", "open_backup"),
        ),
    ] {
        let (chain, derive, done) = if owner == "coin" {
            (
                "chain_id",
                "key.coin_commit_with_rule(0, amount, Rule::EMPTY, contents.salt)",
                "Ok(coin)",
            )
        } else {
            (
                "self.chain_id",
                "key.data_commit_from_fingerprint(contents.content_fingerprint, contents.salt)",
                "Ok((key, contents))",
            )
        };
        expect(&steps[..4],&format!("let key = PhantomKey::parse(reentered).map_err(|_| {error})?;
            let note_key = key.note_key(); let note = salted_commit_note(&{owner}.payload);
            let (contents, capsule) = decrypt_note_with_capsule(&note_key, {chain}, &{owner}.leaf, note).map_err(|_| {error})?;"));
        let shape = guard(&steps[4], error);
        expect(
            &steps[5..7],
            &format!("let commit = {derive}; let tag = lookup_tag(&note_key, 0);"),
        );
        let same = guard(&steps[7], error);
        expect(&steps[8..], done);
        if owner == "coin" {
            println!(
                "def recoveredCoin (o : OpenChecks) (matchesNote : Bool) : Bool :=
  if o.parsed = false ∨ o.decrypted = false then false
  else if {shape} then false
  else if {same} then false else true\n"
            );
        } else {
            println!(
                "def recoveredData (o : OpenChecks) (c : DataChecks) (n : FileNote) : Option FileNote :=
  if o.parsed = false ∨ o.decrypted = false then none
  else if {shape} then none
  else if {same} then none else some n\n"
            );
        }
    }
}

fn emit_backup() {
    let f = file("data_backup");
    let streamed = method(&f, "PreparedDataCommit", "checked_funding_from_reader");
    let local = method(&f, "PreparedDataCommit", "checked_funding");
    assert_eq!(streamed.len(), 5);
    assert_eq!(local.len(), 7);
    expect(
        &streamed[..3],
        "let payment = self.funding(terms).map_err(DataBackupError::Funding)?;
        let (_, note) = self.open_backup(reentered)?;
        let fingerprint = super::reader::fingerprint(note.content_length, reader).map_err(|_| DataBackupError::Read)?;",
    );
    let digest = guard(&streamed[3], "DataBackupError::Content");
    expect(&streamed[4..], "Ok(payment)");
    expect(
        &local[..2],
        "let payment = self.funding(terms).map_err(DataBackupError::Funding)?;
        let (key, note) = self.open_backup(reentered)?;",
    );
    let width = guard(&local[2], "DataBackupError::Content");
    expect(
        &local[3..4],
        "let saved = saved_copy.map(|bytes| SavedCopy::read(bytes, note.content_length)).transpose().map_err(DataBackupError::Copy)?;",
    );
    let content = guard(&local[4], "DataBackupError::Content");
    expect(
        &local[5..],
        "if let Some(saved) = saved {
        saved.open(&key,self.chain_id,|file| file.as_bytes() == content.as_bytes()).map_err(DataBackupError::Copy)?;
    } Ok(payment)",
    );
    println!(
        "def afterBackup (q : Quote) (note : Option FileNote)
    (next : Request → FileNote → DataResult) : DataResult :=
  match q with
  | .error e => .error (.funding e)
  | .ok r => match note with
    | none => .error .backup
    | some n => next r n

def fromReader (q : Quote) (note : Option FileNote)
    (read : Nat → Result Unit (Option Bytes)) : DataResult :=
  afterBackup q note fun r n =>
    match read n.len with
    | .error _ => .error .read
    | .ok observed =>
      let expected := n.fingerprint
      if {digest} then .error .content else .ok r

def fromFile (q : Quote) (note : Option FileNote) (content : FileNote)
    (copy : Option CopyVerdict) : DataResult :=
  afterBackup q note fun r n =>
    let refLen := n.len
    let actualLen := content.len
    let expected := n.fingerprint
    let actual := content.fingerprint
    if {width} then .error .content else
    match copy.bind CopyVerdict.parseError with
    | some e => .error (.copy e)
    | none => if {content} then .error .content else
      match copy.bind CopyVerdict.openError with
      | some e => .error (.copy e)
      | none => .ok r\n"
    );
}

fn emit_account(a: &File, v: &Constants) {
    let decode = method(a, "", "verify_envelope");
    let matches: Vec<_> = decode
        .iter()
        .filter_map(|s| match s {
            Stmt::Local(l) if matches!(&l.pat, Pat::Tuple(_)) => match &*l.init.as_ref()?.expr {
                Expr::Match(m) if eq(&m.expr, "scheme") => Some(m),
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(matches.len(), 1);
    let m = matches[0];
    assert_eq!(m.arms.len(), 4);
    println!("def wireWidths (scheme : Nat) : Option (Nat × Nat) :=\n  match scheme with");
    for arm in &m.arms {
        assert!(arm.guard.is_none());
        match (&arm.pat, &*arm.body) {
            (Pat::Ident(p), Expr::Tuple(pair)) if pair.elems.len() == 2 => {
                println!(
                    "  | {} => some ({}, {})",
                    v[&p.ident.to_string()],
                    evaluate(&pair.elems[0], v),
                    evaluate(&pair.elems[1], v)
                );
            }
            (Pat::Wild(_), body) if eq(body, "return Err(AccountTxError::Scheme(scheme))") => {
                println!("  | _ => none\n")
            }
            _ => panic!("unsupported wire width"),
        }
    }
    expect(method(a, "", "scheme_bytes"), "scheme.to_be_bytes()");
    expect(
        method(a, "AccountTx", "envelope"),
        "let mut items = Vec::new(); self.fields(&mut items);
        rlp::bytes(&mut items,&scheme_bytes(scheme)); rlp::bytes(&mut items,public_key);
        rlp::bytes(&mut items,signature); let mut out = Vec::with_capacity(items.len() + 5);
        out.push(ACCOUNT_TX_TYPE); rlp::list(&mut out,&items); out",
    );
    let fields = method(a, "AccountTx", "fields");
    expect(
        &fields[..9],
        "rlp::uint(out,u128::from(self.chain_id)); rlp::uint(out,u128::from(self.nonce));
        rlp::uint(out,self.max_priority_fee_per_gas); rlp::uint(out,self.max_fee_per_gas);
        rlp::uint(out,u128::from(self.gas_limit)); rlp::bytes(out,self.to.as_ref().map_or(&[][..],|to| &to[..]));
        rlp::uint(out,self.value); rlp::bytes(out,&self.data); let mut list = Vec::new();",
    );
    let [Stmt::Expr(Expr::ForLoop(entries), None), end] = &fields[9..] else {
        panic!("access list")
    };
    assert!(eq(&entries.expr, "&self.access_list"));
    expect(std::slice::from_ref(end), "rlp::list(out,&list);");
    let [rlp]: [File; 1] = a
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Mod(m) if m.ident == "rlp" => Some(File {
                shebang: None,
                attrs: vec![],
                items: m.content.as_ref().unwrap().1.clone(),
            }),
            _ => None,
        })
        .collect::<Vec<_>>()
        .try_into()
        .unwrap_or_else(|_: Vec<File>| panic!("missing rlp"));
    expect(
        method(&rlp, "", "uint"),
        "let be = v.to_be_bytes(); let skip = be.iter().take_while(|&&b| b == 0).count(); bytes(out,&be[skip..]);",
    );
    expect(
        method(&rlp, "", "bytes"),
        "if b.len() == 1 && b[0] < 0x80 { out.push(b[0]); } else { length(out,b.len(),0x80); out.extend_from_slice(b); }",
    );
    expect(
        method(&rlp, "", "list"),
        "length(out,payload.len(),0xc0); out.extend_from_slice(payload);",
    );
    expect(
        method(&rlp, "", "length"),
        "if len < 56 { out.push(short + len as u8); } else {
        let be = (len as u64).to_be_bytes(); let skip = be.iter().take_while(|&&b| b == 0).count();
        out.push(short + 55 + (8-skip) as u8); out.extend_from_slice(&be[skip..]); }",
    );
    println!(
        "def headerSize (n : Nat) : Nat := if n < 56 then 1 else 1 + (trimmed 8 n).length

def stringSize (b : Bytes) : Nat :=
  if b.length = 1 ∧ b.headD 0 < 128 then 1 else headerSize b.length + b.length

def uintSize (n : Nat) := stringSize (trimmed 16 n)

/-- Specialized to the funding constructor's empty access list. -/
def encodedSize (tx : Tx) (scheme keySize sigSize : Nat) : Nat :=
  let items := uintSize tx.chain + uintSize tx.nonce + uintSize tx.tip + uintSize tx.fee +
    uintSize tx.gas + stringSize (tx.destination.getD []) + uintSize tx.value +
    stringSize tx.payload + headerSize 0 + stringSize (bigEndian 2 scheme) +
    keySize + sigSize
  1 + headerSize items + items

def frameSize (tx : Tx) (scheme : Nat) (key sig : Bytes) : Nat :=
  encodedSize tx scheme (stringSize key) (stringSize sig)\n"
    );
}

fn main() {
    let f = file("funding");
    let a = file("account");
    let mut v = Constants::new();
    constants(&mut v, &file("sizes"), "slh_dsa::");
    constants(&mut v, &file("amount"), "");
    constants(&mut v, &a, "");
    constants(&mut v, &f, "");
    println!("import FundingTypes\n\nnamespace Ghost.Funding\n");
    for (name, lean) in [
        ("SALTED_COMMIT_DATA_BYTES", "payloadWidth"),
        ("DATA_RESERVE_WEI", "reserve"),
        ("V_MAX", "maxAmount"),
        ("COMMIT_EXECUTION_GAS", "execution"),
        ("MAX_ENVELOPE", "maxEnvelope"),
    ] {
        println!("def {lean} : Nat := {}", v[name]);
    }
    println!();
    emit_funding(&f, &v);
    emit_callers();
    emit_recovery();
    emit_backup();
    emit_account(&a, &v);
    println!("end Ghost.Funding");
}
