//! Lower the fixed plan, search guards and ordered send arguments.
//! Rust control flow outside those expressions must match the checked shapes.
use std::{collections::BTreeMap, fmt::Write, fs};
use syn::{
    BinOp, Block, Expr, File, ImplItem, Item, Lit, Pat, Path, Stmt, parse_str,
    visit_mut::{self, VisitMut},
};

fn source(name: &str) -> File {
    syn::parse_file(&fs::read_to_string(name).unwrap()).unwrap()
}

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

type Counts = BTreeMap<String, u64>;
fn value(e: &Expr, constants: &Counts) -> u64 {
    match e {
        Expr::Lit(_) => number(e),
        Expr::Path(p) => constants[&p.path.get_ident().unwrap().to_string()],
        Expr::Binary(b) if matches!(b.op, BinOp::Add(_)) => value(&b.left, constants)
            .checked_add(value(&b.right, constants))
            .unwrap(),
        _ => panic!("unsupported constant"),
    }
}
fn constants(f: &File, constants: &mut Counts) {
    for item in &f.items {
        if let Item::Const(c) = item
            && c.ident != "_"
            && !matches!(*c.expr, Expr::Array(_))
        {
            let result = value(&c.expr, constants);
            assert!(constants.insert(c.ident.to_string(), result).is_none());
        }
    }
}

fn variant(path: &Path, owner: &str) -> String {
    assert!(path.leading_colon.is_none() && path.segments.len() == 2 && path.segments[0].ident == owner);
    let mut s = path.segments[1].ident.to_string();
    s[..1].make_ascii_lowercase();
    format!(".{s}")
}

fn enum_expr(e: &Expr, owner: &str) -> String {
    let Expr::Path(p) = e else {
        panic!("expected enum variant")
    };
    variant(&p.path, owner)
}

fn read_plan(f: &File) -> String {
    let mut result = "import PlanTypes\n\nnamespace Ghost.RestorePlan\n\n".to_owned();
    let mut counts = Counts::new();
    constants(f, &mut counts);
    constants(&source("widths.rs"), &mut counts);
    assert_eq!(counts["LOOKUP_TAG_BYTES"], 16);
    for (name, lean) in [
        ("MAX_HOPS", "maxHops"),
        ("PROBES", "probes"),
        ("FOLLOW_UPS", "followUps"),
        ("QUERIES", "queries"),
        ("MINIPAGE_LEAVES", "mini"),
        ("PAGE_LEAVES", "page"),
        ("HOP_BITS", "hopBits"),
        ("LAST_DOUBLING", "lastDouble"),
        ("DEFAULT_TAG_WALK_SESSIONS", "defaultSessions"),
        ("NOTE_BYTES", "noteBytes"),
    ] {
        writeln!(result, "def {lean} : Nat := {}", counts[name]).unwrap();
    }
    let [Stmt::Expr(Expr::Match(m), None)] = body(f, "database") else {
        panic!("expected database match")
    };
    assert!(eq(&m.expr, "self"));
    writeln!(result, "\ndef database : Kind → Database").unwrap();
    for arm in &m.arms {
        assert!(arm.guard.is_none());
        let Pat::Path(k) = &arm.pat else {
            panic!("database pattern")
        };
        writeln!(
            result,
            "  | {} => {}",
            variant(&k.path, "Self"),
            enum_expr(&arm.body, "Database")
        )
        .unwrap();
    }
    let [Expr::Array(a)] = f
        .items
        .iter()
        .filter_map(|x| match x {
            Item::Const(c) if c.ident == "FOLLOW_UP_KINDS" => Some(&*c.expr),
            _ => None,
        })
        .collect::<Vec<_>>()[..]
    else {
        panic!("expected follow-up list")
    };
    let order = a.elems.iter().map(|e| enum_expr(e, "QueryKind")).collect::<Vec<_>>();
    assert_eq!(order.len() as u64, counts["FOLLOW_UPS"]);
    writeln!(result, "\ndef following : List Kind := [{}]\n", order.join(", ")).unwrap();
    result.push_str(
        "def shape (k : Kind) (slot : Nat) : Shape := ⟨database k,k,slot⟩
def plan : List Shape := (List.range queries).map fun slot =>
  shape (if slot < probes then .probe else following[slot - probes]?.getD .probe) slot\n\n",
    );
    result
}

fn comparison(op: &BinOp) -> &'static str {
    match op {
        BinOp::Lt(_) => "<",
        BinOp::Le(_) => "≤",
        BinOp::Eq(_) => "=",
        BinOp::Ne(_) => "≠",
        BinOp::Gt(_) => ">",
        BinOp::Ge(_) => "≥",
        _ => panic!("unknown comparison"),
    }
}

fn record(expr: &Expr) -> String {
    for (rust, lean) in [
        ("position", "(position o)"),
        (
            "marker.map(|m| hint_bucket(&m, marker_buckets))",
            "((marker w o).map (fun m => markRecord m w.markerBuckets))",
        ),
        (
            "Some(hint_bucket(&first_tag,overflow_buckets))",
            "(some (tagRecord (w.tag 0) w.overflowBuckets))",
        ),
    ] {
        if eq(expr, rust) {
            return lean.to_owned();
        }
    }
    let Expr::MethodCall(map) = expr else {
        panic!("mapped position")
    };
    assert!(map.method == "map" && map.args.len() == 1);
    let origin = if eq(&map.receiver, "position") {
        "position o"
    } else if eq(&map.receiver, "set_position") {
        "setPosition w o"
    } else if eq(&map.receiver, "index_position") {
        "absentLow w o"
    } else {
        panic!("position source")
    };
    let unit = if eq(&map.args[0], "|p| p / PAGE_LEAVES") {
        "page"
    } else if eq(&map.args[0], "|p| p / MINIPAGE_LEAVES") {
        "mini"
    } else {
        panic!("position division")
    };
    format!("(({origin}).map (· / {unit}))")
}

#[derive(Default)]
struct Gates {
    terms: BTreeMap<&'static str, String>,
    sends: Vec<String>,
}

impl Gates {
    fn save(&mut self, e: &mut Expr, name: &'static str, value: String) {
        assert!(self.terms.insert(name, value).is_none(), "duplicate {name}");
        *e = parse_str(name).unwrap();
    }
    fn normalized(&mut self, f: &File, name: &str, template: &str) {
        let mut stmts = body(f, name).to_vec();
        for stmt in &mut stmts {
            self.visit_stmt_mut(stmt);
        }
        expect(&stmts, template);
    }
}

impl VisitMut for Gates {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Expr::MethodCall(m) = &*e {
            if m.method == "send" && eq(&m.receiver, "sender") && !eq(&m.args[0], "QueryKind::Probe") {
                assert_eq!(m.args.len(), 2);
                let slot = self.sends.len();
                let kind = enum_expr(&m.args[0], "QueryKind");
                let target = record(&m.args[1]);
                self.sends.push(format!("send w (probes+{slot}) {kind} {target}"));
                *e = parse_str(&format!("fetch{slot}")).unwrap();
                return;
            }
            if m.method == "max" && eq(&m.receiver, "max_sessions") {
                assert_eq!(m.args.len(), 1);
                let value = format!("max n {}", number(&m.args[0]));
                self.save(e, "limit_expr", value);
                return;
            }
        }
        if let Expr::Binary(b) = &*e {
            let l = &b.left;
            let r = &b.right;
            let out = if eq(l, "next") && eq(r, "LAST_DOUBLING") {
                Some(("double_test", format!("next {} lastDouble", comparison(&b.op))))
            } else if eq(l, "next") && matches!(b.op, BinOp::MulAssign(_)) {
                Some(("step_expr", format!("next * {}", number(r))))
            } else if eq(l, "high - low") && !matches!(b.op, BinOp::Div(_)) {
                Some(("half_test", format!("hi - lo {} {}", comparison(&b.op), number(r))))
            } else if eq(l, "low") && matches!(b.op, BinOp::Add(_)) {
                let Expr::Binary(div) = &**r else { panic!("midpoint") };
                assert!(eq(&div.left, "(high-low)") && matches!(div.op, BinOp::Div(_)));
                Some(("middle_expr", format!("lo + (hi - lo) / {}", number(&div.right))))
            } else if eq(l, "&hint.tag == tag") && matches!(b.op, BinOp::And(_)) {
                let op = if eq(r, "!excluded.contains(&(*tag,hint.position))") {
                    "∉"
                } else if eq(r, "excluded.contains(&(*tag,hint.position))") {
                    "∈"
                } else {
                    panic!("exclusions")
                };
                Some(("eligible_expr", format!("h.tag = tag ∧ (tag,h.position) {op} xs")))
            } else if eq(l, "&hint.tag") && eq(r, "tag") {
                Some(("tag_low", format!("h.tag {} tag", comparison(&b.op))))
            } else if eq(l, "&hint.marker") && eq(r, "marker") {
                let name = if matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_)) {
                    "marker_exact"
                } else {
                    "marker_low"
                };
                Some((name, format!("h.marker {} key", comparison(&b.op))))
            } else if eq(l, "bound") {
                Some(("padding_test", format!("bound {} {}", comparison(&b.op), number(r))))
            } else if eq(l, "position") && matches!(b.op, BinOp::Rem(_)) {
                let divisor = if eq(r, "MINIPAGE_LEAVES") {
                    "mini"
                } else if eq(r, "PAGE_LEAVES") {
                    "page"
                } else {
                    panic!("leaf width")
                };
                Some(("leaf_index", format!("position % {divisor}")))
            } else if eq(l, "contents.type_tag == COIN_V2") && eq(r, "contents.number == number") {
                let op = match b.op {
                    BinOp::And(_) => "∧",
                    BinOp::Or(_) => "∨",
                    _ => panic!("note predicate"),
                };
                Some(("subject_expr", format!("c.coin = true {op} c.number = n")))
            } else {
                None
            };
            if let Some((name, value)) = out {
                self.save(e, name, value);
                return;
            }
        }
        visit_mut::visit_expr_mut(self, e);
    }
}

impl Gates {
    fn finish(&self, mut plan: String) {
        let table = &self.terms;
        writeln!(
            plan,
            "abbrev doubleTest (next : Nat) := {}
def advance (next : Nat) := {}
abbrev halfTest (lo hi : Nat) := {}
def middle (lo hi : Nat) := {}

def tagEligible (tag : Nat) (xs : Skips) (h : Hint) :=
  decide ({})

def tagLow (tag : Nat) (h : Hint) := decide ({})
def markerLow (key : Nat) (h : Mark) := decide ({})
def markerExact (key : Nat) (h : Mark) := decide ({})
def bucket (head count : Nat) := head * count / 2^64
def paddingRecord (bound draw : Nat) := if {} then 0 else draw % bound
def leafIndex (position : Nat) := {}
def subject (n : Nat) (c : Contents) := decide ({})
def sessionLimit (n : Nat) := {}

end Ghost.RestorePlan",
            table["double_test"],
            table["step_expr"],
            table["half_test"],
            table["middle_expr"],
            table["eligible_expr"],
            table["tag_low"],
            table["marker_low"],
            table["marker_exact"],
            table["padding_test"],
            table["leaf_index"],
            table["subject_expr"],
            table["limit_expr"]
        )
        .unwrap();
        fs::write("ExtractedPlan.lean", plan).unwrap();
        let [note, leaves, page, marker, mleaf, mpage, l_leaf, l_page, overflow] = &self.sends[..] else {
            panic!("expected nine sends")
        };
        let follow = format!(
            "import PlanRead

namespace Ghost.RestorePlan

def noteFetch (w : Observations) (o : Outcome) := {note}
def leafFetch (w : Observations) (o : Outcome) := {leaves}
def marker (w : Observations) (o : Outcome) := markerFor w o (noteFetch w o).answer (leafFetch w o).answer
def markFetch (w : Observations) (o : Outcome) := {marker}
def setPosition (w : Observations) (o : Outcome) := selectMarker (marker w o) (markFetch w o).answer

def follow (w : Observations) (o : Outcome) : List Exchange :=
  [noteFetch w o,
   leafFetch w o,
   {page},
   markFetch w o,
   {mleaf},
   {mpage},
   {l_leaf},
   {l_page},
   {overflow}]

end Ghost.RestorePlan\n"
        );
        fs::write("ExtractedFollow.lean", follow).unwrap();
    }
}
fn main() {
    let f = source("restore_requests.rs");
    let plan = read_plan(&f);
    let mut gates = Gates::default();
    expect(
        body(&f, "plan"),
        r#"
        core::array::from_fn(|slot| { let kind = if slot < PROBES { QueryKind::Probe } else {
        FOLLOW_UP_KINDS[slot - PROBES] }; QueryShape { database: kind.database(), kind, slot: slot as u8, } })"#,
    );
    expect(
        body(&f, "shape"),
        r#"
        QueryShape { database: self.database, kind: self.kind, slot: self.slot, }"#,
    );
    expect(
        body(&f, "queries"),
        r#"
        self.exchanges.iter().map(|exchange| exchange.query).collect()"#,
    );
    expect(
        body(&f, "shapes"),
        r#"
        self.exchanges.iter().map(|exchange| exchange.query.shape()).collect()"#,
    );
    expect(
        body(&f, "exchange"),
        r#"
        self.exchanges.iter().find(|exchange| exchange.query.kind == kind)"#,
    );
    expect(
        body(&f, "hint_bucket"),
        r#"
        let mut first = [0u8; 8]; let len = key.len().min(8); first[..len].copy_from_slice(&key[..len]);
        ((u128::from(u64::from_be_bytes(first)) * u128::from(buckets)) >> 64) as u64"#,
    );
    expect(
        body(&f, "send"),
        r#"
        let slot = self.exchanges.len(); let shape = plan()[slot]; debug_assert_eq!(shape.kind, kind); let mut
        randomness = [0u8; 32]; self.rng.fill_bytes(&mut randomness); let query = Query { database:
        shape.database, kind: shape.kind, slot: shape.slot, randomness, }; let padding = record.is_none(); let
        record = match record { Some(record) => record, None => random_below(self.rng,
        self.source.records(shape.database)), }; let answer = self.source.fetch(&Request { query, record });
        self.exchanges.push(Exchange { query, record, padding, answer, }); &self.exchanges[slot].answer"#,
    );
    expect(
        body(&f, "read_note"),
        r#"
        match decrypt_note(note_key, chain_id, leaf, note) { Ok(contents) => Some(contents),
        Err(NoteError::Unauthentic) => { let short = unpad_reveal_note(note)?; decrypt_note_v2(note_key,
        chain_id, leaf, &short).ok() } Err(_) => None, }"#,
    );
    expect(
        body(&f, "restore_requests"),
        r#"
        restore_requests_excluding(key, chain_id, &[], source, rng)"#,
    );
    expect(
        body(&f, "verified_coin_note"),
        r#"
        let note_bytes = match &session.exchange(QueryKind::Note)?.answer { Answer::Note(bytes) => <[u8;
        NOTE_BYTES]>::try_from(bytes.as_slice()).ok()?, _ => return None, }; let leaf_bytes = match
        &session.exchange(QueryKind::CoinLeaves)?.answer { Answer::Leaves(leaves) => *leaves.get((position %
        MINIPAGE_LEAVES) as usize)?, _ => return None, }; let leaf = Commitment::from_bytes(leaf_bytes); let
        contents = read_note(&key.note_key(), chain_id, &leaf, &note_bytes)?; if contents.type_tag != COIN_V2 ||
        contents.number != number { return None; } let expected = key.coin_commit_with_rule(number,
        contents.amount, contents.rule, contents.salt); (expected.commitment == leaf).then_some(contents)"#,
    );
    gates.normalized(
        &f,
        "probe",
        r#"
        let buckets = sender.source.records(Database::LookupHints); let ask = |sender: &mut Sender<'_, S, R>,
        number: u64| { let tag = tag_of(number); let answer = sender.send(QueryKind::Probe,
        Some(hint_bucket(&tag, buckets))); (hint_for_excluding(answer, &tag, excluded), low_hint_for(answer,
        &tag)) }; let (first, low) = ask(sender, 0); let probed = match first { None => Probed::Nothing,
        Some(first) => { let (mut low, mut low_position) = (0u64, first.position); let mut high = None; let mut
        next = 1u64; while double_test { match ask(sender, next).0 { Some(hint) => { (low, low_position) = (next,
        hint.position); step_expr; } None => { high = Some(next); break; } } } match high { None =>
        Probed::BeyondLimit, Some(mut high) => { while half_test { let middle = middle_expr; match ask(sender,
        middle).0 { Some(hint) => (low, low_position) = (middle, hint.position), None => high = middle, } }
        Probed::Found { number: low, position: low_position, } } } } }; debug_assert!(sender.exchanges.len() <=
        PROBES); while sender.exchanges.len() < PROBES { sender.send(QueryKind::Probe, None); } let absent_low =
        if matches!(probed, Probed::Nothing) { low } else { None }; (probed, absent_low)"#,
    );
    gates.normalized(
        &f,
        "hint_for_excluding",
        r#"
        match answer { Answer::LookupHints(hints) => hints .iter() .filter(|hint| eligible_expr)
        .min_by_key(|hint| hint.position) .copied(), _ => None, }"#,
    );
    gates.normalized(
        &f,
        "low_hint_for",
        r#"
        match answer { Answer::LookupHints(hints) => hints.iter().filter(|hint| tag_low).max_by_key(|hint|
        hint.tag).copied(), _ => None, }"#,
    );
    gates.normalized(
        &f,
        "marker_position",
        r#"
        let Answer::MarkerHints(hints) = answer else { return None; }; hints .iter() .find(|hint| marker_exact)
        .or_else(|| hints.iter().filter(|hint| marker_low).max_by_key(|hint| hint.marker)) .map(|hint|
        hint.set_position)"#,
    );
    gates.normalized(
        &f,
        "random_below",
        r#"
        if padding_test { return 0; } let zone = u64::MAX - u64::MAX % bound; loop { let mut bytes = [0u8; 8];
        rng.fill_bytes(&mut bytes); let value = u64::from_be_bytes(bytes); if value < zone { return value %
        bound; } }"#,
    );
    gates.normalized(
        &f,
        "restore_requests_excluding",
        r#"
        let key_bytes = key.key_bytes(); let note_key = key_bytes.note_key(); let tag_of = |number: u64|
        lookup_tag(&note_key, number); let first_tag = tag_of(0); let mut sender = Sender { source, rng,
        exchanges: Vec::with_capacity(QUERIES), }; let (probed, absent_low) = probe(&mut sender, &tag_of,
        excluded); let found = match probed { Probed::Found { number, position } => Some((number, position)),
        Probed::Nothing | Probed::BeyondLimit => None, }; let position = found.map(|(_, position)| position); let
        note = match fetch0 { Answer::Note(bytes) => <[u8; NOTE_BYTES]>::try_from(bytes.as_slice()).ok(), _ =>
        None, }; let leaf = match (fetch1, position) { (Answer::Leaves(leaves), Some(position)) =>
        leaves.get((leaf_index) as usize).copied(), _ => None, }; fetch2; let mut marker = match (found, note,
        leaf) { (Some((number, _)), Some(note), Some(leaf)) => { read_note(&note_key, chain_id,
        &Commitment::from_bytes(leaf), &note) .filter(|contents| subject_expr) .map(|contents| {
        *salted_coin_marker(&key_bytes.reveal_secret(), &key_bytes.blinding(number), &contents.salt) .as_bytes()
        }) } _ => None, }; let marker_buckets = sender.source.records(Database::MarkerHints); let marker_hints =
        fetch3; let set_position = marker.and_then(|marker| marker_position(marker_hints, &marker)); fetch4;
        fetch5; if let Some(marker) = marker.as_mut() { wipe(marker); } let index_position =
        absent_low.map(|hint| hint.index_position); fetch6; fetch7; let overflow_buckets =
        sender.source.records(Database::HintOverflow); fetch8; debug_assert_eq!(sender.exchanges.len(), QUERIES);
        RestoreRequests { probed, exchanges: sender.exchanges, }"#,
    );
    gates.normalized(
        &f,
        "restore_requests_walking_tags",
        r#"
        let limit = limit_expr; let note_key = key.note_key(); let mut skipped: Vec<(LookupTag, u64)> =
        Vec::new(); let mut sessions = Vec::new(); let mut probed = Probed::Nothing; let mut verified_note =
        None; for _ in 0..limit { let session = restore_requests_excluding(key, chain_id, &skipped, source, rng);
        probed = session.probed; match probed { Probed::Found { number, position } => { if let Some(contents) =
        verified_coin_note(key, chain_id, &session, number, position) { verified_note = Some(contents);
        sessions.push(session); break; } let tag = lookup_tag(&note_key, number); skipped.push((tag, position));
        sessions.push(session); } Probed::Nothing | Probed::BeyondLimit => { sessions.push(session); break; } } }
        TagWalkResult { sessions, probed, verified_note, skipped, }"#,
    );
    gates.finish(plan);
}
