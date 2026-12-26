// Focused syntax projection. The complete functions are compiled unchanged
// against deterministic node labels and pinned independently of these rules.
use std::fs;
use syn::{BinOp, Expr, ImplItem, Item, RangeLimits, Stmt, Type, parse_str};

fn expr(stmt: &Stmt) -> &Expr {
    match stmt {
        Stmt::Expr(x, _) => x,
        Stmt::Local(local) => &local.init.as_ref().unwrap().expr,
        _ => panic!("expected statement"),
    }
}

fn is(x: &Expr, expected: &str) -> bool {
    *x == parse_str::<Expr>(expected).unwrap()
}

fn check(x: &Expr, expected: &str) {
    assert!(is(x, expected), "expected {expected}, got {x:?}");
}

fn method<'a>(file: &'a syn::File, ty: &str, name: &str) -> &'a [Stmt] {
    let want = parse_str::<Type>(ty).unwrap();
    file.items
        .iter()
        .find_map(|item| match item {
            Item::Impl(i) if *i.self_ty == want => i.items.iter().find_map(|item| match item {
                ImplItem::Fn(f) if f.sig.ident == name => Some(f.block.stmts.as_slice()),
                _ => None,
            }),
            _ => None,
        })
        .unwrap()
}

fn num(x: &Expr) -> u64 {
    let Expr::Lit(l) = x else { panic!("number") };
    let syn::Lit::Int(t) = &l.lit else {
        panic!("integer")
    };
    t.base10_parse().unwrap()
}

fn condition(s: &Stmt) -> &syn::ExprIf {
    let Expr::If(node) = expr(s) else {
        panic!("if condition")
    };
    node
}

fn for_loop(s: &Stmt) -> &syn::ExprForLoop {
    let Expr::ForLoop(node) = expr(s) else {
        panic!("loop")
    };
    node
}

fn write<'a>(s: &'a Stmt, left: &str) -> &'a Expr {
    let Expr::Assign(node) = expr(s) else {
        panic!("assignment")
    };
    check(&node.left, left);
    &node.right
}

fn binary(x: &Expr) -> &syn::ExprBinary {
    let Expr::Binary(node) = x else {
        panic!("binary expression")
    };
    node
}

fn comparison(x: &Expr, left: &str, right: &str) -> &'static str {
    let op = binary(x);
    check(&op.left, left);
    check(&op.right, right);
    match op.op {
        BinOp::Eq(_) => "=",
        BinOp::Ne(_) => "≠",
        BinOp::Lt(_) => "<",
        BinOp::Le(_) => "≤",
        BinOp::Gt(_) => ">",
        BinOp::Ge(_) => "≥",
        _ => panic!("comparison"),
    }
}

fn equality(x: &Expr, left: &str, right: &str) -> &'static str {
    match comparison(x, left, right) {
        "=" => "",
        "≠" => "!",
        _ => panic!("equality"),
    }
}

fn first(x: &Expr) -> &'static str {
    if is(x, "self.first") {
        "low"
    } else {
        check(x, "right.first");
        "cut"
    }
}

// Interpret the two writes in source order, respecting half-open bounds.
fn slice(s: &Stmt, otherwise: &str) -> String {
    let item = for_loop(s);
    let Expr::Reference(reference) = item.expr.as_ref() else {
        panic!("slice")
    };
    assert!(reference.mutability.is_some());
    let Expr::Index(index) = reference.expr.as_ref() else {
        panic!("slice index")
    };
    check(&index.expr, "openings");
    let Expr::Range(range) = index.index.as_ref() else {
        panic!("range")
    };
    let low = first(range.start.as_ref().unwrap());
    let mut guard = format!("{low} ≤ i");
    if let Some(end) = &range.end {
        let before = match range.limits {
            RangeLimits::HalfOpen(_) => "<",
            RangeLimits::Closed(_) => "≤",
        };
        guard.push_str(&format!(" ∧ i {before} {}", first(end)));
    }
    let [edit] = item.body.stmts.as_slice() else {
        panic!("slice write")
    };
    let hash = write(edit, "item.path[level]");
    let value = if is(hash, "self.hash") {
        "left"
    } else {
        check(hash, "right.hash");
        "right"
    };
    format!("if {guard} then {value} else {otherwise}")
}

fn check_error(s: &Stmt, msg: &str) {
    let gate = condition(s);
    assert!(gate.else_branch.is_none());
    let [ret] = gate.then_branch.stmts.as_slice() else {
        panic!("guard")
    };
    check(expr(ret), &format!("return Err({msg:?})"));
}

fn emit(file: &syn::File) -> String {
    let constants = syn::parse_file(&fs::read_to_string("limits.rs").unwrap()).unwrap();
    let [Item::Const(h), Item::Const(max)] = constants.items.as_slice() else {
        panic!("limits")
    };
    assert!(h.ident == "TREE_DEPTH" && max.ident == "MAX_TREE_LEAVES");
    let depth = num(&h.expr);
    let size = binary(&max.expr);
    assert!(matches!(size.op, BinOp::Shl(_)) && num(&size.left) == 1);
    let power = num(&size.right);
    let limit = if depth == power {
        "depth".to_owned()
    } else {
        power.to_string()
    };

    let [ranges, result] = method(file, "Subtree", "join") else {
        panic!("join")
    };
    let guard = condition(ranges);
    check(&guard.cond, "!openings.is_empty()");
    let [a, b] = guard.then_branch.stmts.as_slice() else {
        panic!("range order")
    };
    let (one, two) = (slice(a, "old"), slice(b, "out"));
    let Expr::Struct(node) = expr(result) else {
        panic!("parent")
    };
    check(
        &node.fields[0].expr,
        "tree_node(tree,level as u8,&self.hash,&right.hash)",
    );
    let keep = match first(&node.fields[1].expr) {
        "low" => "(left _right : Nat) := left",
        _ => "(_left right : Nat) := right",
    };

    let paths_type = file
        .items
        .iter()
        .find_map(|item| match item {
            Item::Struct(def) if def.ident == "Paths" => Some(def),
            _ => None,
        })
        .unwrap();
    let field = |name: &str| {
        &paths_type
            .fields
            .iter()
            .find(|f| f.ident.as_ref().is_some_and(|id| id == name))
            .unwrap()
            .ty
    };
    assert_eq!(*field("count"), parse_str::<Type>("u64").unwrap());
    assert_eq!(*field("zeros"), parse_str::<Type>("[Hash;TREE_DEPTH]").unwrap());
    let Type::Array(slots) = field("left") else {
        panic!("frontier")
    };
    let width = binary(&slots.len);
    assert!(matches!(width.op, BinOp::Add(_)));
    check(&width.left, "TREE_DEPTH");
    let extra = num(&width.right);

    let paths = |name| method(file, "Paths<T>", name);
    let [empty, fill, init] = paths("new") else {
        panic!("initial state")
    };
    check(expr(empty), "[empty_leaf();TREE_DEPTH]");
    check(
        expr(fill),
        "for level in 1..TREE_DEPTH {let prev=&zeros[level-1]; zeros[level]=tree_node(tree,(level-1) as u8,prev,prev);}",
    );
    check(
        expr(init),
        &format!(
            "Self {{tree,zeros,count:0,cached_root:None,left:[Subtree::default();TREE_DEPTH + {extra}],openings:Vec::new(),}}"
        ),
    );
    let [gate] = paths("next_position") else {
        panic!("next position")
    };
    let Expr::MethodCall(call) = expr(gate) else {
        panic!("next")
    };
    assert!(call.method == "then_some");
    check(&call.args[0], "self.count as u32");
    let Expr::Paren(par) = call.receiver.as_ref() else {
        panic!("parentheses")
    };
    let append = binary(&par.expr);
    assert!(matches!(append.op, BinOp::And(_)));
    let room = comparison(&append.left, "self.count", "MAX_TREE_LEAVES");
    let fresh = equality(&append.right, "*leaf", "self.zeros[0]");

    let [_, start, append_item, height, loop_stmt, place, inc, reset] = paths("push") else {
        panic!("push")
    };
    check(expr(start), "Subtree { hash, first:self.openings.len(), }");
    check(
        expr(append_item),
        "if let Some(item)=item {self.openings.push(Opening { item, path:Box::new([[0;32];TREE_DEPTH]), });}",
    );
    check(expr(height), "self.count.trailing_ones() as usize");
    let carry = for_loop(loop_stmt);
    check(&carry.expr, "0..height");
    check(
        write(&carry.body.stmts[0], "node"),
        "self.left[level].join(node,self.tree,level,&mut self.openings)",
    );
    check(write(place, "self.left[height]"), "node");
    check(expr(inc), "self.count += 1");
    check(write(reset, "self.cached_root"), "None");
    let [at_end, count, _, zero, loop_stmt, result] = paths("fold") else {
        panic!("fold")
    };
    let at_end = condition(at_end);
    let full = comparison(&at_end.cond, "self.count", "MAX_TREE_LEAVES");
    check(
        expr(&at_end.then_branch.stmts[0]),
        "return self.left[TREE_DEPTH].hash",
    );
    check(expr(count), "openings.len()");
    check(expr(zero), "empty(self.zeros[0])");
    let fold = for_loop(loop_stmt);
    check(&fold.expr, "self.zeros.iter().enumerate()");
    let Expr::If(pair) = write(&fold.body.stmts[0], "node") else {
        panic!("fold bit")
    };
    let taken = comparison(&pair.cond, "self.count >> level & 1", "1");
    check(
        expr(&pair.then_branch.stmts[0]),
        "self.left[level].join(node,self.tree,level,openings)",
    );
    check(
        &pair.else_branch.as_ref().unwrap().1,
        "{node.join(empty(zero),self.tree,level,openings)}",
    );
    check(expr(result), "node.hash");

    let [cached, fold, store, root] = paths("root") else {
        panic!("root")
    };
    check(expr(cached), "if let Some(root)=self.cached_root {return root;}");
    check(expr(fold), "self.fold(&mut [])");
    check(write(store, "self.cached_root"), "Some(root)");
    check(expr(root), "root");
    let [take, fold, store, clear, finish] = paths("take_paths") else {
        panic!("freeze")
    };
    check(expr(take), "core::mem::take(&mut self.openings)");
    check(expr(fold), "self.fold(&mut found)");
    check(write(store, "self.cached_root"), "Some(root)");
    let clear = for_loop(clear);
    check(&clear.expr, "&mut self.left");
    let reset = num(write(&clear.body.stmts[0], "slot.first"));
    check(expr(finish), "(root,found)");

    let coin = |name| method(file, "CoinStreamTree", name);
    let [_, busy, pos, empty, root, rebuild, start, slots, save, store, _] = coin("resume_path") else {
        panic!("resume")
    };
    check(&condition(busy).cond, "!edge.openings.is_empty()");
    check_error(busy, "the coin tree already tracks a path");
    check_error(pos, "the coin position is outside this prefix");
    check_error(empty, "cannot resume the empty coin leaf");
    check_error(rebuild, "the coin path does not match this prefix");
    let outside = comparison(&condition(pos).cond, "u64::from(position)", "edge.count");
    let absent = equality(&condition(empty).cond, "leaf", "edge.zeros[0]");
    check(
        expr(root),
        "edge.cached_root.unwrap_or_else(|| edge.fold(&mut []))",
    );
    let mismatch = equality(
        &condition(rebuild).cond,
        "merkle_root(Tree::Coin,&leaf,position,&path)",
        "root",
    );
    check(expr(start), "edge.count");
    let scan = for_loop(slots);
    check(&scan.expr, "edge.left.iter_mut().enumerate()");
    check(expr(&scan.body.stmts[0]), "1u64 << level");
    let bit = condition(&scan.body.stmts[1]);
    let occupied = comparison(&bit.cond, "edge.count & width", "0");
    check(expr(&bit.then_branch.stmts[0]), "start -= width");
    let Expr::Call(mark) = write(&bit.then_branch.stmts[1], "slot.first") else {
        panic!("resume index")
    };
    check(&mark.func, "usize::from");
    let before = comparison(&mark.args[0], "u64::from(position)", "start");
    check(
        expr(save),
        "edge.openings.push(Opening{item:position,path:Box::new(path),})",
    );
    check(write(store, "edge.cached_root"), "Some(root)");

    let [over, next, out, discard, add, _] = coin("push") else {
        panic!("push checks")
    };
    check_error(over, "the coin tree is full");
    check_error(out, "the coin leaf is out of sequence");
    let limit_hit = comparison(&condition(over).cond, "self.count()", "MAX_TREE_LEAVES");
    check(
        expr(next),
        r#"self.0.next_position(&leaf).ok_or("cannot append the empty coin leaf")?"#,
    );
    let wrong = comparison(&condition(out).cond, "position", "next");
    let discard = condition(discard);
    let replace = binary(&discard.cond);
    check(&replace.left, "track");
    check(&replace.right, "!self.0.openings.is_empty()");
    let combine = match replace.op {
        BinOp::And(_) => "&&",
        BinOp::Or(_) => "||",
        _ => panic!("replace"),
    };
    check(expr(&discard.then_branch.stmts[0]), "self.0.openings.clear()");
    let clear = for_loop(&discard.then_branch.stmts[1]);
    check(&clear.expr, "&mut self.0.left");
    assert_eq!(num(write(&clear.body.stmts[0], "slot.first")), reset);
    check(expr(add), "self.0.push(leaf,track.then_some(position))");
    let [out, _, last] = coin("take_path") else {
        panic!("take")
    };
    check(expr(out), "self.0.take_paths()");
    check(expr(last), "openings.pop().map(|o| (o.item,o.path))");

    format!(
        r#"import EdgeShared

namespace Ghost.StreamPaths

def depth : Nat := {depth}
def capacity := 2^{limit}
def keepStart {keep}
def sibling {{α : Type}} (left right old : α) (i low cut : Nat) :=
  let out := {one}
  {two}
def full (n : Nat) := decide (n {full} capacity)
def fromLeft (n l : Nat) := decide (((n >>> l) &&& 1) {taken} 1)
def occupied (n l : Nat) := decide ((n &&& (1 <<< l)) {occupied} 0)
def marked (position start : Nat) := if position {before} start then 1 else 0
def resetStart : Nat := {reset}
def steps := depth + {extra}
def resumeGate (busy : Bool) (p n : Nat) (empty matchesRoot : Bool) : Nat :=
  if busy then 1 else if p {outside} n then 2 else if {absent}empty then 3 else if {mismatch}matchesRoot then 4 else 0
def canAppend (n : Nat) (empty : Bool) := decide (n {room} capacity) && {fresh}empty
def pushGate (n p : Nat) (empty : Bool) : Nat :=
  if n {limit_hit} capacity then 1 else if !(canAppend n empty) then 2 else if p {wrong} n then 3 else 0
def replace (track busy : Bool) := track {combine} busy

end Ghost.StreamPaths
"#
    )
}

fn main() {
    let file = syn::parse_file(&fs::read_to_string("native.rs").unwrap()).unwrap();
    fs::write("ExtractedStream.lean", emit(&file)).unwrap();
}
