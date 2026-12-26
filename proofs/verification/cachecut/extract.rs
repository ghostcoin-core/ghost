//! Lower the cache update loop and the read dependencies on which it relies.
use std::{env, fs};
use syn::{BinOp, Block, Expr, File, ImplItem, Item, Lit, Stmt, Type, parse_str};

fn method<'a>(file: &'a File, name: &str) -> &'a [Stmt] {
    let mut methods = vec![];
    for item in &file.items {
        if let Item::Impl(imp) = item
            && matches!(&*imp.self_ty, Type::Path(p) if p.path.is_ident("MerkleCache"))
        {
            for member in &imp.items {
                if let ImplItem::Fn(f) = member
                    && f.sig.ident == name
                {
                    methods.push(&f.block.stmts[..]);
                }
            }
        }
    }
    assert_eq!(methods.len(), 1, "expected one MerkleCache::{name}");
    methods[0]
}

fn expr(e: &Expr, src: &str) -> bool {
    *e == parse_str::<Expr>(src).unwrap()
}

fn expect(stmts: &[Stmt], src: &str) {
    assert_eq!(stmts, parse_str::<Block>(&format!("{{{src}}}")).unwrap().stmts);
}

fn number(e: &Expr) -> usize {
    let Expr::Lit(expr) = e else { panic!("expected literal") };
    let Lit::Int(value) = &expr.lit else {
        panic!("expected natural number")
    };
    value.base10_parse().unwrap()
}

fn divisor(stmt: &Stmt, name: &str) -> usize {
    let Stmt::Expr(Expr::Binary(b), Some(_)) = stmt else {
        panic!("division")
    };
    assert!(expr(&b.left, name) && matches!(b.op, BinOp::DivAssign(_)));
    number(&b.right)
}

fn predicate(e: &Expr) -> String {
    if let Expr::Binary(b) = e
        && matches!(b.op, BinOp::And(_))
    {
        return format!("{} && {}", predicate(&b.left), predicate(&b.right));
    }
    for (src, target) in [
        ("same_width", "sameWidth"),
        ("!same_width", "!sameWidth"),
        ("previous.is_some()", "previous.isSome"),
        ("edge.is_some()", "edge.isSome"),
        ("previous.is_none()", "previous.isNone"),
        ("edge.is_none()", "edge.isNone"),
    ] {
        if expr(e, src) {
            return target.to_owned();
        }
    }
    panic!("unknown break condition");
}

fn main() {
    let file = syn::parse_file(&fs::read_to_string(env::args().nth(1).unwrap()).unwrap()).unwrap();
    let [depth] = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Const(c) if c.ident == "TREE_DEPTH" => Some(number(&c.expr)),
            _ => None,
        })
        .collect::<Vec<_>>()[..]
    else {
        panic!("expected one depth")
    };

    let [Stmt::Expr(Expr::ForLoop(rows), None)] = method(&file, "changed") else {
        panic!("expected row loop")
    };
    assert!(expr(&rows.expr, "&mut self.levels"));
    assert!(matches!(&*rows.pat, syn::Pat::Ident(p) if p.ident=="row"));
    let [low, last, bindings @ .., Stmt::Expr(Expr::If(test), None)] = &rows.body.stmts[..] else {
        panic!("loop shape")
    };
    let parent = divisor(low, "low");
    assert_eq!(parent, divisor(last, "last"));
    expect(
        bindings,
        r#"
        let same_width = row.len() == last + 1;
        row.resize_with(last + 1, OnceLock::new);
        let previous = row[low].take();
        let edge = row[last].take();
    "#,
    );
    assert!(test.else_branch.is_none());
    expect(&test.then_branch.stmts, "break;");
    let guard = predicate(&test.cond);
    println!("import CacheRows\n\nnamespace Ghost.CacheCut\n");
    println!("def depth : Nat := {depth}\ndef parent (i : Nat) := i / {parent}\n");
    println!(
        r#"def changeRow (r : Row α) (low last : Nat) :=
  let sameWidth := r.length == last + 1
  let resized := r.resize (last + 1)
  let previous := resized.slot low
  let afterLow := resized.erase low
  let edge := afterLow.slot last
  let updated := afterLow.erase last
  (updated, {guard})
"#
    );

    // Publication uses get_or_init after recursively resolving both children.
    // The first two exits publish no slot at this level.
    expect(
        method(&file, "new"),
        r#"
        Self {
            tag,
            zeros: Box::new(empty_subtrees(tag)),
            levels: (0..TREE_DEPTH).map(|_| vec![OnceLock::new()]).collect(),
        }
    "#,
    );
    expect(
        method(&file, "subtree"),
        r#"
        if height == 0 {
            return leaf(at).unwrap_or(self.zeros[0]);
        }
        let level = height - 1;
        let Some(slot) = self.levels[level].get(at) else {
            return self.zeros[height];
        };
        *slot.get_or_init(|| {
            let left = self.subtree(level, 2 * at, leaf);
            let right = self.subtree(level, 2 * at + 1, leaf);
            node(self.tag, level, &left, &right)
        })
    "#,
    );
    expect(
        method(&file, "siblings"),
        r#"
        std::array::from_fn(|level| {
            let sibling = self.subtree(level, at ^ 1, &leaf);
            at /= 2;
            sibling
        })
    "#,
    );
    println!(
        r#"def ready (lower : Row α) (i : Nat) :=
  (2*i < lower.length → lower.slot (2*i) ≠ none) ∧
  (2*i+1 < lower.length → lower.slot (2*i+1) ≠ none)
"#
    );
    expect(
        method(&file, "clone"),
        r#"
        let mut levels = Vec::with_capacity(self.levels.len());
        for row in self.levels.iter().rev() {
            levels.push(row.clone());
        }
        levels.reverse();
        Self { tag: self.tag, zeros: self.zeros.clone(), levels, }
    "#,
    );
    println!("def parentFirst (parentTime childTime : Nat) := parentTime ≤ childTime\n\nend Ghost.CacheCut");
}
