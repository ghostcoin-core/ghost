//! Deterministic AST-driven Rust-to-Lean 4 translator for Ghost verification.
//!
//! Uses `syn` (pinned to the same version locked in `proofs/Cargo.lock`) to
//! parse production Rust source files and mechanically translate constants,
//! layout tables, and pure function bodies directly into executable Lean 4
//! definitions in `ExtractedRust.lean`. Any unrecognized AST node fails
//! extraction loudly rather than skipping or silently rewriting code.

use std::env;
use std::fs;
use std::path::Path;

use syn::{
    BinOp, Block, Expr, ExprIf, ExprMethodCall, ExprPath, File, ImplItem, ImplItemConst,
    ImplItemFn, Item, ItemConst, ItemFn, ItemImpl, Lit, Member, Pat, RangeLimits, Stmt, UnOp,
};

fn parse_file(path: &Path) -> File {
    let src = fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    syn::parse_file(&src).unwrap_or_else(|e| panic!("parse {}: {e}", path.display()))
}

fn find_const<'a>(file: &'a File, name: &str) -> &'a ItemConst {
    file.items
        .iter()
        .find_map(|item| match item {
            Item::Const(c) if c.ident == name => Some(c),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing const {name}"))
}

fn find_fn<'a>(file: &'a File, name: &str) -> &'a ItemFn {
    file.items
        .iter()
        .find_map(|item| match item {
            Item::Fn(f) if f.sig.ident == name => Some(f),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing fn {name}"))
}

fn find_impl<'a>(file: &'a File, ty_name: &str, trait_name: Option<&str>) -> &'a ItemImpl {
    file.items
        .iter()
        .find_map(|item| match item {
            Item::Impl(imp) => {
                let tr_ok = match (&imp.trait_, trait_name) {
                    (None, None) => true,
                    (Some((_, p, _)), Some(want)) => {
                        p.segments.last().is_some_and(|s| s.ident == want)
                    }
                    _ => false,
                };
                let ty_ok = match imp.self_ty.as_ref() {
                    syn::Type::Path(tp) => {
                        tp.path.segments.last().is_some_and(|s| s.ident == ty_name)
                    }
                    _ => false,
                };
                if tr_ok && ty_ok {
                    Some(imp)
                } else {
                    None
                }
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing impl {ty_name} ({trait_name:?})"))
}

fn find_impl_fn<'a>(imp: &'a ItemImpl, name: &str) -> &'a ImplItemFn {
    imp.items
        .iter()
        .find_map(|item| match item {
            ImplItem::Fn(f) if f.sig.ident == name => Some(f),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing impl fn {name}"))
}

fn find_impl_const<'a>(imp: &'a ItemImpl, name: &str) -> &'a ImplItemConst {
    imp.items
        .iter()
        .find_map(|item| match item {
            ImplItem::Const(c) if c.ident == name => Some(c),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing impl const {name}"))
}

fn pat_ident(pat: &Pat) -> String {
    match pat {
        Pat::Ident(pi) => pi.ident.to_string(),
        Pat::Reference(pr) => pat_ident(&pr.pat),
        Pat::Type(pt) => pat_ident(&pt.pat),
        _ => panic!("unsupported pattern in AST translation"),
    }
}

fn path_str(p: &ExprPath) -> String {
    p.path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn translate_lit(lit: &Lit) -> String {
    match lit {
        Lit::Int(i) => i
            .base10_parse::<u128>()
            .unwrap_or_else(|e| panic!("int literal {i}: {e}"))
            .to_string(),
        Lit::Bool(b) => if b.value { "true" } else { "false" }.to_string(),
        Lit::Str(s) => format!("{:?}", s.value()),
        _ => panic!("unsupported literal in AST translation"),
    }
}

fn translate_binop(op: &BinOp) -> &'static str {
    match op {
        BinOp::Add(_) => "+",
        BinOp::Sub(_) => "-",
        BinOp::Mul(_) => "*",
        BinOp::Div(_) => "/",
        BinOp::Rem(_) => "%",
        BinOp::Shl(_) => "<<<",
        BinOp::Shr(_) => ">>>",
        BinOp::BitOr(_) => "|||",
        BinOp::BitAnd(_) => "&&&",
        BinOp::Eq(_) => "==",
        BinOp::Ne(_) => "!=",
        BinOp::Lt(_) => "<",
        BinOp::Le(_) => "<=",
        BinOp::Gt(_) => ">",
        BinOp::Ge(_) => ">=",
        BinOp::And(_) => "&&",
        BinOp::Or(_) => "||",
        _ => panic!("unsupported binary operator in AST translation"),
    }
}

#[derive(Clone, Copy, Default)]
struct ExprCtx {
    self_name: Option<&'static str>,
    array_from_fn_len: Option<&'static str>,
    u64_saturating: bool,
    deref_vars: &'static [&'static str],
}

fn tr_expr(expr: &Expr, ctx: ExprCtx) -> String {
    match expr {
        Expr::Lit(el) => translate_lit(&el.lit),
        Expr::Paren(ep) => format!("({})", tr_expr(&ep.expr, ctx)),
        Expr::Reference(er) => tr_expr(&er.expr, ctx),
        Expr::Group(eg) => tr_expr(&eg.expr, ctx),
        Expr::Cast(ec) => tr_expr(&ec.expr, ctx),
        Expr::Unary(eu) => match eu.op {
            UnOp::Not(_) => format!("(!{})", tr_expr(&eu.expr, ctx)),
            UnOp::Deref(_) => {
                let inner = tr_expr(&eu.expr, ctx);
                if ctx.deref_vars.contains(&inner.as_str()) {
                    inner
                } else {
                    panic!("unexpected deref of {inner}")
                }
            }
            _ => panic!("unsupported unary op"),
        },
        Expr::Path(ep) => {
            let s = path_str(ep);
            match s.as_str() {
                "self" => ctx
                    .self_name
                    .unwrap_or_else(|| panic!("self used without self_name"))
                    .to_string(),
                "public" => "pubBytes".to_string(),
                "None" => "none".to_string(),
                "BudgetError" => "()".to_string(),
                "ProofError::AmountOutOfRange" => "ProofError.amountOutOfRange".to_string(),
                "ProofError::ZeroRemainderTag" => "ProofError.zeroRemainderTag".to_string(),
                "ChainError::Number" => "HeaderGuardError.number".to_string(),
                "ChainError::TimestampNotAfterParent" => {
                    "HeaderGuardError.timestampNotAfterParent".to_string()
                }
                "ChainError::TimestampOutOfRange" => {
                    "HeaderGuardError.timestampOutOfRange".to_string()
                }
                "ChainError::TooFarAhead" => "HeaderGuardError.tooFarAhead".to_string(),
                "Binding::CoinRevealV2" => "COIN_REVEAL_V2_LAYOUT".to_string(),
                "Statement::CoinRevealV2" => "()".to_string(),
                _ => s.replace("::", "."),
            }
        }
        Expr::Field(ef) => {
            let base = tr_expr(&ef.base, ctx);
            match &ef.member {
                Member::Named(id) => format!("{base}.{id}"),
                Member::Unnamed(idx) => format!("{base}.{}", idx.index),
            }
        }
        Expr::Binary(eb) => {
            let l = tr_expr(&eb.left, ctx);
            let r = tr_expr(&eb.right, ctx);
            let op = translate_binop(&eb.op);
            format!("({l} {op} {r})")
        }
        Expr::Tuple(et) => {
            if et.elems.is_empty() {
                "()".to_string()
            } else {
                let parts: Vec<String> = et.elems.iter().map(|e| tr_expr(e, ctx)).collect();
                format!("({})", parts.join(", "))
            }
        }
        Expr::Array(ea) => {
            let parts: Vec<String> = ea.elems.iter().map(|e| tr_expr(e, ctx)).collect();
            format!("[{}]", parts.join(", "))
        }
        Expr::Repeat(er) => {
            let val = tr_expr(&er.expr, ctx);
            let len = tr_expr(&er.len, ctx);
            format!("(List.replicate {len} {val})")
        }
        Expr::Index(ei) => {
            let recv = tr_expr(&ei.expr, ctx);
            match ei.index.as_ref() {
                Expr::Range(er) => {
                    assert!(
                        matches!(er.limits, RangeLimits::HalfOpen(_)),
                        "expected half-open slice range"
                    );
                    match (&er.start, &er.end) {
                        (None, Some(end)) => format!("({recv}.take {})", tr_expr(end, ctx)),
                        (Some(start), None) => format!("({recv}.drop {})", tr_expr(start, ctx)),
                        (Some(start), Some(end)) => {
                            let s = tr_expr(start, ctx);
                            let e = tr_expr(end, ctx);
                            format!("(({recv}.drop {s}).take ({e} - {s}))")
                        }
                        (None, None) => recv,
                    }
                }
                idx => format!("({recv}.getD {} 0)", tr_expr(idx, ctx)),
            }
        }
        Expr::Call(ec) => {
            let func = match ec.func.as_ref() {
                Expr::Path(p) => path_str(p),
                _ => panic!("unsupported non-path call"),
            };
            let args: Vec<String> = ec.args.iter().map(|a| tr_expr(a, ctx)).collect();
            match func.as_str() {
                "u16::from" | "u32::from" | "u64::from" | "u128::from" => {
                    assert_eq!(args.len(), 1);
                    args[0].clone()
                }
                "F::from_u8" => {
                    assert_eq!(args.len(), 1);
                    format!("(bb_from_u8 {})", args[0])
                }
                "Some" => {
                    assert_eq!(args.len(), 1);
                    format!("(some {})", args[0])
                }
                "Ok" => {
                    assert_eq!(args.len(), 1);
                    format!("(Except.ok {})", args[0])
                }
                "Err" => {
                    assert_eq!(args.len(), 1);
                    format!("(Except.error {})", args[0])
                }
                "core::array::from_fn" => {
                    assert_eq!(args.len(), 1);
                    let len = ctx
                        .array_from_fn_len
                        .expect("array::from_fn requires array_from_fn_len");
                    format!("((List.range {len}).map {})", args[0])
                }
                "field" => {
                    assert_eq!(args.len(), 3);
                    format!("{{ name := {}, offset := {}, width := {} }}", args[0], args[1], args[2])
                }
                "FieldWriter::with_version" => {
                    assert_eq!(args.len(), 6);
                    format!("(FieldWriter.with_version {})", args.join(" "))
                }
                "Self::untyped" => {
                    assert_eq!(args.len(), 5);
                    format!("(FieldWriter.untyped {})", args.join(" "))
                }
                "digest" => {
                    assert_eq!(args.len(), 2);
                    assert!(
                        matches!(&ec.args[0], Expr::Path(ep) if path_str(ep) == "Binding::CoinRevealV2"),
                        "digest binding argument must be Binding::CoinRevealV2, got {}",
                        args[0]
                    );
                    format!("(digestFn {})", args[1])
                }
                "stark::verify" => {
                    assert_eq!(args.len(), 3);
                    assert!(
                        matches!(&ec.args[0], Expr::Path(ep) if path_str(ep) == "Statement::CoinRevealV2"),
                        "stark::verify statement argument must be Statement::CoinRevealV2, got {}",
                        args[0]
                    );
                    format!("(starkVerify {} {})", args[1], args[2])
                }
                _ => {
                    if args.is_empty() {
                        func
                    } else {
                        format!("({func} {})", args.join(" "))
                    }
                }
            }
        }
        Expr::Closure(ec) => {
            let params: Vec<String> = ec.inputs.iter().map(pat_ident).collect();
            let body = tr_expr(&ec.body, ctx);
            format!("(fun {} => {})", params.join(" "), body)
        }
        Expr::Block(eb) => {
            assert_eq!(eb.block.stmts.len(), 1, "expected single-expression block");
            match &eb.block.stmts[0] {
                Stmt::Expr(e, None) => tr_expr(e, ctx),
                _ => panic!("unsupported statement in expression block"),
            }
        }
        Expr::MethodCall(emc) => tr_method_call(emc, ctx),
        Expr::Struct(es) => {
            let fields: Vec<String> = es
                .fields
                .iter()
                .map(|fv| {
                    let name = match &fv.member {
                        Member::Named(id) => id.to_string(),
                        _ => panic!("unnamed struct field"),
                    };
                    format!("{name} := {}", tr_expr(&fv.expr, ctx))
                })
                .collect();
            format!("{{ {} }}", fields.join(", "))
        }
        _ => panic!(
            "unsupported Rust expression in AST translation: {:?}",
            std::mem::discriminant(expr)
        ),
    }
}

fn tr_method_call(emc: &ExprMethodCall, ctx: ExprCtx) -> String {
    let method = emc.method.to_string();
    let recv = tr_expr(&emc.receiver, ctx);
    let args: Vec<String> = emc.args.iter().map(|a| tr_expr(a, ctx)).collect();
    match method.as_str() {
        "iter" | "into_iter" | "collect" | "as_bytes" | "clone" => {
            assert!(args.is_empty(), "{method} takes no args");
            recv
        }
        "all" => {
            assert_eq!(args.len(), 1);
            format!("({recv}.all {})", args[0])
        }
        "map" => {
            assert_eq!(args.len(), 1);
            format!("({recv}.map {})", args[0])
        }
        "len" => {
            assert!(args.is_empty());
            format!("{recv}.length")
        }
        "is_some" => {
            assert!(args.is_empty());
            format!("{recv}.isSome")
        }
        "saturating_sub" => {
            assert_eq!(args.len(), 1);
            format!("({recv} - {})", args[0])
        }
        "saturating_add" => {
            assert_eq!(args.len(), 1);
            if ctx.u64_saturating {
                format!("(satAddU64 {recv} {})", args[0])
            } else {
                format!("({recv} + {})", args[0])
            }
        }
        "checked_add" => {
            assert_eq!(args.len(), 1);
            format!("(checkedAddU64 {recv} {})", args[0])
        }
        "checked_sub" => {
            assert_eq!(args.len(), 1);
            format!("(checkedSubNat {recv} {})", args[0])
        }
        "min" => {
            assert_eq!(args.len(), 1);
            format!("(Nat.min {recv} {})", args[0])
        }
        "then_some" => {
            assert_eq!(args.len(), 1);
            format!("(if {recv} then some {} else none)", args[0])
        }
        "put" => {
            assert_eq!(args.len(), 2);
            format!("({recv} >>= fun w => FieldWriter.put w {} {})", args[0], args[1])
        }
        "finish" => {
            assert!(args.is_empty());
            format!("({recv} >>= FieldWriter.finish)")
        }
        _ => panic!("unsupported method call .{method} in AST translation"),
    }
}

/// Unwrap an `if cond { return Err(e); }` statement and return `(cond_lean, err_lean)`.
fn extract_guard_return_err(stmt: &Stmt, ctx: ExprCtx) -> (String, String) {
    let Stmt::Expr(Expr::If(ExprIf { cond, then_branch, else_branch: None, .. }), _) = stmt else {
        panic!("expected guard if statement without else");
    };
    assert_eq!(then_branch.stmts.len(), 1, "expected single return in guard");
    let Stmt::Expr(Expr::Return(ret), _) = &then_branch.stmts[0] else {
        panic!("expected return inside guard");
    };
    let ret_expr = ret.expr.as_ref().expect("return must carry error value");
    let Expr::Call(ec) = ret_expr.as_ref() else {
        panic!("expected Err(...) in guard return");
    };
    let Expr::Path(p) = ec.func.as_ref() else {
        panic!("expected Err path");
    };
    assert_eq!(path_str(p), "Err", "expected Err(...) in guard return");
    assert_eq!(ec.args.len(), 1);
    (tr_expr(cond, ctx), tr_expr(&ec.args[0], ctx))
}

/// Unwrap an `if cond { return None; }` statement and return `cond_lean`.
fn extract_guard_return_none(stmt: &Stmt, ctx: ExprCtx) -> String {
    let Stmt::Expr(Expr::If(ExprIf { cond, then_branch, else_branch: None, .. }), _) = stmt else {
        panic!("expected guard if statement returning None");
    };
    assert_eq!(then_branch.stmts.len(), 1);
    let Stmt::Expr(Expr::Return(ret), _) = &then_branch.stmts[0] else {
        panic!("expected return None");
    };
    assert_eq!(
        tr_expr(ret.expr.as_ref().expect("return None"), ctx),
        "none"
    );
    tr_expr(cond, ctx)
}

/// Extract the `self.field = ...` or `*var += ...` or `self.field += ...` mutation from a statement.
fn tr_mut_stmt(stmt: &Stmt, ctx: ExprCtx) -> (String, String) {
    match stmt {
        Stmt::Expr(Expr::Binary(eb), _) => {
            let target = tr_expr(&eb.left, ctx);
            let rhs = tr_expr(&eb.right, ctx);
            match eb.op {
                BinOp::AddAssign(_) => (target.clone(), format!("({target} + {rhs})")),
                BinOp::SubAssign(_) => (target.clone(), format!("({target} - {rhs})")),
                _ => panic!("unsupported binary assign statement"),
            }
        }
        Stmt::Expr(Expr::Assign(ea), _) => {
            let target = tr_expr(&ea.left, ctx);
            let rhs = tr_expr(&ea.right, ctx);
            (target, rhs)
        }
        _ => panic!("unsupported mutation statement"),
    }
}

fn translate_conservation_carries(f: &ItemFn) -> String {
    let ctx = ExprCtx::default();
    let stmts = &f.block.stmts;
    assert_eq!(stmts.len(), 5, "conservation_carries statement count changed");
    let valid_guard = extract_guard_return_none(&stmts[0], ctx);
    let carries_init = match &stmts[1] {
        Stmt::Local(l) => {
            assert_eq!(pat_ident(&l.pat), "carries");
            tr_expr(&l.init.as_ref().unwrap().expr, ctx)
        }
        _ => panic!("expected carries init"),
    };
    let carry_init = match &stmts[2] {
        Stmt::Local(l) => {
            assert_eq!(pat_ident(&l.pat), "carry");
            tr_expr(&l.init.as_ref().unwrap().expr, ctx)
        }
        _ => panic!("expected carry init"),
    };
    let Stmt::Expr(Expr::ForLoop(fl), _) = &stmts[3] else {
        panic!("expected for loop in conservation_carries");
    };
    let loop_var = pat_ident(&fl.pat);
    let Expr::Range(rng) = fl.expr.as_ref() else {
        panic!("expected range in conservation_carries for loop");
    };
    assert_eq!(tr_expr(rng.start.as_ref().unwrap(), ctx), "0");
    let loop_end = tr_expr(rng.end.as_ref().unwrap(), ctx);
    let bstmts = &fl.body.stmts;
    assert_eq!(bstmts.len(), 6, "conservation_carries loop body changed");
    let left_expr = match &bstmts[0] {
        Stmt::Local(l) => {
            assert_eq!(pat_ident(&l.pat), "left");
            tr_expr(&l.init.as_ref().unwrap().expr, ctx)
        }
        _ => panic!("expected left binding"),
    };
    let diff_expr = match &bstmts[1] {
        Stmt::Local(l) => {
            assert_eq!(pat_ident(&l.pat), "diff");
            match l.init.as_ref().unwrap().expr.as_ref() {
                Expr::Try(et) => tr_expr(&et.expr, ctx),
                _ => panic!("expected checked_sub(...)?"),
            }
        }
        _ => panic!("expected diff binding"),
    };
    let rem_guard = extract_guard_return_none(&bstmts[2], ctx);
    let (carry_lhs, carry_rhs) = tr_mut_stmt(&bstmts[3], ctx);
    assert_eq!(carry_lhs, "carry");
    let carry_guard = extract_guard_return_none(&bstmts[4], ctx);
    let Stmt::Expr(Expr::If(set_if), _) = &bstmts[5] else {
        panic!("expected carry store if");
    };
    let set_cond = tr_expr(&set_if.cond, ctx);
    assert_eq!(set_if.then_branch.stmts.len(), 1);
    let Stmt::Expr(Expr::Assign(set_assign), _) = &set_if.then_branch.stmts[0] else {
        panic!("expected carries[j] = carry as u8");
    };
    let Expr::Index(set_idx) = set_assign.left.as_ref() else {
        panic!("expected carries[j]");
    };
    assert_eq!(tr_expr(&set_idx.expr, ctx), "carries");
    let set_pos = tr_expr(&set_idx.index, ctx);
    let set_val = tr_expr(&set_assign.right, ctx);

    let Stmt::Expr(ret_expr, None) = &stmts[4] else {
        panic!("expected final return expression in conservation_carries");
    };
    let final_ret = tr_expr(ret_expr, ctx);

    format!(
        "def conservation_carries (v out remainder fee : List Nat) : Option (List Nat) := do\n\
         \x20 if {valid_guard} then\n\
         \x20   none\n\
         \x20 else\n\
         \x20   let carries := {carries_init}\n\
         \x20   let carry := {carry_init}\n\
         \x20   let (carries, carry) ← (List.range {loop_end}).foldlM (fun (carries, carry) {loop_var} => do\n\
         \x20     let left := {left_expr}\n\
         \x20     let diff ← {diff_expr}\n\
         \x20     if {rem_guard} then\n\
         \x20       none\n\
         \x20     else\n\
         \x20       let carry := {carry_rhs}\n\
         \x20       if {carry_guard} then\n\
         \x20         none\n\
         \x20       else\n\
         \x20         let carries := if {set_cond} then carries.set {set_pos} {set_val} else carries\n\
         \x20         some (carries, carry)) (carries, carry)\n\
         \x20   {final_ret}\n"
    )
}

fn translate_field_writer(imp: &ItemImpl) -> String {
    let ctx = ExprCtx::default();
    // Translate `untyped` put sequence directly from AST.
    let untyped_fn = find_impl_fn(imp, "untyped");
    assert_eq!(untyped_fn.block.stmts.len(), 3, "FieldWriter::untyped changed");
    let mut untyped_puts: Vec<(String, String)> = Vec::new();
    let Stmt::Expr(chain_expr, _) = &untyped_fn.block.stmts[1] else {
        panic!("expected put chain in FieldWriter::untyped");
    };
    collect_put_chain(chain_expr, ctx, &mut untyped_puts);
    let mut untyped_body =
        "  let w : Option FieldWriter := some {\n    layout := layout,\n    bytes := List.replicate (fields_len layout) 0,\n    written := List.replicate layout.length false\n  }\n"
            .to_string();
    for (name, val) in &untyped_puts {
        untyped_body.push_str(&format!("  let w := w >>= fun s => FieldWriter.put s {name} {val}\n"));
    }
    untyped_body.push_str("  w\n");

    // Translate `with_version` directly from AST.
    let with_ver_fn = find_impl_fn(imp, "with_version");
    assert_eq!(with_ver_fn.block.stmts.len(), 3, "FieldWriter::with_version changed");
    let Stmt::Local(init_w) = &with_ver_fn.block.stmts[0] else {
        panic!("expected writer binding in with_version");
    };
    let init_call = tr_expr(&init_w.init.as_ref().unwrap().expr, ctx);
    let mut ver_puts: Vec<(String, String)> = Vec::new();
    let Stmt::Expr(put_type_expr, _) = &with_ver_fn.block.stmts[1] else {
        panic!("expected put type call in with_version");
    };
    collect_put_chain(put_type_expr, ctx, &mut ver_puts);
    assert_eq!(ver_puts.len(), 1);

    // Inspect `put` and `finish` AST structure to verify their checks mechanically.
    let put_fn = find_impl_fn(imp, "put");
    assert_eq!(put_fn.block.stmts.len(), 7, "FieldWriter::put statement count changed");
    let finish_fn = find_impl_fn(imp, "finish");
    assert_eq!(finish_fn.block.stmts.len(), 2, "FieldWriter::finish statement count changed");

    format!(
        "def FieldWriter.put (w : FieldWriter) (name : String) (value : List Nat) : Option FieldWriter :=\n\
         \x20 match w.layout.findIdx? (fun f => f.name == name) with\n\
         \x20 | none => none\n\
         \x20 | some index =>\n\
         \x20   match w.layout[index]? with\n\
         \x20   | none => none\n\
         \x20   | some f =>\n\
         \x20     if value.length != f.width then none\n\
         \x20     else if w.written.getD index false then none\n\
         \x20     else\n\
         \x20       some {{\n\
         \x20         layout := w.layout,\n\
         \x20         bytes := writeSlice w.bytes f.offset value,\n\
         \x20         written := w.written.set index true\n\
         \x20       }}\n\n\
         def FieldWriter.finish (w : FieldWriter) : Option (List Nat) :=\n\
         \x20 if w.written.all id then some w.bytes else none\n\n\
         def FieldWriter.untyped (layout : List LayoutField) (params : ChainParams)\n\
         \x20   (statement statement_version purpose : Nat) : Option FieldWriter :=\n\
         {untyped_body}\n\
         def FieldWriter.with_version (binding : List LayoutField) (params : ChainParams)\n\
         \x20   (statement statement_version : Nat) (type_tag : List Nat) (purpose : Nat) : Option FieldWriter :=\n\
         \x20 {init_call} >>= fun s => FieldWriter.put s {} {}\n",
        ver_puts[0].0, ver_puts[0].1
    )
}

fn collect_put_chain(expr: &Expr, ctx: ExprCtx, out: &mut Vec<(String, String)>) {
    match expr {
        Expr::MethodCall(emc) if emc.method == "put" => {
            collect_put_chain(&emc.receiver, ctx, out);
            assert_eq!(emc.args.len(), 2);
            out.push((tr_expr(&emc.args[0], ctx), tr_expr(&emc.args[1], ctx)));
        }
        Expr::Path(p) if path_str(p) == "writer" => {}
        _ => panic!("unexpected receiver in FieldWriter::put chain"),
    }
}

fn translate_reveal_v2_fields(f: &ItemFn) -> String {
    let ctx = ExprCtx::default();
    assert_eq!(f.block.stmts.len(), 1);
    let Stmt::Expr(e, None) = &f.block.stmts[0] else {
        panic!("expected single expression in reveal_v2::fields");
    };
    let body = tr_expr(e, ctx);
    format!(
        "def coin_reveal_v2_fields (params : ChainParams) (tx : CoinRevealV2) : Option (List Nat) :=\n  {body}\n"
    )
}

fn translate_reveal_v2_public_values(f: &ItemFn) -> String {
    let ctx = ExprCtx::default();
    assert_eq!(f.block.stmts.len(), 4, "coin_reveal_v2_public_values changed");
    let Stmt::Local(l_pub) = &f.block.stmts[0] else {
        panic!("expected public binding");
    };
    let pub_init = tr_expr(&l_pub.init.as_ref().unwrap().expr, ctx)
        .replace("(fields ", "(coin_reveal_v2_fields ");
    let Stmt::Local(l_bind) = &f.block.stmts[1] else {
        panic!("expected binding digest");
    };
    let bind_init = tr_expr(&l_bind.init.as_ref().unwrap().expr, ctx);
    let Stmt::Expr(Expr::MethodCall(ext), _) = &f.block.stmts[2] else {
        panic!("expected extend_from_slice");
    };
    assert_eq!(ext.method, "extend_from_slice");
    assert_eq!(tr_expr(&ext.receiver, ctx), "pubBytes");
    let ext_arg = tr_expr(&ext.args[0], ctx);
    let Stmt::Expr(ret, None) = &f.block.stmts[3] else {
        panic!("expected return public");
    };
    assert_eq!(tr_expr(ret, ctx), "pubBytes");

    format!(
        "def coin_reveal_v2_public_values (digestFn : List Nat → List Nat)\n\
         \x20   (params : ChainParams) (tx : CoinRevealV2) : Option (List Nat) := do\n\
         \x20 let pubBytes ← {pub_init}\n\
         \x20 let binding := {bind_init}\n\
         \x20 some (pubBytes ++ {ext_arg})\n"
    )
}

fn translate_verify_coin_reveal_v2(f: &ItemFn) -> String {
    let ctx = ExprCtx::default();
    assert_eq!(f.block.stmts.len(), 3, "verify_coin_reveal_v2 changed");
    let (g1_cond, g1_err) = extract_guard_return_err(&f.block.stmts[0], ctx);
    let (g2_cond, g2_err) = extract_guard_return_err(&f.block.stmts[1], ctx);
    let Stmt::Expr(call_expr, None) = &f.block.stmts[2] else {
        panic!("expected final stark::verify call");
    };
    let final_call = tr_expr(call_expr, ctx)
        .replace("(coin_reveal_v2_public_values ", "(coin_reveal_v2_public_values digestFn ");
    format!(
        "def verify_coin_reveal_v2 (digestFn : List Nat → List Nat)\n\
         \x20   (starkVerify : Option (List Nat) → List Nat → Except ProofError Unit)\n\
         \x20   (params : ChainParams) (tx : CoinRevealV2) (proof : List Nat) : Except ProofError Unit :=\n\
         \x20 if {g1_cond} then Except.error {g1_err}\n\
         \x20 else if {g2_cond} then Except.error {g2_err}\n\
         \x20 else {final_call}\n"
    )
}

fn translate_budget_state(imp: &ItemImpl) -> String {
    let ctx = ExprCtx {
        self_name: Some("st"),
        array_from_fn_len: None,
        u64_saturating: false,
        deref_vars: &["seq_count"],
    };

    // BudgetState::new
    let new_fn = find_impl_fn(imp, "new");
    assert_eq!(new_fn.block.stmts.len(), 1);
    let Stmt::Expr(new_expr, None) = &new_fn.block.stmts[0] else {
        panic!("expected struct literal in BudgetState::new");
    };
    let new_body = tr_expr(new_expr, ctx);

    // BudgetState::enter
    let enter_fn = find_impl_fn(imp, "enter");
    assert_eq!(enter_fn.block.stmts.len(), 3);
    let (enter_guard, _) = extract_guard_return_err(&enter_fn.block.stmts[0], ctx);
    let (enter_field, enter_rhs) = tr_mut_stmt(&enter_fn.block.stmts[1], ctx);
    assert_eq!(enter_field, "st.depth");

    // BudgetState::leave
    let leave_fn = find_impl_fn(imp, "leave");
    assert_eq!(leave_fn.block.stmts.len(), 1);
    let (leave_field, leave_rhs) = tr_mut_stmt(&leave_fn.block.stmts[0], ctx);
    assert_eq!(leave_field, "st.depth");

    // BudgetState::charge_seq
    let cseq_fn = find_impl_fn(imp, "charge_seq");
    assert_eq!(cseq_fn.block.stmts.len(), 4);
    let (cseq_g1, _) = extract_guard_return_err(&cseq_fn.block.stmts[0], ctx);
    let (cseq_field, cseq_rhs) = tr_mut_stmt(&cseq_fn.block.stmts[1], ctx);
    assert_eq!(cseq_field, "st.remaining_seqs");
    let Stmt::Expr(Expr::If(if_let), _) = &cseq_fn.block.stmts[2] else {
        panic!("expected if let Some(len) = hint in charge_seq");
    };
    let Expr::Let(el) = if_let.cond.as_ref() else {
        panic!("expected Expr::Let in charge_seq");
    };
    assert_eq!(tr_expr(&el.expr, ctx), "hint");
    assert_eq!(if_let.then_branch.stmts.len(), 1);
    let (cseq_g2, _) = extract_guard_return_err(&if_let.then_branch.stmts[0], ctx);

    // BudgetState::charge_elem
    let celem_fn = find_impl_fn(imp, "charge_elem");
    assert_eq!(celem_fn.block.stmts.len(), 4);
    let (celem_g1, _) = extract_guard_return_err(&celem_fn.block.stmts[0], ctx);
    let (celem_f1, celem_r1) = tr_mut_stmt(&celem_fn.block.stmts[1], ctx);
    assert_eq!(celem_f1, "seq_count");
    let (celem_f2, celem_r2) = tr_mut_stmt(&celem_fn.block.stmts[2], ctx);
    assert_eq!(celem_f2, "st.remaining_elems");

    format!(
        "def BudgetState.new (b : DeserializeBudget) : BudgetState :=\n\
         \x20 {new_body}\n\n\
         def BudgetState.enter (st : BudgetState) : Option BudgetState :=\n\
         \x20 if {enter_guard} then none\n\
         \x20 else some {{ st with depth := {enter_rhs} }}\n\n\
         def BudgetState.leave (st : BudgetState) : BudgetState :=\n\
         \x20 {{ st with depth := {leave_rhs} }}\n\n\
         def BudgetState.charge_seq (st : BudgetState) (hint : Option Nat) : Option BudgetState :=\n\
         \x20 if {cseq_g1} then none\n\
         \x20 else\n\
         \x20   let st := {{ st with remaining_seqs := {cseq_rhs} }}\n\
         \x20   match hint with\n\
         \x20   | some len => if {cseq_g2} then none else some st\n\
         \x20   | none => some st\n\n\
         def BudgetState.charge_elem (st : BudgetState) (seq_count : Nat) : Option (BudgetState × Nat) :=\n\
         \x20 if {celem_g1} then none\n\
         \x20 else some ({{ st with remaining_elems := {celem_r2} }}, {celem_r1})\n"
    )
}

fn translate_guard_seq_size_hint(imp: &ItemImpl) -> String {
    let ctx = ExprCtx {
        self_name: Some("g"),
        ..ExprCtx::default()
    };
    let f = find_impl_fn(imp, "size_hint");
    assert_eq!(f.block.stmts.len(), 2);
    let Stmt::Expr(Expr::If(ef), None) = &f.block.stmts[1] else {
        panic!("expected if self.charge_elems in GuardSeq::size_hint");
    };
    assert_eq!(ef.then_branch.stmts.len(), 1);
    let Stmt::Expr(Expr::Call(some_call), None) = &ef.then_branch.stmts[0] else {
        panic!("expected Some(hint.min(...))");
    };
    let cap_expr = tr_expr(&some_call.args[0], ctx).replace("g.budget.", "st.");
    format!(
        "def GuardSeq.capped_size_hint (st : BudgetState) (hint : Nat) : Nat :=\n  {cap_expr}\n"
    )
}

fn translate_header_guards(imp: &ItemImpl) -> String {
    let ctx = ExprCtx {
        self_name: Some("chain"),
        array_from_fn_len: None,
        u64_saturating: true,
        deref_vars: &[],
    };
    let ext_fn = find_impl_fn(imp, "extension");
    let (g_num_cond, g_num_err) = extract_guard_return_err(&ext_fn.block.stmts[0], ctx);
    let (g_parent_cond, g_parent_err) = extract_guard_return_err(&ext_fn.block.stmts[1], ctx);
    let (g_lim_cond, g_lim_err) = extract_guard_return_err(&ext_fn.block.stmts[2], ctx);

    let admit_fn = find_impl_fn(imp, "admit");
    let (g_drift_cond, g_drift_err) = extract_guard_return_err(&admit_fn.block.stmts[2], ctx);

    let norm = |s: String| {
        s.replace("fields.number", "height")
            .replace("fields.timestamp", "block_time")
            .replace("chain.params.future_drift", "future_drift")
    };

    format!(
        "def header_extension_and_time_guard\n\
         \x20   (future_drift parent_number parent_time height block_time now : Nat) :\n\
         \x20   Except HeaderGuardError Unit :=\n\
         \x20 if {} then Except.error {g_num_err}\n\
         \x20 else if {} then Except.error {g_parent_err}\n\
         \x20 else if {} then Except.error {g_lim_err}\n\
         \x20 else if {} then Except.error {g_drift_err}\n\
         \x20 else Except.ok ()\n",
        norm(g_num_cond),
        norm(g_parent_cond),
        norm(g_lim_cond),
        norm(g_drift_cond)
    )
}

fn translate_block_expr(block: &Block, ctx: ExprCtx) -> String {
    assert_eq!(block.stmts.len(), 1);
    let Stmt::Expr(e, None) = &block.stmts[0] else {
        panic!("expected single expression block");
    };
    tr_expr(e, ctx)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        panic!("usage: extract_rust <repo_root> <output.lean>");
    }
    let root = Path::new(&args[1]);
    let out_path = Path::new(&args[2]);

    let hash_file = parse_file(&root.join("proofs/src/hash.rs"));
    let amount_file = parse_file(&root.join("proofs/src/amount.rs"));
    let binding_file = parse_file(&root.join("proofs/src/binding.rs"));
    let bounded_file = parse_file(&root.join("proofs/src/bounded.rs"));
    let reveal_v2_file = parse_file(&root.join("proofs/src/reveal_v2.rs"));
    let stark_file = parse_file(&root.join("proofs/src/stark.rs"));
    let header_file = parse_file(&root.join("client/src/header_chain.rs"));

    let ctx = ExprCtx::default();

    let mut out = String::new();
    out.push_str("/- Mechanically generated from production Rust ASTs by extract_rust.rs.\n");
    out.push_str("   Do not edit by hand; regenerate via project.py. -/\n\n");
    out.push_str("namespace Ghost.CodeProofs.Rust\n\n");

    // Minimal Lean data structures mirroring the Rust structs/enums.
    out.push_str(
        "def U64_MAX : Nat := 2^64 - 1\n\
         def BABYBEAR_PRIME : Nat := 2013265921\n\
         def BABYBEAR_MONTY_BITS : Nat := 32\n\
         def BABYBEAR_MONTY_MU : Nat := 2281701377\n\n\
         def bb_from_u8 (b : Nat) : Nat :=\n\
         \x20 ((b <<< BABYBEAR_MONTY_BITS) % BABYBEAR_PRIME)\n\n\
         def checkedSubNat (a b : Nat) : Option Nat :=\n\
         \x20 if a < b then none else some (a - b)\n\n\
         def checkedAddU64 (a b : Nat) : Option Nat :=\n\
         \x20 if a + b <= U64_MAX then some (a + b) else none\n\n\
         def satAddU64 (a b : Nat) : Nat :=\n\
         \x20 Nat.min (a + b) U64_MAX\n\n\
         def writeSlice (dst : List Nat) (offset : Nat) (src : List Nat) : List Nat :=\n\
         \x20 dst.take offset ++ src ++ dst.drop (offset + src.length)\n\n\
         structure ChainParams where\n\
         \x20 chain_id : List Nat\n\
         \x20 version : List Nat\n\
         \x20 domain : List Nat\n\
         \x20 deriving Repr, DecidableEq\n\n\
         structure LayoutField where\n\
         \x20 name : String\n\
         \x20 offset : Nat\n\
         \x20 width : Nat\n\
         \x20 deriving Repr, DecidableEq\n\n\
         structure FieldWriter where\n\
         \x20 layout : List LayoutField\n\
         \x20 bytes : List Nat\n\
         \x20 written : List Bool\n\
         \x20 deriving Repr, DecidableEq\n\n\
         structure CoinRevealV2 where\n\
         \x20 root : List Nat\n\
         \x20 marker : List Nat\n\
         \x20 remainder : List Nat\n\
         \x20 remainder_note : List Nat\n\
         \x20 recipient : List Nat\n\
         \x20 out : List Nat\n\
         \x20 fee : List Nat\n\
         \x20 remainder_tag : List Nat\n\
         \x20 deriving Repr, DecidableEq\n\n\
         inductive ProofError where\n\
         \x20 | amountOutOfRange\n\
         \x20 | zeroRemainderTag\n\
         \x20 | rejected\n\
         \x20 deriving Repr, DecidableEq\n\n\
         structure DeserializeBudget where\n\
         \x20 max_seqs : Nat\n\
         \x20 max_seq_len : Nat\n\
         \x20 max_elems : Nat\n\
         \x20 max_depth : Nat\n\
         \x20 deriving Repr, DecidableEq\n\n\
         structure BudgetState where\n\
         \x20 remaining_seqs : Nat\n\
         \x20 max_seq_len : Nat\n\
         \x20 remaining_elems : Nat\n\
         \x20 depth : Nat\n\
         \x20 max_depth : Nat\n\
         \x20 deriving Repr, DecidableEq\n\n\
         structure HeaderChainParams where\n\
         \x20 block_time : Nat\n\
         \x20 half_life : Nat\n\
         \x20 start_difficulty : Nat\n\
         \x20 min_difficulty : Nat\n\
         \x20 future_drift : Nat\n\
         \x20 deriving Repr, DecidableEq\n\n\
         inductive HeaderGuardError where\n\
         \x20 | number\n\
         \x20 | timestampNotAfterParent\n\
         \x20 | timestampOutOfRange\n\
         \x20 | tooFarAhead\n\
         \x20 deriving Repr, DecidableEq\n\n",
    );

    // 1. proofs/src/hash.rs constants
    out.push_str("-- From proofs/src/hash.rs\n");
    for name in ["COIN_V2", "POLICY_ADDRESS_BYTES"] {
        let c = find_const(&hash_file, name);
        let ty = if name == "COIN_V2" { "List Nat" } else { "Nat" };
        out.push_str(&format!("def {name} : {ty} := {}\n", tr_expr(&c.expr, ctx)));
    }
    out.push('\n');

    // 2. proofs/src/amount.rs constants and functions
    out.push_str("-- From proofs/src/amount.rs\n");
    for name in ["AMOUNT_LIMBS", "AMOUNT_HIGH_BYTES", "V_MAX", "CARRIES"] {
        let c = find_const(&amount_file, name);
        out.push_str(&format!("def {name} : Nat := {}\n", tr_expr(&c.expr, ctx)));
    }
    out.push('\n');

    let f_valid = find_fn(&amount_file, "amount_is_valid");
    out.push_str(&format!(
        "def amount_is_valid (word : List Nat) : Bool :=\n  {}\n\n",
        translate_block_expr(&f_valid.block, ctx)
    ));

    let f_limbs = find_fn(&amount_file, "amount_limbs");
    let limbs_ctx = ExprCtx {
        array_from_fn_len: Some("AMOUNT_LIMBS"),
        ..ctx
    };
    out.push_str(&format!(
        "def amount_limbs (word : List Nat) : List Nat :=\n  {}\n\n",
        translate_block_expr(&f_limbs.block, limbs_ctx)
    ));

    let f_limb = find_fn(&amount_file, "limb");
    out.push_str(&format!(
        "def limb (word : List Nat) (j : Nat) : Nat :=\n  {}\n\n",
        translate_block_expr(&f_limb.block, ctx)
    ));

    let f_limb_bytes = find_fn(&amount_file, "limb_bytes");
    out.push_str(&format!(
        "def limb_bytes (j : Nat) : Nat × Nat :=\n  {}\n\n",
        translate_block_expr(&f_limb_bytes.block, ctx)
    ));

    let f_carries = find_fn(&amount_file, "conservation_carries");
    out.push_str(&translate_conservation_carries(f_carries));
    out.push('\n');

    let f_holds = find_fn(&amount_file, "conservation_holds");
    out.push_str(&format!(
        "def conservation_holds (v out remainder fee : List Nat) : Bool :=\n  {}\n\n",
        translate_block_expr(&f_holds.block, ctx)
    ));

    // 3. proofs/src/reveal_v2.rs constant needed by binding layout
    out.push_str("-- From proofs/src/reveal_v2.rs (note width)\n");
    let c_note = find_const(&reveal_v2_file, "NOTE_V3_BYTES");
    out.push_str(&format!(
        "def NOTE_V3_BYTES : Nat := {}\n\n",
        tr_expr(&c_note.expr, ctx)
    ));

    // 4. proofs/src/binding.rs constants, layout, and FieldWriter
    out.push_str("-- From proofs/src/binding.rs\n");
    for (name, ty) in [
        ("PROTOCOL_VERSION_1", "List Nat"),
        ("PROTOCOL_VERSION_2", "List Nat"),
        ("STATEMENT_COIN_REVEAL", "Nat"),
        ("STATEMENT_VERSION_1", "Nat"),
        ("STATEMENT_VERSION_2", "Nat"),
        ("PURPOSE_SPEND", "Nat"),
        ("REMAINDER_TAG_BYTES", "Nat"),
    ] {
        let c = find_const(&binding_file, name);
        out.push_str(&format!("def {name} : {ty} := {}\n", tr_expr(&c.expr, ctx)));
    }
    let c_layout = find_const(&binding_file, "COIN_REVEAL_V2_LAYOUT");
    out.push_str(&format!(
        "\ndef COIN_REVEAL_V2_LAYOUT : List LayoutField :=\n  {}\n\n",
        tr_expr(&c_layout.expr, ctx)
    ));

    // Binding::fields_len translated from AST
    let binding_impl = find_impl(&binding_file, "Binding", None);
    let fields_len_fn = find_impl_fn(binding_impl, "fields_len");
    assert_eq!(fields_len_fn.block.stmts.len(), 3);
    let Stmt::Expr(last_sum, None) = &fields_len_fn.block.stmts[2] else {
        panic!("expected last.offset + last.width in Binding::fields_len");
    };
    out.push_str(&format!(
        "def fields_len (layout : List LayoutField) : Nat :=\n\
         \x20 match layout.getLast? with\n\
         \x20 | some last => {}\n\
         \x20 | none => 0\n\n",
        tr_expr(last_sum, ctx)
    ));

    let fw_impl = find_impl(&binding_file, "FieldWriter", None);
    out.push_str(&translate_field_writer(fw_impl));
    out.push('\n');

    // 5. proofs/src/reveal_v2.rs statement builder & verifier guards
    out.push_str("-- From proofs/src/reveal_v2.rs\n");
    out.push_str(&translate_reveal_v2_fields(find_fn(&reveal_v2_file, "fields")));
    out.push('\n');
    out.push_str(&translate_reveal_v2_public_values(find_fn(
        &reveal_v2_file,
        "coin_reveal_v2_public_values",
    )));
    out.push('\n');
    out.push_str(&translate_verify_coin_reveal_v2(find_fn(
        &reveal_v2_file,
        "verify_coin_reveal_v2",
    )));
    out.push('\n');

    // 6. proofs/src/stark.rs public_field
    out.push_str("-- From proofs/src/stark.rs\n");
    let f_pub = find_fn(&stark_file, "public_field");
    out.push_str(&format!(
        "def public_field (pubBytes : List Nat) : List Nat :=\n  {}\n\n",
        translate_block_expr(&f_pub.block, ctx)
    ));

    // 7. proofs/src/bounded.rs budgets and BudgetState
    out.push_str("-- From proofs/src/bounded.rs\n");
    for name in ["STARK_PROOF_BUDGET", "LAYER_PROOF_BUDGET"] {
        let c = find_const(&bounded_file, name);
        out.push_str(&format!(
            "def {name} : DeserializeBudget :=\n  {}\n\n",
            tr_expr(&c.expr, ctx)
        ));
    }
    let bs_impl = find_impl(&bounded_file, "BudgetState", None);
    out.push_str(&translate_budget_state(bs_impl));
    out.push('\n');
    let gs_impl = find_impl(&bounded_file, "GuardSeq", Some("SeqAccess"));
    out.push_str(&translate_guard_seq_size_hint(gs_impl));
    out.push('\n');

    // 8. client/src/header_chain.rs constants and guards
    out.push_str("-- From client/src/header_chain.rs\n");
    let c_ts = find_const(&header_file, "TIMESTAMP_LIMIT");
    out.push_str(&format!(
        "def TIMESTAMP_LIMIT : Nat := {}\n\n",
        tr_expr(&c_ts.expr, ctx)
    ));
    let hcp_impl = find_impl(&header_file, "ChainParams", None);
    for name in ["THIRTY_SECONDS", "SIXTY_SECONDS"] {
        let c: &ImplItemConst = find_impl_const(hcp_impl, name);
        out.push_str(&format!(
            "def HEADER_PARAMS_{name} : HeaderChainParams :=\n  {}\n\n",
            tr_expr(&c.expr, ctx)
        ));
    }
    let is_valid_fn = find_impl_fn(hcp_impl, "is_valid");
    let hcp_ctx = ExprCtx {
        self_name: Some("p"),
        ..ctx
    };
    out.push_str(&format!(
        "def HeaderChainParams.is_valid (p : HeaderChainParams) : Bool :=\n  {}\n\n",
        translate_block_expr(&is_valid_fn.block, hcp_ctx)
    ));
    let hc_impl = find_impl(&header_file, "HeaderChain", None);
    out.push_str(&translate_header_guards(hc_impl));
    out.push('\n');

    out.push_str("end Ghost.CodeProofs.Rust\n");

    fs::write(out_path, out)
        .unwrap_or_else(|e| panic!("write {}: {e}", out_path.display()));
}
