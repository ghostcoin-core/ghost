"""Kernel verification, axiom checks, and negative/mutation controls for codeproofs.

Usage:
    python3 -B check.py <work_dir>
"""

from pathlib import Path
import re
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
LEAN = bridge["LEAN"]
require = bridge["require"]
run = bridge["run"]
check_axioms = bridge["check_axioms"]
must_reject = bridge["must_reject"]

MODULES = (
    "ExtractedRust",
    "RustBuilderProofs",
    "EvaluatorBridge",
    "ExtractedGo",
    "GoCoreProofs",
    "ObservedCases",
    "DifferentialProofs",
)

REQUIRED = {
    *("Ghost.CodeProofs.Rust." + name for name in (
        "amount_is_valid_iff",
        "amount_rejects_nonzero_high_byte",
        "verify_rejects_invalid_out",
        "verify_rejects_invalid_fee",
        "verify_rejects_zero_remainder_tag",
        "limb_eq_bytes",
        "limb_bytes_range",
        "conservation_carries_implies_equation",
        "coin_reveal_v2_layout_contiguous",
        "expected_component_lengths",
        "coin_reveal_v2_fields_exact",
        "coin_reveal_v2_public_values_exact",
        "coin_reveal_v2_fields_injective",
        "babybear_monty_mu_identity",
        "bb_from_u8_lt_prime",
        "monty_round_trip",
        "public_field_canonical_round_trip",
        "shipped_budgets_valid",
        "budget_enter_rejects_at_max",
        "budget_enter_no_overflow",
        "budget_leave_safe",
        "budget_charge_seq_rejects_excess",
        "budget_charge_seq_safe",
        "budget_charge_elem_rejects_excess",
        "budget_charge_elem_safe",
        "guard_seq_size_hint_bounded",
        "budget_trace_safety",
        "header_params_valid",
        "rust_header_guard_iff",
    )),
    *("Ghost.CodeProofs.Evaluator." + name for name in (
        "p_prime_divisors",
        "p_zero_product",
        "BB.exists_inv",
        "EF8.mul_comm",
        "EF8.mul_assoc",
        "EF8.left_distrib",
        "EF8.right_distrib",
        "EF8.embed_mul_embed",
        "EF8.embed_inj",
        "EF8.mulFast_eq_mul",
        "adjusted_weight_identity",
        "periodic_adjusted_branch_agrees",
        "periodic_zero_branch_agrees",
        "periodic_ondomain_branch",
        "periodic_fold_domain_law",
        "folder_eq_symbolic_horner",
        "satisfies_implies_folder_zero",
        "hornerBase_eq_zero_of_roots",
        "trace_satisfies_iff_folder_vanishes",
        "domain_satisfies_iff_folder_vanishes",
        "ood_quotient_check_iff",
        "public_values_forwarded_in_order",
        "folder_swap_difference",
    )),
    *("Ghost.CodeProofs.Go." + name for name in (
        "go_BlockReward_loop_eq_hornerRec",
        "go_BlockReward_formula",
        "go_BlockReward_zero",
        "go_BlockReward_tail_floor",
        "go_BlockReward_one",
        "go_BlockReward_tail_after_six",
        "go_BlockReward_monotone",
        "go_BlockReward_upper_bound",
        "go_CheckTimestamp_iff",
        "go_CheckTimestamp_strict_monotone",
        "go_CheckTimestamp_future_ceiling",
        "go_CheckTimestamp_rejects_equal_parent",
        "go_CheckTimestamp_rejects_overflow",
        "timestamp_guard_rust_go_equiv",
        "go_CoverGas_conservation",
        "go_CoverGas_refuses_short_fee",
        "go_CoverGas_refuses_negative_beta",
        "go_WindowFeeGas_conservation",
        "go_WindowFeeGas_self_cover",
        "go_WindowStart_bounds",
        "go_DecodeRevealDispatch_iff",
        "readAmount_rust_go_equiv",
        "go_EscrowSlot_Balanced_iff",
        "go_OpenEscrowSlot_valid",
        "go_OpenEscrowSlot_rejects_out_of_range",
        "go_EscrowSlot_take_exact",
        "go_EscrowSlot_take_rejects_underflow",
        "go_PayEscrowSlot_preserves",
        "go_RecommitEscrowSlot_preserves",
        "go_DebitEscrowSlot_preserves",
        "go_CloseEscrowSlot_preserves",
        "go_EscrowSlot_closed_immutable",
        "go_EscrowSlot_trace_invariant",
    )),
    *("Ghost.CodeProofs.Differential." + name for name in (
        "diff_rust_amount_valid",
        "diff_rust_limbs",
        "diff_rust_carries",
        "diff_rust_reveal_v2_public_values",
        "diff_rust_bb_from_u8",
        "diff_rust_bounded_guards",
        "diff_plonky3_ef8_mul",
        "diff_plonky3_interp_inverses_valid",
        "diff_plonky3_periodic_three_branches",
        "diff_plonky3_verifier_folder",
        "diff_go_block_reward",
        "diff_go_check_timestamp",
        "diff_go_window_start",
        "diff_go_window_fee_gas",
        "diff_go_cover_gas",
        "diff_go_decode_reveal",
        "diff_go_read_amount",
        "diff_go_escrow_transitions",
    )),
}

FORBIDDEN_TOKEN_RE = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")


def strip_lean_comments(text, *, mask_strings=False):
    out = []
    i = 0
    n = len(text)
    depth = 0
    quoted = False
    while i < n:
        if quoted:
            if text[i] == '"':
                quoted = False
            out.append(" " if mask_strings and quoted and text[i] != "\n" else text[i])
            if text[i] == "\\" and i + 1 < n:
                i += 1
                out.append(" " if mask_strings and text[i] != "\n" else text[i])
            i += 1
        elif depth == 0 and text[i] == '"':
            quoted = True
            out.append(text[i])
            i += 1
        elif depth == 0 and text[i : i + 2] == "--":
            j = text.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif text[i : i + 2] == "/-":
            out.append(" ")
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 or text[i] == "\n":
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def check_no_forbidden_tokens(path):
    stripped = strip_lean_comments(path.read_text(encoding="utf-8"), mask_strings=True)
    for line_no, line in enumerate(stripped.splitlines(), 1):
        # Allow Lean's `#print axioms ...` diagnostic commands only.
        if line.lstrip().startswith("#print axioms "):
            continue
        m = FORBIDDEN_TOKEN_RE.search(line)
        if m is not None:
            require(False, f"Forbidden token {m.group(0)!r} in {path.name}:{line_no}")


def run_mutated_module(work, subdir, mod_name, target, replacement, check_name, check_code, reason):
    bad = work / subdir
    if bad.exists():
        shutil.rmtree(bad)
    bad.mkdir()
    src = (work / f"{mod_name}.lean").read_text(encoding="utf-8")
    require(src.count(target) == 1, f"Mutation anchor {target!r} not uniquely found in {mod_name}.lean")
    (bad / f"{mod_name}.lean").write_text(src.replace(target, replacement, 1), encoding="utf-8")
    run([*LEAN, "-o", f"{mod_name}.olean", f"{mod_name}.lean"], bad, LEAN_PATH=str(bad))
    (bad / check_name).write_text(check_code, encoding="utf-8")
    must_reject(bad, check_name, reason)


def run_negative_controls(work):
    # --- Part A: Source mutations of AST-extracted Rust & Go modules ---

    run_mutated_module(
        work,
        "mut-rust-offset",
        "ExtractedRust",
        '{ name := "out", offset := 163, width := 32 }',
        '{ name := "out", offset := 164, width := 32 }',
        "BadOffset.lean",
        "import ExtractedRust\nopen Ghost.CodeProofs.Rust\n"
        "example : (COIN_REVEAL_V2_LAYOUT.foldl (fun (acc, ok) s => (s.offset + s.width, ok && (s.offset == acc))) (0, true)) = (623, true) := by decide\n",
        "a mutated Rust byte offset in COIN_REVEAL_V2_LAYOUT",
    )

    run_mutated_module(
        work,
        "mut-rust-amount",
        "ExtractedRust",
        "def AMOUNT_HIGH_BYTES : Nat := 20",
        "def AMOUNT_HIGH_BYTES : Nat := 19",
        "DropHighByte.lean",
        "import ExtractedRust\nopen Ghost.CodeProofs.Rust\n"
        "example : amount_is_valid ((List.range 32).map fun i => if i == 19 then 1 else 0) = false := by decide\n",
        "dropping high-byte byte 19 from ExtractedRust.amount_is_valid",
    )

    run_mutated_module(
        work,
        "mut-rust-monty",
        "ExtractedRust",
        "def BABYBEAR_MONTY_BITS : Nat := 32",
        "def BABYBEAR_MONTY_BITS : Nat := 31",
        "BadMonty.lean",
        "import ExtractedRust\nopen Ghost.CodeProofs.Rust\n"
        "example : bb_from_u8 1 = 268435454 := by decide\n",
        "corrupting BabyBear Montgomery conversion in ExtractedRust",
    )

    run_mutated_module(
        work,
        "mut-go-fee",
        "ExtractedGo",
        "if (overflow || (burn > f.total)) then Except.error FeeError.revealCover",
        "if (overflow || (burn > f.total + 100)) then Except.error FeeError.revealCover",
        "BadFeeBurn.lean",
        "import ExtractedGo\nopen Ghost.CodeProofs.Go\n"
        "example : (match go_CoverGas { price := 10, basePart := 100, burn := 100, tip := 0, total := 99 } 10 10 with | .error .revealCover => true | _ => false) = true := by decide\n",
        "relaxing the Go fee-cover burn ceiling in ExtractedGo",
    )

    run_mutated_module(
        work,
        "mut-go-tail",
        "ExtractedGo",
        "if (decayed > p.tailReward) then decayed\n    else p.tailReward",
        "if (decayed > p.tailReward) then decayed\n    else 0",
        "BadTailFloor.lean",
        "import ExtractedGo\nopen Ghost.CodeProofs.Go\n"
        "example : Launch30s.tailReward ≤ go_BlockReward Launch30s (1 + 6 * 2102400) := by decide\n",
        "dropping the Go tail reward floor in ExtractedGo",
    )

    run_mutated_module(
        work,
        "mut-go-escrow",
        "ExtractedGo",
        "if (amount < minVal) || (amount > s.remaining) then Except.error EscrowError.amount",
        "if (amount < minVal) || (amount > s.remaining + 1) then Except.error EscrowError.amount",
        "BadEscrowUnderflow.lean",
        "import ExtractedGo\nopen Ghost.CodeProofs.Go\n"
        "def s0 : GoEscrowSlot := { openFlag := true, actionNonce := 0, remaining := 100, out := 100, paid := 0, recommitted := 0, actionDebits := 0, forfeited := 0 }\n"
        "example : (match go_PayEscrowSlot s0 101 with | .error .amount => true | _ => false) = true := by decide\n",
        "permitting a 1-unit escrow underflow in ExtractedGo",
    )

    # --- Part B: Direct negative controls on verified modules ---
    bad = work / "negative"
    if bad.exists():
        shutil.rmtree(bad)
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)

    cases = [
        (
            "RustHighByteAccepted.lean",
            "import RustBuilderProofs\nopen Ghost.CodeProofs.Rust\n"
            "example : amount_is_valid ((List.range 32).map fun i => if i == 19 then 7 else 0) = true := by decide\n",
            "accepting a nonzero high byte at index 19 in Rust amount_is_valid",
        ),
        (
            "RustWrongMontyRoundTrip.lean",
            "import RustBuilderProofs\nopen Ghost.CodeProofs.Rust\n"
            "example : montyReduce (bb_from_u8 17) = 18 := by decide\n",
            "an incorrect BabyBear Montgomery round-trip value",
        ),
        (
            "RustBoundedOverSeqLen.lean",
            "import RustBuilderProofs\nopen Ghost.CodeProofs.Rust\n"
            "example : (BudgetState.charge_seq (BudgetState.new STARK_PROOF_BUDGET) (some 16385)).isSome = true := by decide\n",
            "accepting a sequence length above STARK_PROOF_BUDGET.max_seq_len",
        ),
        (
            "RustBoundedOverDepth.lean",
            "import RustBuilderProofs\nopen Ghost.CodeProofs.Rust\n"
            "example : (BudgetState.enter { BudgetState.new STARK_PROOF_BUDGET with depth := 24 }).isSome = true := by decide\n",
            "entering nesting depth beyond STARK_PROOF_BUDGET.max_depth",
        ),
        (
            "EvaluatorWrongFoldOrder.lean",
            "import EvaluatorBridge\nopen Ghost.CodeProofs.Evaluator\n"
            "def c0 : GatedConstraint := { sel := .constF 1, expr := .constF 3 }\n"
            "def c1 : GatedConstraint := { sel := .constF 1, expr := .constF 7 }\n"
            "def env0 : OodEnv := { localRow := fun _ => 0, nextRow := fun _ => 0, periodicVals := fun _ => 0, publicVals := fun _ => 0, isFirstRow := 0, isLastRow := 0, isTransition := 0 }\n"
            "example : (runVerifierFolder env0 (EF8.embed (BB.ofNat 5)) [c0, c1]).c 0 = (runVerifierFolder env0 (EF8.embed (BB.ofNat 5)) [c1, c0]).c 0 := by decide\n",
            "swapping constraint folding order in EvaluatorBridge",
        ),
        (
            "EvaluatorMissingZeroBranch.lean",
            "import DifferentialProofs\nopen Ghost.CodeProofs.Evaluator Ghost.CodeProofs.Observed\n"
            "def efL (xs : List Nat) : EF8 := ⟨fun i => BB.ofNat (xs.getD i.val 0)⟩\n"
            "def items0 : List (BB × BB × EF8) := (obsInterpDiffs.zip [BB.ofNat 11, BB.ofNat 23, BB.ofNat 37, BB.ofNat 53]).map fun ((xi, d), v) => (BB.ofNat xi, v, efL d)\n"
            "example : (adjustedBarycentricInterp 0 4 (BB.ofNat obsInterpShift) (efL obsInterpInvNGN) 0 items0).c 0 = BB.ofNat 31 := by decide\n",
            "omitting the z = 0 mean branch in periodic coset interpolation",
        ),
        (
            "EvaluatorWrongPublicIdx.lean",
            "import EvaluatorBridge\nopen Ghost.CodeProofs.Evaluator\n"
            "def envP : OodEnv := { localRow := fun _ => 0, nextRow := fun _ => 0, periodicVals := fun _ => 0, publicVals := fun i => [BB.ofNat 101, BB.ofNat 202].getD i 0, isFirstRow := 0, isLastRow := 0, isTransition := 0 }\n"
            "example : (evalSym envP (.publicVal 0)).c 0 = BB.ofNat 202 := by decide\n",
            "misrouting public value index 0 to index 1 in EvaluatorBridge",
        ),
        (
            "GoTimestampEqualParent.lean",
            "import GoCoreProofs\nopen Ghost.CodeProofs.Go\n"
            "example : go_CheckTimestamp Launch30s 100 100 100 = .ok := by decide\n",
            "accepting a Go block timestamp equal to its parent",
        ),
        (
            "GoTimestampTooFarAhead.lean",
            "import GoCoreProofs\nopen Ghost.CodeProofs.Go\n"
            "example : go_CheckTimestamp Launch30s 100 131 100 = .ok := by decide\n",
            "accepting a Go block timestamp past now + futureDrift",
        ),
        (
            "GoDecodeZeroTag.lean",
            "import GoCoreProofs\nopen Ghost.CodeProofs.Go\n"
            "example : (match go_DecodeRevealDispatch 80 EnvelopeSize 2 true with | .ok (2, _) => true | _ => false) = true := by decide\n",
            "accepting a v2 reveal with a zero remainder tag in Go",
        ),
        (
            "GoClosedEscrowPay.lean",
            "import GoCoreProofs\nopen Ghost.CodeProofs.Go\n"
            "def sClosed : GoEscrowSlot := { openFlag := false, actionNonce := 0, remaining := 100, out := 100, paid := 0, recommitted := 0, actionDebits := 0, forfeited := 0 }\n"
            "example : (match go_PayEscrowSlot sClosed 10 with | .ok _ => true | _ => false) = true := by decide\n",
            "mutating a closed Go escrow slot",
        ),
    ]

    for fname, code, reason in cases:
        (bad / fname).write_text(code, encoding="utf-8")
        must_reject(bad, fname, reason)

    return 6 + len(cases)


def main(work):
    work.mkdir(parents=True, exist_ok=True)
    seen = set()
    for name in MODULES:
        source = HERE / f"{name}.lean"
        require(source.is_file(), f"Missing Lean module: {source.name}")
        check_no_forbidden_tokens(source)
        path = work / source.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name}.lean disagrees with checked-in source")
        print(f"Checking {name}", flush=True)
        output = run([*LEAN, "-o", f"{name}.olean", path.name], work, LEAN_PATH=str(work))
        seen.update(check_axioms(re.sub(r",\n\s+", ", ", output), name))

    require(REQUIRED == seen, f"Changed kernel theorem set: {sorted(REQUIRED ^ seen)}")
    neg_count = run_negative_controls(work)
    print(
        f"Verified {len(seen)} theorems across {len(MODULES)} modules (standard axioms only) "
        f"and {neg_count} negative/mutation controls.",
        flush=True,
    )


if __name__ == "__main__":
    require(len(sys.argv) == 2, "Usage: check.py <work_dir>")
    main(Path(sys.argv[1]).resolve())
