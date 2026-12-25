"""Kernel checks for BabyBear ext-8 algebra, DEEP/FRI lemmas and STARK security gates."""

from pathlib import Path
import re
import runpy
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]

MODULES = (
    "StarkParams BabyBearField BabyBearExt8 PolyDeep FriFold SecurityGate BundleBudget"
).split()

REQUIRED = {
    *("Ghost.StarkMath." + t for t in (
        "p_eq twoAdicity p_prime fermat_little zeroProduct"
    ).split()),
    *("Ghost.StarkMath.BB." + t for t in (
        "add_comm add_assoc add_neg_cancel mul_comm mul_assoc left_distrib mul_one "
        "mul_inv_cancel mul_eq_zero byte_lt_p embedByte_inj ofNat_byte_inj "
        "montyR_mul_inv montyMu_spec monty_roundtrip monty_mul_compat "
        "w_non_residue neg_w_non_residue twoAdicGen_order sbox7_bijective"
    ).split()),
    *("Ghost.StarkMath.EF8." + t for t in (
        "add_comm add_assoc add_neg_cancel mul_comm mul_assoc left_distrib right_distrib "
        "mul_one mul_eq_mulDirect embedBase_add embedBase_mul embedBase_inj "
        "norm_ne_zero mul_inv_cancel mul_eq_zero challengeSpace_gt_2_247 challengeSpace_lt_2_248"
    ).split()),
    *("Ghost.StarkMath.Poly." + t for t in (
        "eval_polyAdd eval_polySub eval_scale eval_polyMul eval_of_polyEq "
        "divLinear_length divLinear_degLt poly_remainder deep_quotient_iff "
        "deep_quotient_deg_iff deep_quotient_unique deep_quotient_eval deep_quotient_eval_div"
    ).split()),
    *("Ghost.StarkMath.Fri." + t for t in (
        "eval_even_odd eval_neg_even_odd fold_identity fold_identity_div "
        "fold_length fold_length_le fold_degLt foldRounds_length_le foldRounds_degLt "
        "eval_const_of_degLt_one foldRounds_constant shipped_fri_arity2_constant"
    ).split()),
    *("Ghost.StarkMath.Security." + t for t in (
        "shipped_standalone_classical_bits shipped_standalone_quantum_bits "
        "shipped_standalone_crate_quantum_bits shipped_standalone_pow_bounds "
        "shipped_standalone_bciks16 shipped_standalone_passes_gate salt5_exceeds_128_bits "
        "zk_min_height_fits historical_v1_passes_conjectured_floor "
        "historical_v1_fails_proven_classical historical_v1_fails_proven_quantum "
        "historical_v1_fails_pow_bounds historical_v1_fails_gate half_grinding_strictly_weaker "
        "short_grinding_half_vs_full scale_wide_johnson_and_bciks16 "
        "scale_shrink_johnson_and_bciks16 standaloneGateOk_sound"
    ).split()),
    *("Ghost.StarkMath.Bundle." + t for t in (
        "keccak256_collision_bits_eq keccak256_bundle_exceeds_target "
        "keccak256_multi_proof_exceeds_target poseidon2_sponge_partition "
        "poseidon2_digest9_space_bounds poseidon2_digest9_classical_collision "
        "poseidon2_digest9_quantum_hash poseidon2_digest8_below_124 "
        "poseidon2_digest9_headroom union_shift_lower union_shift_upper "
        "max_bundle_proof_count max_bundle_log_bounds stage2_bundle_proof_count "
        "stage2_bundle_log_bounds max_bundle_capped_139_fails "
        "max_bundle_numerical_classical_ok max_bundle_numerical_quantum_ok "
        "max_bundle_crate_quantum_fails stage2_bundle_numerical_ok "
        "wholeBundleProven_iff openObligationCount_zero_iff "
        "current_open_obligations_eq_five current_bundle_numerical_pass "
        "current_bundle_not_proven open_obligation_blocks_proven"
    ).split()),
}

FORBIDDEN_PATTERNS = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit tactic"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"(?m)^\s*axiom\b"), "custom axiom"),
    (re.compile(r"(?m)^\s*set_option\b"), "set_option override"),
]


def strip_lean_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def check_source_hygiene(name, text):
    code = strip_lean_comments(text)
    for pat, label in FORBIDDEN_PATTERNS:
        require(pat.search(code) is None, f"{name}.lean contains forbidden {label}")


def run_negative_controls(work):
    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)

    cases = [
        ("OldV1Gate.lean",
         "import SecurityGate\nopen Ghost.StarkMath Ghost.StarkMath.Security\n"
         "example : standaloneGateOk historicalV1 = true := by decide\n",
         "historical 43-query blowup-2^3 configuration passing the standalone 128/64 gate"),
        ("OldV1Classical.lean",
         "import SecurityGate\nopen Ghost.StarkMath Ghost.StarkMath.Security\n"
         "example : classicalJohnsonQBits historicalV1Fri ≥ 4 * TARGET_PROVEN_BITS := by decide\n",
         "historical 43-query blowup-2^3 claiming at least 128 proven classical bits"),
        ("OldV1Quantum.lean",
         "import SecurityGate\nopen Ghost.StarkMath Ghost.StarkMath.Security\n"
         "example : quantumJohnsonQBits historicalV1Fri ≥ 4 * TARGET_QUANTUM_BITS := by decide\n",
         "historical 43-query blowup-2^3 claiming at least 64 proven quantum bits"),
        ("FullGrindingCheat.lean",
         "import SecurityGate\nopen Ghost.StarkMath Ghost.StarkMath.Security\n"
         "example : standaloneGateOk shortGrindStandalone = true := by decide\n",
         "61-query 10-bit-grinding config passing via full grinding instead of half grinding"),
        ("OverGrinding.lean",
         "import SecurityGate\nopen Ghost.StarkMath Ghost.StarkMath.Security\n"
         "example : standaloneGateOk { shippedStandalone with fri := "
         "{ shippedStandaloneFri with queryPowBits := 17 } } = true := by decide\n",
         "exceeding MAX_GRINDING_BITS (17 bits of query grinding)"),
        ("NoZk.lean",
         "import SecurityGate\nopen Ghost.StarkMath Ghost.StarkMath.Security\n"
         "example : standaloneGateOk { shippedStandalone with zeroKnowledge := false } = true := by decide\n",
         "disabling zero-knowledge mode in the standalone gate"),
        ("KeccakBundleCap.lean",
         "import BundleBudget\nopen Ghost.StarkMath Ghost.StarkMath.Bundle\n"
         "example : QNonneg.le (QNonneg.add (QNonneg.pow2Inv 128) (QNonneg.pow2Inv 200)) "
         "(QNonneg.pow2Inv 128) := by decide\n",
         "256-bit Keccak digest claiming >= 128 classical bits with positive query error"),
        ("Digest8Collision.lean",
         "import BundleBudget\nopen Ghost.StarkMath\n"
         "example : BABYBEAR_ORDER ^ 8 ≥ (2 ^ 128) ^ 2 := by decide\n",
         "8-element BabyBear Poseidon2 digest claiming 128-bit classical collision resistance"),
        ("Capped139Bundle.lean",
         "import BundleBudget\nopen Ghost.StarkMath Ghost.StarkMath.Bundle\n"
         "example : QNonneg.le (QNonneg.scaleNat MAX_BUNDLE_TOTAL_PROOFS "
         "(QNonneg.pow2Inv SCALE_COLLISION_RESISTANCE_BITS)) "
         "(QNonneg.pow2Inv TARGET_PROVEN_BITS) := by decide\n",
         "3,612-proof bundle capped at 139 bits per proof claiming >= 128 classical bits"),
        ("CrateQuantumBundle.lean",
         "import BundleBudget\nopen Ghost.StarkMath Ghost.StarkMath.Bundle\n"
         "example : scaledBundleSum MAX_BUNDLE_LEAVES 75 MAX_BUNDLE_BATCHES 75 "
         "MAX_BUNDLE_ROOTS 75 MAX_BUNDLE_SHRINKS 73 92 92 ≤ 2 ^ (92 - TARGET_QUANTUM_BITS) := by decide\n",
         "double-halved crate quantum convention claiming >= 64 bits over 3,612 proofs"),
        ("CurrentBundleProven.lean",
         "import BundleBudget\nopen Ghost.StarkMath Ghost.StarkMath.Bundle\n"
         "example : wholeBundleProven currentBundleGate = true := by decide\n",
         "claiming today's recursive bundle is proven while all 5 obligations remain open"),
        ("OneOpenObligation.lean",
         "import BundleBudget\nopen Ghost.StarkMath Ghost.StarkMath.Bundle\n"
         "example : wholeBundleProven ⟨true, true, ⟨true, true, true, true, false⟩⟩ = true := by decide\n",
         "claiming a recursive bundle is proven with 1 obligation still open"),
        ("BadDeepQuotient.lean",
         "import PolyDeep\nopen Ghost.StarkMath Ghost.StarkMath.Poly\n"
         "example : let f : Poly BB := [3, 5, 7]; let z : BB := 11; let y : BB := eval f z + 1; "
         "coeff (polySub f [y]) 0 = coeff (polyMul (linearFactor z) (divLinear f z)) 0 := by decide\n",
         "a bad DEEP quotient identity for a wrong evaluation y != f(z)"),
        ("FriOverDegree.lean",
         "import FriFold\nopen Ghost.StarkMath Ghost.StarkMath.Fri\n"
         "example : (fold ([1, 2, 3] : Poly BB) (7 : BB)).length ≤ 1 := by decide\n",
         "arity-2 FRI folding claiming deg < 1 when input degree exceeds 2 * 1"),
        ("BadMontyInv.lean",
         "import BabyBearField\nopen Ghost.StarkMath\n"
         "example : BB.montyR * BB.ofNat (BABYBEAR_MONTY_R_INV + 1) = 1 := by decide\n",
         "an incorrect BabyBear Montgomery inverse constant"),
        ("WrongExtW.lean",
         "import BabyBearExt8\nopen Ghost.StarkMath\n"
         "example : let x : EF8 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩; let x2 := x * x; let x4 := x2 * x2; "
         "x4 * x4 = EF8.embedBase (BB.ofNat 10) := by decide\n",
         "wrong binomial extension non-residue X^8 = 10 instead of W = 11"),
    ]

    for filename, code, reason in cases:
        (bad / filename).write_text(code)
        bridge["must_reject"](bad, filename, reason)
    return len(cases)


def main(work):
    params = work / "StarkParams.lean"
    require(params.is_file(), "Missing extracted StarkParams.lean (run project.py first)")
    require(params.read_bytes() == (HERE / "StarkParams.lean").read_bytes(),
            "Extracted StarkParams.lean differs from the checked source")

    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name}.lean differs from the checked source")
        check_source_hygiene(name, source.read_text())
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))

    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    neg_count = run_negative_controls(work)
    print(f"Checked {len(seen)} STARK math and security-gate theorems and {neg_count} negative controls.")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        main(Path(sys.argv[1]).resolve())
    else:
        proj = runpy.run_path(str(HERE / "project.py"))
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            proj["project"](work)
            main(work)
