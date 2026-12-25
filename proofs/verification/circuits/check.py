"""End-to-end verifier for the full-circuit symbolic AIR export and Lean soundness/completeness proofs."""

import importlib.util
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def _load_openings_helpers():
    spec = importlib.util.spec_from_file_location("check_openings", HERE.parent / "check-openings.py")
    if spec is None or spec.loader is None:
        raise SystemExit("Unable to load proofs/verification/check-openings.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_OPENINGS = _load_openings_helpers()
LEAN = _OPENINGS.LEAN
AXIOMS = _OPENINGS.AXIOMS
require = _OPENINGS.require
run = _OPENINGS.run
check_axioms = _OPENINGS.check_axioms
must_reject = _OPENINGS.must_reject

MODULES = (
    "CircuitLayout",
    "ScheduleSpecs",
    "FieldArith",
    "KeccakRound",
    "SpongeChain",
    "KeccakBridge",
    "CrossType",
    "FullStatements",
    "AllStatements",
    "HonestTrace",
    "RecursiveAir",
    "MldsaAir",
)

EXPORTED = ("CircuitLayout.lean", "ScheduleSpecs.lean")

FORBIDDEN_PATTERNS = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*axiom\b", re.MULTILINE), "custom axiom"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
)

REQUIRED = {
    *("Ghost.Circuits." + t for t in (
        # FieldArith
        "zeroProduct", "asBit", "thetaParity_sound", "thetaParity_complete",
        "packBits_mod_inj", "conservation_nat_sound", "sum_inv_nonzero",
        "subBorrow_lt_sound", "subBorrowVec_zero_iff_lt",
        # KeccakRound
        "stepFlags_exact", "keccakRow_theta_sound", "keccakRow_sound",
        "keccakBlock_sound", "honestKeccak_sat",
        # SpongeChain
        "absorbBlock_zero", "keccakPad_injective", "firstBlock_sound",
        "contBlock_sound", "spongeChain_sound", "paddedHash_sound",
        # KeccakBridge
        "all7_geometry_partitions", "wraparound_breaks_stepFlags",
        "carried_invariant", "scheduled_perm_extract", "scheduled_hash_extract",
        "public_output_extract", "prev_link_extract", "node_link_extract",
        "carried_output_extract", "merkleChain_sound", "filler_tail_isolation",
        "carried_byte_eq", "gated_byte_eq", "limbTie_extract",
        "conservation_extract", "switch_extract", "ordering_extract",
        # CrossType
        "coinCommitmentInput_ne_dataCommitmentInput", "L7_crossType_disjoint",
        "coinFingerprint_ne_dataFingerprint", "coinMarker_ne_dataMarker",
        "coinTreeNode_ne_dataTreeNode", "coinTreeNode_ne_markerSetNode",
        "dataTreeNode_ne_markerSetNode", "dataReveal_ne_dataRevoke_binding",
        "all7_bindingTags_pairwise_disjoint", "bindingInput_ne_of_prefixDisjoint",
        "all22_domainTags_pairwise_disjoint",
        # FullStatements (CoinRevealV2 unified L1-L6)
        "hash_from_spec", "merkleChain_from_spec",
        "coinV2_rin_checked", "coinV2_ov_checked", "coinV2_fpIn_checked",
        "coinV2_commitIn_checked", "coinV2_merkle_checked", "coinV2_marker_checked",
        "coinV2_fpRem_checked", "coinV2_commitRem_checked", "coinV2_binding_checked",
        "coinRevealV2_L1_L6",
        # AllStatements (remaining 6 statements)
        "coinRevealV1_sound", "dataReveal_sound", "dataHold_sound",
        "dataHold_dataReveal_shared_marker", "policyReveal_sound",
        "knowAction_sound", "knowPreimage_sound",
        # HonestTrace (C1 completeness for all 7 statements)
        "babybearInv_mul", "consCarry_exact", "all7_specs_wellFormed",
        "honestTrace_C1_complete", "coinRevealV1_C1_complete",
        "coinRevealV2_C1_complete", "dataReveal_C1_complete",
        "dataHold_C1_complete", "policyReveal_C1_complete",
        "knowAction_C1_complete", "knowPreimage_C1_complete",
        # RecursiveAir (Poseidon2 width-24 + recursive child verifier)
        "poseidon2_geometry_exact", "fPow7_eq_pow", "sbox7_decomp_sound",
        "mat4Fast_eq_mat4Lane", "poseidon2_air_sound", "poseidon2_air_complete",
        "perm_swap_sound", "layerTag_injective", "active_bits_prefix",
        "running_digest_fold_sound", "recursive_chain_sound",
        "logup_wire_bus_sound",
        # MldsaAir (ML-DSA-44 verification circuit)
        "mldsa_geometry_exact", "z_norm_sound", "z_norm_complete",
        "butterfly_sound", "mac_sound", "expand_reject_sound",
        "t1_unpack_sound", "hint_coeff_sound", "hint_omega_sound",
        "txFramedMessage_injective", "mldsa_slot_sound",
    )),
}


def static_audit():
    for name in MODULES:
        path = HERE / f"{name}.lean"
        require(path.is_file(), f"Missing Lean module: {path.name}")
        text = path.read_text()
        for pat, label in FORBIDDEN_PATTERNS:
            require(pat.search(text) is None, f"Forbidden token ({label}) in {path.name}")
    print(f"Static kernel-integrity audit passed across all {len(MODULES)} Lean modules.", flush=True)


def _copy_oleans(work, dst, names=None):
    dst.mkdir(parents=True, exist_ok=True)
    if names is None:
        for obj in work.glob("*.olean"):
            shutil.copyfile(obj, dst / obj.name)
    else:
        for name in names:
            shutil.copyfile(work / f"{name}.olean", dst / f"{name}.olean")


def _mutate_schedule_specs(work, label, old, new, check_expr, reason):
    bad = work / label
    _copy_oleans(work, bad, ("CircuitLayout",))
    src = (work / "ScheduleSpecs.lean").read_text()
    require(src.count(old) == 1, f"Expected unique target for {label}: {old!r}")
    (bad / "ScheduleSpecs.lean").write_text(src.replace(old, new, 1))
    run([*LEAN, "-o", "ScheduleSpecs.olean", "ScheduleSpecs.lean"], bad, LEAN_PATH=str(bad))
    (bad / "Check.lean").write_text(
        f"import ScheduleSpecs\nopen Ghost.Circuits\nexample : {check_expr} := by decide\n"
    )
    must_reject(bad, "Check.lean", reason)


def run_negative_controls(work):
    # 1. Dropping CoinRevealV2 binding digest output from ScheduleSpecs.lean
    _mutate_schedule_specs(
        work,
        "mut_binding_output_dropped",
        "  ⟨false, [.publicRun 515 108, .constRun [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128]], [], none, none, some 623, none⟩",
        "  ⟨false, [.publicRun 515 108, .constRun [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128]], [], none, none, none, none⟩",
        "(coinRevealV2Spec.perms[46]?).map (·.output) = some (some 623)",
        "dropping the CoinRevealV2 binding digest output",
    )

    # 2. Tampering with CoinRevealV2 binding public byte slice against checkHashSpec
    bad = work / "mut_binding_slice_tampered"
    _copy_oleans(work, bad)
    (bad / "BadBinding.lean").write_text(
        "import FullStatements\nopen Ghost.Circuits\n"
        "def badPerms : List PermSpec :=\n"
        "  coinRevealV2Spec.perms.set 42\n"
        "    ⟨true, [.constRun [28, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 50], .publicRun 1 107], [], none, none, none, none⟩\n"
        "def badSpec : StatementSpec := { coinRevealV2Spec with perms := badPerms }\n"
        "example : checkHashSpec badSpec 42 coinV2_bindingSrcs = true := by decide\n"
    )
    must_reject(bad, "BadBinding.lean", "a CoinRevealV2 binding permutation dropping public byte 0")

    # 3. Dropping CoinRevealV2 remainder commitment output from ScheduleSpecs.lean
    _mutate_schedule_specs(
        work,
        "mut_remainder_output_dropped",
        "some 27, none, some 111, none⟩,\n  ⟨true, [.constRun [28, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 50], .publicRun 0 107]",
        "some 27, none, none, none⟩,\n  ⟨true, [.constRun [28, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 50], .publicRun 0 107]",
        "(coinRevealV2Spec.perms[41]?).map (·.output) = some (some 111)",
        "dropping the CoinRevealV2 remainder commitment output",
    )

    # 4. Tampering with CoinRevealV2 remainder commitment fingerprint link against checkHashSpec
    bad = work / "mut_remainder_link_tampered"
    _copy_oleans(work, bad)
    (bad / "BadRemainder.lean").write_text(
        "import FullStatements\nopen Ghost.Circuits\n"
        "def badPerms : List PermSpec :=\n"
        "  coinRevealV2Spec.perms.set 41\n"
        "    ⟨true, [.constRun [24, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 99, 111, 109, 109, 105, 116, 109, 101, 110, 116, 47, 118, 49, 2, 1], .freeRun 32, .zeroRun 20, .freeRun 12, .constRun [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128]], [], none, none, some 111, none⟩\n"
        "def badSpec : StatementSpec := { coinRevealV2Spec with perms := badPerms }\n"
        "example : checkHashSpec badSpec 41 coinV2_commitRemSrcs = true := by decide\n"
    )
    must_reject(bad, "BadRemainder.lean", "a CoinRevealV2 remainder commitment decoupled from its fingerprint")

    # 5. Mutating fixed statement discriminator byte in ScheduleSpecs.lean
    _mutate_schedule_specs(
        work,
        "mut_discriminator_byte",
        "publicConsts := [(42, 1), (43, 2), (44, 2), (45, 1), (46, 1)",
        "publicConsts := [(42, 2), (43, 2), (44, 2), (45, 1), (46, 1)",
        "coinRevealV2Spec.publicConsts.contains (42, 1) = true",
        "mutating the CoinRevealV2 statement discriminator byte from coin to data",
    )

    # 6. Bad continuation XOR (overwrite/OR instead of XOR on bit 1 ^ 1)
    bad = work / "mut_bad_cont_xor"
    _copy_oleans(work, bad)
    (bad / "BadContXor.lean").write_text(
        "import SpongeChain\nopen Ghost.Circuits\n"
        "example : absorbBlock (fun i => if i = 0 then 1 else 0) (fun i => if i = 0 then 1 else 0) 0 = 1 := by decide\n"
    )
    must_reject(bad, "BadContXor.lean", "replacing continuation XOR (1 xor 1 = 0) with overwrite")

    # 7. Mutate KeccakRound.lean to enable cyclic row H-1 -> row 0 wraparound on flagTrans
    #    (must fail compilation of honestKeccak_sat), and verify via must_reject that
    #    honestKeccakCol fails the cyclic transition at row 2047 -> 0 on height 2048.
    bad = work / "mut_wraparound_row0"
    _copy_oleans(work, bad, ("CircuitLayout", "FieldArith"))
    kr_src = (work / "KeccakRound.lean").read_text()
    old_trans = (
        "  flagTrans : ∀ r, r + 1 < H → ∀ i < numRounds,\n"
        "    stepFlag t (r + 1) ((i + 1) % numRounds) = stepFlag t r i"
    )
    new_trans = (
        "  flagTrans : ∀ r, r < H → ∀ i < numRounds,\n"
        "    stepFlag t ((r + 1) % H) ((i + 1) % numRounds) = stepFlag t r i"
    )
    require(kr_src.count(old_trans) == 1, "Expected unique flagTrans declaration in KeccakRound.lean")
    (bad / "KeccakRound.lean").write_text(kr_src.replace(old_trans, new_trans, 1))
    import os
    import subprocess
    mut_res = subprocess.run(
        [*LEAN, "KeccakRound.lean"],
        cwd=bad,
        env={**os.environ, "LEAN_PATH": str(bad)},
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    require(
        mut_res.returncode != 0
        and "stepFlag (honestKeccakCol inputs) ((r + 1) % H)" in mut_res.stdout
        and "'Ghost.Circuits.honestKeccak_sat' depends on axioms: [propext, sorryAx" in mut_res.stdout,
        "Expected mutated cyclic KeccakRound.lean to fail specifically on honestKeccak_sat flagTrans.\n"
        + mut_res.stdout,
    )
    bad_wrap = work / "mut_wraparound_decide"
    _copy_oleans(work, bad_wrap)
    (bad_wrap / "BadWraparound.lean").write_text(
        "import KeccakRound\nopen Ghost.Circuits\n"
        "example : stepFlag (honestKeccakCol (fun _ _ => 0)) ((2047 + 1) % 2048) ((23 + 1) % numRounds) =\n"
        "  stepFlag (honestKeccakCol (fun _ _ => 0)) 2047 23 := by decide\n"
    )
    must_reject(bad_wrap, "BadWraparound.lean", "enabling cyclic row 2047 -> row 0 wraparound on honestKeccakCol")

    # 8. Coin-as-data cross-type commitment tag confusion
    bad = work / "mut_cross_type_confusion"
    _copy_oleans(work, bad)
    (bad / "BadCrossType.lean").write_text(
        "import CrossType\nopen Ghost.Circuits\n"
        "example : prefixDisjoint tagCoinCommitment tagDataCommitment = false := by decide\n"
    )
    must_reject(bad, "BadCrossType.lean", "coin-as-data commitment tag confusion")

    # 9. Invalid DataHold marker-set gap (low = marker violates strict low < marker)
    bad = work / "mut_invalid_datahold_gap"
    _copy_oleans(work, bad)
    (bad / "BadGap.lean").write_text(
        "import FieldArith\nopen Ghost.Circuits\n"
        "example : subBorrowVec (fun _ => 7) (fun _ => 7) 0 = 1 := by decide\n"
    )
    must_reject(bad, "BadGap.lean", "an invalid DataHold gap with low >= marker")

    # 10. Dropping a PolicyReveal zero-carried remainder limb in ScheduleSpecs.lean
    _mutate_schedule_specs(
        work,
        "mut_nonzero_policy_rem",
        "zeroCarried := [86, 87, 88, 89, 90, 91]",
        "zeroCarried := [87, 88, 89, 90, 91]",
        "policyRevealSpec.zeroCarried.contains 86 = true",
        "dropping a PolicyReveal zero-remainder carried limb constraint",
    )

    # 11. Dropping DataHold ordering check from ScheduleSpecs.lean
    _mutate_schedule_specs(
        work,
        "mut_datahold_ordering_dropped",
        "ordering := some ⟨34, 35, 30, 62⟩",
        "ordering := none",
        "dataHoldSpec.ordering = some ⟨34, 35, 30, 62⟩",
        "dropping the DataHold marker-set gap ordering constraint",
    )

    # 12. ML-DSA-44 infinity-norm overflow (|z| = gamma1 - beta)
    bad = work / "mut_mldsa_norm_overflow"
    _copy_oleans(work, bad)
    (bad / "BadZNorm.lean").write_text(
        "import MldsaAir\nopen Ghost.Circuits\n"
        "example : mldsaZShift + (mldsaGamma1 - mldsaBeta) ≤ mldsaZSpan := by decide\n"
    )
    must_reject(bad, "BadZNorm.lean", "an ML-DSA-44 z-coefficient hitting the forbidden boundary |z| = gamma1 - beta")

    # 13. ML-DSA-44 hint weight overflow (hints = 81 > omega = 80)
    bad = work / "mut_mldsa_hint_overflow"
    _copy_oleans(work, bad)
    (bad / "BadHints.lean").write_text(
        "import MldsaAir\nopen Ghost.Circuits\n"
        "example : (List.range 128).any (fun s => ((mldsaOmega : Int) - 81 - (s : Int)) % (modulus : Int) == 0) = true := by decide\n"
    )
    must_reject(bad, "BadHints.lean", "an ML-DSA-44 signature exceeding omega = 80 hints")

    # 14. Mutating Poseidon2 partial round count in CircuitLayout.lean
    bad = work / "mut_poseidon2_rounds"
    bad.mkdir(parents=True, exist_ok=True)
    layout = (work / "CircuitLayout.lean").read_text()
    old_p2 = "def p2PartialRounds : Nat := 21"
    require(layout.count(old_p2) == 1, "Expected unique p2PartialRounds definition")
    (bad / "CircuitLayout.lean").write_text(layout.replace(old_p2, "def p2PartialRounds : Nat := 20", 1))
    run([*LEAN, "-o", "CircuitLayout.olean", "CircuitLayout.lean"], bad, LEAN_PATH=str(bad))
    (bad / "BadPoseidon2.lean").write_text(
        "import CircuitLayout\nopen Ghost.Circuits\n"
        "example : p2HalfFullRounds = 4 ∧ p2PartialRounds = 21 ∧ p2FullRounds = 2 * p2HalfFullRounds ∧ p2TotalRounds = p2FullRounds + p2PartialRounds := by decide\n"
    )
    must_reject(bad, "BadPoseidon2.lean", "a mutated Poseidon2 partial round count (20 instead of 21)")

    print("All 14 negative/mutation controls were rejected by the Lean kernel.", flush=True)


def run_all(work):
    work.mkdir(parents=True, exist_ok=True)
    static_audit()

    proj_dir = work / "project"
    run([sys.executable, "-B", str(HERE / "project.py"), str(proj_dir)], work)
    for name in EXPORTED:
        generated = proj_dir / name
        committed = HERE / name
        require(generated.is_file(), f"project.py did not stage {name}")
        require(generated.read_bytes() == committed.read_bytes(), f"{name} disagrees with Rust export")
        shutil.copyfile(generated, work / name)

    seen = set()
    for name in MODULES:
        dst = work / f"{name}.lean"
        if name + ".lean" not in EXPORTED:
            shutil.copyfile(HERE / f"{name}.lean", dst)
        else:
            require(dst.read_bytes() == (HERE / f"{name}.lean").read_bytes(), f"Export drift on {name}")
        print(f"Checking {name}", flush=True)
        out = run([*LEAN, "-o", f"{name}.olean", dst.name], work, LEAN_PATH=str(work))
        seen.update(check_axioms(out, name))

    missing = sorted(REQUIRED - seen)
    require(not missing, f"Missing kernel axiom checks for: {missing}")
    print(f"Verified {len(seen)} theorems across {len(MODULES)} modules (axioms <= {sorted(AXIOMS)}).", flush=True)

    run_negative_controls(work)
    print("Full-circuit verification passed.", flush=True)


def main(argv):
    if argv:
        run_all(Path(argv[0]).resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="ghost-circuits-check-") as tmp:
            run_all(Path(tmp))


if __name__ == "__main__":
    main(sys.argv[1:])
