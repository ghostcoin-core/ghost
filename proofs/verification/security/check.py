"""Kernel checks and negative controls for cryptographic security reductions."""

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
    "SecurityPins Advantage Primitives CoinSecurity PrivacyGame "
    "DataPolicySecurity BranchSecurity SecurityExamples"
).split()

REQUIRED = {
    *("Ghost.Security.Pins." + name for name in (
        "pinCount distinctCommitTags distinctEmptyCoinTag distinctEmptyDataTag "
        "distinctMarkerTags guardFloors depthsExact"
    ).split()),
    *("Ghost.Security.Adv." + name for name in (
        "eqv_trans le_trans add_le_add mul_le_mul scale_le_scale "
        "scale_add_eqv scale_distrib_eqv birthday_pos dist_triangle "
        "le_of_dist_zero unionBound unionBound_uniform hopChain "
        "hopChain_bounded hopChain_uniform hopChain_leftRight"
    ).split()),
    *("Ghost.Security." + name for name in (
        "sampleAssumptions_positive tagged_distinct_tag_collision "
        "tagged_distinct_payload_collision merklePathBinding "
        "merklePathBinding_32 merklePathBinding_40"
    ).split()),
    *("Ghost.Security.Coin." + name for name in (
        "s1_membership s1_requires_33_collisions s2_constructive_collision "
        "s2_one_marker_per_commitment s3_uncorrupted_ordinary_spend "
        "s3_guard_words_only_spend s5_nonzero_rule_forces_override "
        "s5_zero_override_collision s5_rule_binding "
        "s5_cross_type_constructive s5_cross_type_binding"
    ).split()),
    *("Ghost.Security.Privacy." + name for name in (
        "s4_hop1_prf s4_hop2_aead s4_hop3_zk s4_ideal_advantage_zero "
        "s4_unlinkability s4_single_attempt s4_requires_nonce_collision "
        "s4_requires_zk"
    ).split()),
    *("Ghost.Security.DataPolicy." + name for name in (
        "s6_content_fingerprint_binding ordered_gap_excludes_member "
        "s6_holding_unspentness s6_holding_requires_41_collisions "
        "s6r_context_change_collision s6r_holding_proof_reuse "
        "s6r_adaptive_holding_reuse a1_calldata_collision "
        "a1_policy_action_outer_debit a2_guard_release_enforced "
        "a2_blocks_alone_insufficient a2_seconds_alone_insufficient "
        "a2_guard_cancel_enforced a2_words_only_cancel_bound"
    ).split()),
    *("Ghost.Security.Branch." + name for name in (
        "b3_genesis_balanced b0b_coin_deposit_preserves b0b_data_deposit_preserves "
        "b0b_escrow_recommit_preserves b1_ordinary_spend_preserves "
        "b1_policy_reveal_preserves b2_data_consume_preserves "
        "b3_shared_hidden_balance_step b3_shared_hidden_balance_trace "
        "b3_step_security b3_whole_branch_security b3_with_bundles_security "
        "b3_bundle_cutoff_requires_recExtract z1_whole_branch_coin_auth "
        "z1_single_target_coin_auth z2_whole_branch_data_auth "
        "r1_ordered_list_collision "
        "r1_ordered_root_inputs r2_private_bundle_backing "
        "r3_public_root_signatures r4_authorization_exact "
        "r4_sunset_blocks_hybrid_ml r4_registered_account_auth "
        "r4_slh_rescue_auth"
    ).split()),
    *("Ghost.Security.Examples." + name for name in (
        "nonce_collision_zero nonce_collision_one nonce_collision_two "
        "nonce_collision_1000_bound s1_sample_bound s4_sample_bound_q16 "
        "b3_sample_bound_1000 r3_sample_bound guard_release_exact_floor "
        "guard_cancel_exact_recommit r4_mldsa_after_sunset "
        "r4_hybrid_before_sunset r4_hybrid_blocked_at_sunset "
        "b3_four_step_trace"
    ).split()),
}

FORBIDDEN_PATTERNS = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*(?:private\s+)?axiom\b", re.MULTILINE), "custom axiom declaration"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
)


def strip_comments(source):
    text = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", text)


def scan_forbidden(path):
    cleaned = strip_comments(path.read_text(encoding="utf-8"))
    for pattern, label in FORBIDDEN_PATTERNS:
        require(pattern.search(cleaned) is None, f"Forbidden {label} in {path.name}")


def run_negative_controls(work):
    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)

    cases = [
        (
            "S4NoNonceColl.lean",
            "import PrivacyGame\nopen Ghost.Security Ghost.Security.Privacy\n"
            "example : s4Bound sampleAssumptions 2 ≤\n"
            "  Adv.scale 2 sampleAssumptions.sha3Prf + sampleAssumptions.aeadInd +\n"
            "  Adv.scale 2 sampleAssumptions.starkZk := by decide\n",
            "S4 bound omitting the 72-bit birthday nonce-collision term",
        ),
        (
            "S4NoZk.lean",
            "import PrivacyGame\nopen Ghost.Security Ghost.Security.Privacy\n"
            "example : s4Bound sampleAssumptions 4 ≤\n"
            "  Adv.scale 2 sampleAssumptions.sha3Prf + nonceCollision 4 +\n"
            "  sampleAssumptions.aeadInd := by decide\n",
            "S4 bound omitting the multi-proof zero-knowledge term",
        ),
        (
            "S4OnePrf.lean",
            "import PrivacyGame\nopen Ghost.Security Ghost.Security.Privacy\n"
            "example : s4Bound sampleAssumptions 2 ≤\n"
            "  sampleAssumptions.sha3Prf + nonceCollision 2 + sampleAssumptions.aeadInd +\n"
            "  Adv.scale 2 sampleAssumptions.starkZk := by decide\n",
            "S4 bound charging only one Phantom Key PRF hop instead of two",
        ),
        (
            "S4NoAead.lean",
            "import PrivacyGame\nopen Ghost.Security Ghost.Security.Privacy\n"
            "example : s4Bound sampleAssumptions 2 ≤\n"
            "  Adv.scale 2 sampleAssumptions.sha3Prf + nonceCollision 2 +\n"
            "  Adv.scale 2 sampleAssumptions.starkZk := by decide\n",
            "S4 bound omitting the ChaCha20-Poly1305 AEAD term",
        ),
        (
            "B3NoRecExtract.lean",
            "import BranchSecurity\nopen Ghost.Security Ghost.Security.Branch\n"
            "example : b3WithBundlesBound sampleAssumptions 10 1 ≤\n"
            "  b3BranchBound sampleAssumptions 10 := by decide\n",
            "B3 shared hidden balance crossing an applied bundle without recExtract",
        ),
        (
            "S3NoSimExt.lean",
            "import CoinSecurity\nopen Ghost.Security Ghost.Security.Coin\n"
            "example : s3Bound sampleAssumptions ≤\n"
            "  sampleAssumptions.sha3Prf + sampleAssumptions.keccakPre +\n"
            "  sampleAssumptions.keccakColl := by decide\n",
            "S3 unauthorized spend bound omitting simulation-extractability",
        ),
        (
            "S1Only32Coll.lean",
            "import CoinSecurity\nopen Ghost.Security Ghost.Security.Coin\n"
            "example : s1Bound sampleAssumptions ≤\n"
            "  sampleAssumptions.starkExtract + Adv.scale 32 sampleAssumptions.keccakColl := by decide\n",
            "S1 membership bound omitting the empty-leaf separation collision term",
        ),
        (
            "S6Only40Coll.lean",
            "import DataPolicySecurity\nopen Ghost.Security Ghost.Security.DataPolicy\n"
            "example : s6HoldingBound sampleAssumptions ≤\n"
            "  sampleAssumptions.starkExtract + Adv.scale 40 sampleAssumptions.keccakColl := by decide\n",
            "S6 holding unspentness bound omitting the 41st marker-set collision term",
        ),
        (
            "ZeroAdvPositivePrim.lean",
            "import CoinSecurity\nopen Ghost.Security Ghost.Security.Coin\n"
            "example : s1Bound sampleAssumptions ≤ Adv.zero := by decide\n",
            "claiming zero advantage when primitive bounds are positive",
        ),
        (
            "WrongConcreteArith.lean",
            "import PrivacyGame\nopen Ghost.Security Ghost.Security.Privacy\n"
            "example : nonceCollision 2 < Adv.pow2Inv 72 := by decide\n",
            "claiming birthday collision for q=2 is strictly below 2^-72",
        ),
        (
            "GuardBlocksOnly.lean",
            "import SecurityExamples\nopen Ghost.Security.DataPolicy Ghost.Security.Examples\n"
            "example : guardReleaseValid sampleGuardSlot 9640 1700259199 5000000000000000000 42 = true := by decide\n",
            "Guard release meeting 8,640 blocks while 1 second short of 259,200 seconds",
        ),
        (
            "GuardSecondsOnly.lean",
            "import SecurityExamples\nopen Ghost.Security.DataPolicy Ghost.Security.Examples\n"
            "example : guardReleaseValid sampleGuardSlot 9639 1700259200 5000000000000000000 42 = true := by decide\n",
            "Guard release meeting 259,200 seconds while 1 block short of 8,640 blocks",
        ),
        (
            "R4HybridAtSunset.lean",
            "import SecurityExamples\nopen Ghost.Security.Branch Ghost.Security.Examples\n"
            "example : r4Authorized sampleR4HybridAtSunset = true := by decide\n",
            "R4 accepting hybrid ML-DSA scheme 0x0003 at the rescue sunset height",
        ),
        (
            "R4WrongKeyTag.lean",
            "import SecurityExamples\nopen Ghost.Security.Branch Ghost.Security.Examples\n"
            "example : r4Authorized { sampleR4Mldsa with keyHashTag := \"wrong\" } = true := by decide\n",
            "R4 accepting a mismatched key-hash tag instead of ghost/key-mldsa-tr/v1",
        ),
    ]

    for filename, content, reason in cases:
        (bad / filename).write_text(content, encoding="utf-8")
        bridge["must_reject"](bad, filename, reason)

    return len(cases)


def main(work):
    run([sys.executable, "-B", str(HERE / "project.py"), str(work)], work)
    pins = work / "SecurityPins.lean"
    require(pins.is_file(), "Missing projected SecurityPins.lean")
    require(pins.read_bytes() == (HERE / "SecurityPins.lean").read_bytes(),
            "SecurityPins.lean differs from the checked-in source")

    seen = set()
    for name in MODULES:
        source = HERE / f"{name}.lean"
        scan_forbidden(source)
        path = work / f"{name}.lean"
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name}.lean differs from source")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))

    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    neg_count = run_negative_controls(work)
    print(f"Checked {len(seen)} security reduction results and {neg_count} negative controls.")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        main(Path(sys.argv[1]).resolve())
    elif len(sys.argv) == 1:
        with tempfile.TemporaryDirectory(prefix="ghost-security-") as tmp:
            main(Path(tmp).resolve())
    else:
        raise SystemExit("Usage: check.py [<work_dir>]")
