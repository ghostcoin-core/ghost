"""Kernel checks and negative controls for RandomX epoch schedule, cache lifecycle, and header validation."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]

MODULES = (
    "RandomXLayout KeySchedule CacheLifecycle HeaderVerify HeightRecord RandomXRows RandomXCases"
).split()

REQUIRED = {"Ghost.RandomX." + name for name in (
    # KeySchedule (20)
    "seedHeight_initial_window seedHeight_genesis seedHeight_mul_epoch "
    "seedHeight_eq_epoch_mul seedHeight_boundary_first seedHeight_boundary_transition "
    "seedHeight_transition_iff seedHeight_step_dichotomy seedHeight_mono "
    "seedHeight_le_height seedHeight_strict_ancestor seedHeight_only_genesis_self "
    "seedHeight_lag_bounds seedHeight_no_same_epoch_grinding "
    "seedHeight_same_epoch_of_between seedHeight_walk_bound "
    "seedHeight_pow2_eq_bitmask defaultSeedHeight_eq_mask64 "
    "recentHeights_covers_tip_and_next defaultSchedule_boundaries "
    # CacheLifecycle (17)
    "oldestFree_mem_and_free oldestFree_lru_unprotected "
    "oldestFree_unprotected_preferred oldestFree_preserves_recent "
    "oldestFree_lends_older_before_current init_wellFormed defaultInit_wellFormed "
    "step_preserves_wellFormed run_preserves_wellFormed run_bounded_entries "
    "default_bounded_maxCaches acquire_hit_deterministic held_never_evicted "
    "epoch_keys_no_thrash epoch_boundary_no_thrash "
    "nonRecentCount_le_one_preserved protected_immediately_admissible "
    # HeaderVerify (31)
    "sealValid_zero_difficulty sealValid_iff_le_target sealValid_iff_mul_lt "
    "sealValid_reject_above_target sealValid_mono_difficulty sealValid_diff_one "
    "sealInput_injective checkTimestamp_ok_iff sealDelay_zero_iff "
    "sealDelay_matches_future_drift minBlockGasLimit_ge_minGasLimit "
    "verifyGasLimitStep_iff gasLimit_signed_safe gasLimit_same_valid "
    "verifyHeader_sound verifyHeader_complete verifyHeader_iff "
    "accepted_london_ghostLayout23 reject_zero_difficulty_sealed "
    "reject_zero_diff_positive_target reject_seal_above_target "
    "reject_wrong_number reject_non_increasing_time reject_future_drift "
    "reject_gas_limit_out_of_range reject_gas_step_too_large "
    "reject_non_empty_uncle_hash reject_non_zero_mix_digest "
    "reject_uncles_present reject_non_ghost23_under_london "
    "sealer_matches_verifier "
    # HeightRecord (12)
    "genesisBound admittedHeight representable recordNonzero onlyWrap guardExact readCurrent "
    "changedStart firstPosition laterAbsent lookupRoundTrip heightEndpoints "
    # RandomXCases (8)
    "observedSeeds_match observedProtectedCache_match observedPlainLRU_match "
    "observedSeals_match observedUncles_match observedSealDelays_match "
    "observedHeaderChecks_match observedHeaderRow_sound "
).split()}

NEGATIVES = (
    (
        "Wrap.lean",
        "import HeightRecord\nopen Ghost.RandomX\n"
        "example : recordStart maxHeightWord 5 ⟨0,0⟩ = some ⟨0,5⟩ := by decide\n",
        "writing the zero sentinel as a height",
    ),
    (
        "MovedStart.lean",
        "import HeightRecord\nopen Ghost.RandomX\n"
        "example : recordStart 0 5 ⟨1,3⟩ = some ⟨1,5⟩ := by decide\n",
        "moving an earlier deposit in the same block",
    ),
    (
        "EarlierBlock.lean",
        "import HeightRecord\nopen Ghost.RandomX\n"
        "example : readStart 8 ⟨8,5⟩ = some 5 := by decide\n",
        "including a list from an earlier block",
    ),
    (
        "WrongEpochBoundary.lean",
        "import KeySchedule\nopen Ghost.RandomX\n"
        "example : defaultSeedHeight 8448 = 8192 := by decide\n",
        "switching the RandomX key one block before the lag boundary",
    ),
    (
        "KeyBlockAboveHeight.lean",
        "import KeySchedule\nopen Ghost.RandomX\n"
        "example : defaultSeedHeight 8449 = 16384 := by decide\n",
        "selecting a key block above the current block height",
    ),
    (
        "SealAboveTarget.lean",
        "import HeaderVerify\nopen Ghost.RandomX\n"
        "set_option exponentiation.threshold 512 in\n"
        "example : sealValid (maxUint256 / 16 + 1) 16 = true := by decide\n",
        "accepting a proof-of-work seal one unit above target",
    ),
    (
        "ZeroDifficulty.lean",
        "import HeaderVerify\nopen Ghost.RandomX\n"
        "example : sealValid 0 0 = true := by decide\n",
        "accepting zero difficulty for a zero hash",
    ),
    (
        "UnclePresent.lean",
        "import HeaderVerify\nopen Ghost.RandomX\n"
        "example : verifyUncles 1 = true := by decide\n",
        "accepting a block carrying an uncle",
    ),
    (
        "TimestampNotAfterParent.lean",
        "import HeaderVerify\nopen Ghost.RandomX\n"
        "example : checkTimestamp futureDrift 1700000000 1700000000 1700000030 = .ok := by decide\n",
        "accepting a header timestamp equal to its parent",
    ),
    (
        "CacheSizeOverflow.lean",
        "import CacheLifecycle\nopen Ghost.RandomX\n"
        "example : (run (CacheState.init maxCaches)\n"
        "  [.acquire 1, .release 1, .acquire 2, .release 2,\n"
        "   .acquire 3, .release 3, .acquire 4, .release 4]).entries.length = 4 := by decide\n",
        "allowing more than maxCaches entries to stay resident",
    ),
    (
        "BadGasLimitStep.lean",
        "import HeaderVerify\nopen Ghost.RandomX\n"
        "example : verifyGasLimitStep 29000000 29028320 = true := by decide\n",
        "accepting a gas limit step equal to parentGasLimit / 1024",
    ),
    (
        "MissingGhostField.lean",
        "import RandomXCases\nopen Ghost.RandomX\n"
        "def badHeader : Header := { observedParent with number := 1, parentHash := 1, time := observedNow, lookupDigest := none }\n"
        "example : verifyHeader observedCtx observedParent badHeader false 0 = .ok := by decide\n",
        "accepting a London header missing a Ghost lookup field",
    ),
    (
        "ProtectedKeyEvicted.lean",
        "import RandomXCases\nopen Ghost.RandomX\n"
        "example : hasKey (run protectedStart\n"
        "  [.acquire 1, .release 1, .acquire 2, .release 2,\n"
        "   .acquire 10, .release 10, .acquire 11, .release 11,\n"
        "   .acquire 12, .release 12]).entries 2 = false := by decide\n",
        "evicting a protected epoch key during historical verification",
    ),
)


def main(work):
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the node")
        output = run(
            [*bridge["LEAN"], "-o", f"{name}.olean", path.name],
            work,
            LEAN_PATH=str(work),
        )
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    if bad.exists():
        shutil.rmtree(bad)
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    for filename, code, reason in NEGATIVES:
        (bad / filename).write_text(code)
        bridge["must_reject"](bad, filename, reason)
    print(f"Checked {len(seen)} RandomX verification theorems and {len(NEGATIVES)} negative controls.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py <work-dir>")
    main(Path(sys.argv[1]).resolve())
