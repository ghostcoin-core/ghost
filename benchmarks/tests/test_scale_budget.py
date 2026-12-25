"""Tests for benchmarks/scale/budget.py: the budgets at the scale target."""

import contextlib
import io
import re
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scale"))

import budget  # noqa: E402
import labels  # noqa: E402


def changed(**values):
    inputs = dict(budget.INPUTS)
    inputs.update(values)
    return inputs


class Target(unittest.TestCase):
    def test_target_inputs_are_unchanged(self):
        # 1 million a day in total; the private row is the worst case of all
        # of them being private reveals, the public row the same total.
        self.assertEqual(budget.INPUTS["private_per_day"], 1_000_000)
        self.assertEqual(budget.INPUTS["public_per_day"], 1_000_000)
        self.assertEqual(budget.INPUTS["private_per_block"], 350)
        self.assertEqual(budget.INPUTS["public_per_block"], 350)
        self.assertEqual(budget.blocks_per_day(), 2_880)
        # About 347.2 a block, taken as 350.
        per_block = budget.INPUTS["private_per_day"] / budget.blocks_per_day()
        self.assertEqual(round(per_block, 1), 347.2)
        self.assertGreaterEqual(budget.INPUTS["private_per_block"], per_block)
        self.assertEqual(budget.INPUTS["new_leaves_per_day"], budget.INPUTS["private_per_day"])


class CurrentSchedule(unittest.TestCase):
    """Check model inputs against the client and the pinned node's generated records."""

    def test_current_ordinary_reveal(self):
        repo = HERE.parent.parent
        proof = budget.INPUTS["private_proof_field_bytes"]
        envelope = budget.INPUTS["private_envelope_bytes"]
        gas = budget.INPUTS["private_gas"]
        self.assertIn(f"pub const PROOF_FIELD_BYTES: usize = {proof:_};",
                      (repo / "proofs/src/stark.rs").read_text())
        self.assertIn(f"COIN_REVEAL_BYTES == {envelope:_} && COIN_REVEAL_GAS == {gas:_}",
                      (repo / "client/src/spend.rs").read_text())
        self.assertIn(f"| Ordinary | {proof:,} | {envelope - 1:,} | {envelope:,} | {gas:,} |",
                      (repo / "docs/spec/10-private-reveal-policies.md").read_text())
        self.assertEqual(gas, 16 * envelope + 21_000 + 370_000)

    def test_pinned_node_bundle_rows(self):
        path = HERE.parent.parent / "proofs/verification/bundle/Observed.lean"
        gas_rows = path.read_text().split("def gasRows", 1)[1].split("def feeRows", 1)[0]
        rows = re.findall(r"\((\d+), (\d+), (\d+), (\d+)\)", gas_rows)
        self.assertEqual([int(row[0]) for row in rows], [0, 1, 2, 31, 32, 232, 1_408])
        for row in rows:
            n, payload, gas, capacity = map(int, row)
            fixed = budget.BUNDLE_HEADER_BYTES - 1 + budget.INPUTS["private_proof_field_bytes"]
            self.assertEqual(payload, fixed + n * budget.BUNDLE_BODY_BYTES)
            self.assertEqual(budget.bundle_gas(n), gas)
            self.assertEqual(budget.bundle_capacity(gas), capacity)

    def test_current_gas_is_a_separate_limit(self):
        maximum = budget.bundle_capacity(budget.INPUTS["block_gas_limit"])
        self.assertEqual(maximum, 31)
        self.assertEqual(maximum * budget.blocks_per_day(), 89_280)
        self.assertEqual(budget.bundle_gas(maximum), 29_896_072)
        self.assertEqual(budget.bundle_gas(maximum + 1), 30_005_448)
        self.assertGreater(2 * budget.bundle_gas(1), budget.INPUTS["block_gas_limit"])
        for n in range(1, budget.BUNDLE_WIRE_LIMIT + 1):
            self.assertEqual(budget.bundle_capacity(budget.bundle_gas(n) - 1), n - 1)
            self.assertEqual(budget.bundle_capacity(budget.bundle_gas(n)), n)
        self.assertEqual(budget.bundle_capacity(10 ** 9), 1_408)
        for count in (-1, 1_409):
            with self.assertRaises(ValueError):
                budget.bundle_gas(count)


class Private(unittest.TestCase):
    def test_non_proof_bytes(self):
        self.assertEqual(budget.private_non_proof_bytes(), 587)
        self.assertEqual(budget.private_non_proof_bytes_per_block(), 205_450)

    def test_proof_bytes(self):
        self.assertEqual(budget.private_proof_bytes_per_block(), 350 * 1_638_400)
        self.assertEqual(budget.private_proof_bytes_per_block(), 573_440_000)
        self.assertEqual(budget.private_proof_bytes_per_day(), 1_638_400_000_000)
        self.assertEqual(budget.private_envelope_bytes_per_day(), 1_638_987_000_000)

    def test_gas_under_todays_rule(self):
        self.assertEqual(budget.gas_per_block_today(), 9_315_177_200)
        self.assertEqual(budget.gas_limit_multiple(), 9_315_177_200 / 30_000_000)
        self.assertEqual(budget.private_per_block_today(), 1)

    def test_changing_an_input_changes_the_output(self):
        inputs = changed(private_per_block=100, private_proof_field_bytes=1_000_000)
        self.assertEqual(budget.private_proof_bytes_per_block(inputs), 100_000_000)
        self.assertEqual(budget.private_non_proof_bytes(inputs), 638_987)
        self.assertEqual(budget.gas_per_block_today(changed(private_gas=1_000)), 350_000)
        self.assertEqual(budget.gas_limit_multiple(changed(block_gas_limit=9_315_177_200)), 1)
        self.assertEqual(budget.private_proof_bytes_per_day(changed(private_per_day=1)), 1_638_400)


class Public(unittest.TestCase):
    def test_signature_bytes(self):
        self.assertEqual(budget.public_signature_bytes_per_block(), 1_306_900)

    def test_against_the_message_cap(self):
        self.assertEqual(budget.INPUTS["message_cap_bytes"], 10_485_760)
        self.assertEqual(budget.public_and_private_non_proof_bytes_per_block(), 1_512_350)
        self.assertEqual(budget.bytes_over_message_cap(), -8_973_410)
        self.assertTrue(budget.fits_message_cap())

    def test_changing_an_input_changes_the_output(self):
        inputs = changed(public_auth_bytes=100)
        self.assertEqual(budget.public_signature_bytes_per_block(inputs), 35_000)
        self.assertEqual(budget.public_and_private_non_proof_bytes_per_block(inputs), 240_450)
        self.assertTrue(budget.fits_message_cap(inputs))
        self.assertFalse(budget.fits_message_cap(changed(message_cap_bytes=240_449, public_auth_bytes=100)))


class RestoreAndState(unittest.TestCase):
    def test_restore_volume(self):
        # A 32-byte leaf and its 380-byte note (spec 10, section 3.2).
        self.assertEqual(budget.INPUTS["leaf_and_note_bytes"], 32 + 380)
        self.assertEqual(budget.restore_bytes_per_day(), 412_000_000)
        self.assertEqual(budget.restore_bytes_per_year(), 150_380_000_000)

    def test_markers_and_trees(self):
        self.assertEqual(budget.marker_bytes_per_year(), 11_680_000_000)
        self.assertEqual(budget.days_to_fill_tree(), 4294.967296)

    def test_changing_an_input_changes_the_output(self):
        self.assertEqual(budget.restore_bytes_per_day(changed(new_leaves_per_day=1)), 412)
        self.assertEqual(budget.restore_bytes_per_year(changed(days_per_year=1)), 412_000_000)
        self.assertEqual(budget.restore_bytes_per_day(changed(leaf_and_note_bytes=188)), 188_000_000)
        self.assertEqual(budget.days_to_fill_tree(changed(new_leaves_per_day=2 ** 31)), 2)


class Merging(unittest.TestCase):
    def test_batch_of_merges(self):
        self.assertEqual(budget.merges_per_block(), 349)
        self.assertEqual(budget.machine_seconds(349, "0.3"), 104.7)
        self.assertEqual(budget.min_wall_seconds(349, "0.3", 40), 2.6175)
        self.assertEqual(budget.min_wall_seconds(349, 0.3, 40), 2.6175)

    def test_block_budget(self):
        self.assertEqual(
            budget.block_merge_budget(),
            {
                "merges": 349,
                "machine_seconds": 104.7,
                "min_wall_seconds": 2.6175,
                "tree_levels": 9,
                "critical_path_seconds": 2.7,
                "level_schedule_wall_seconds": 4.8,
            },
        )

    def test_tree_schedule(self):
        self.assertEqual(budget.merge_tree_levels(1), 0)
        self.assertEqual(budget.merge_tree_levels(2), 1)
        self.assertEqual(budget.merge_tree_levels(4), 2)
        self.assertEqual(budget.merge_tree_levels(5), 3)
        self.assertEqual(budget.level_schedule_wall_seconds(4, 1, 1), 3)
        self.assertEqual(budget.level_schedule_wall_seconds(4, 1, 2), 2)

    def test_changing_an_input_changes_the_output(self):
        more = budget.block_merge_budget(changed(machines=80))
        self.assertEqual(more["min_wall_seconds"], 1.30875)
        self.assertEqual(more["machine_seconds"], 104.7)
        slower = budget.block_merge_budget(changed(merge_seconds="0.5", private_per_block=1_001))
        self.assertEqual(slower["merges"], 1_000)
        self.assertEqual(slower["machine_seconds"], 500)
        self.assertEqual(slower["min_wall_seconds"], 12.5)


class Command(unittest.TestCase):
    def test_report_names_the_figures(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            budget.main([])
        text = out.getvalue()
        self.assertIn("Modeled", text)
        self.assertIn("9,315,177,200", text)
        self.assertIn("1,512,350", text)
        self.assertIn("2.6175", text)

    def test_historical_workload_is_explicit(self):
        old = budget.HISTORICAL
        for k in ("private_per_day", "public_per_day", "new_leaves_per_day"):
            self.assertEqual(old[k], 10_000_000)
        self.assertEqual((old["private_per_block"], old["public_per_block"]), (3_500, 3_500))
        self.assertEqual(budget.merges_per_block(old), 3_499)
        self.assertEqual(budget.private_non_proof_bytes(old), 347)
        self.assertEqual(budget.private_proof_bytes_per_block(old), 4_587_520_000)
        self.assertEqual(budget.gas_per_block_today(old), 73_816_302_000)
        self.assertEqual(budget.public_and_private_non_proof_bytes_per_block(old), 14_283_500)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            budget.main(["--historical"])
        self.assertIn("historical stress workload", out.getvalue())
        self.assertIn("14,283,500", out.getvalue())
        self.assertEqual(budget.merges_per_block(), 349)

    def test_workload_page_matches_the_model(self):
        text = (HERE.parent.parent / "docs" / "scale" / "workload.md").read_text(encoding="utf-8")
        self.assertEqual(labels.check_text(text), [])
        for figure in (
            "| Private reveals a day | 1,000,000 |",
            "| Public transactions a day | 1,000,000 |",
            "| Blocks a day | 2,880 |",
            f"{budget.private_proof_bytes_per_block():,}",
            f"{budget.private_proof_bytes_per_day():,}",
            f"{budget.private_envelope_bytes_per_day():,}",
            f"{budget.public_signature_bytes_per_block():,}",
            f"{budget.public_and_private_non_proof_bytes_per_block():,}",
            f"{-budget.bytes_over_message_cap():,}",
            f"{budget.gas_per_block_today():,}",
            f"{budget.bundle_gas(31):,}",
            f"{budget.bundle_gas(32):,}",
            f"{budget.restore_bytes_per_day():,}",
            f"{budget.restore_bytes_per_year():,}",
            f"{budget.marker_bytes_per_year():,}",
        ):
            with self.subTest(figure=figure):
                self.assertIn(figure, text)


if __name__ == "__main__":
    unittest.main()
