"""Tests for benchmarks/scale/public_encoding.py: public transaction bytes against the message cap."""

import contextlib
import io
import re
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE.parent / "scale"))

import budget  # noqa: E402
import labels  # noqa: E402
import public_encoding as pe  # noqa: E402

CAP = 10_485_760
DOC = REPO / "docs" / "scale" / "public-encoding.md"


def changed(**changes):
    inputs = dict(pe.INPUTS)
    inputs.update(changes)
    return inputs


STRESS = pe.for_workload(budget.HISTORICAL)


class CurrentWire(unittest.TestCase):
    def test_against_generated_node_layout(self):
        pool = (REPO / "proofs/verification/txpool/PoolLayout.lean").read_text()
        fields = {
            "ghostBundleBodySize": pe.INPUTS["private_non_proof_bytes"],
            "ghostBundleHeaderSize": pe.INPUTS["private_bundle_header_bytes"] - 1,
            "ghostBundleProofSize": pe.INPUTS["private_bundle_proof_bytes"],
            "ghostBundlePerRevealGas": budget.BUNDLE_EXTRA_GAS,
            "ghostPublicRootFixedSize": pe.public_root_bytes() - 1,
            "ghostBindingSize": pe.binding_bytes(),
            "maxBlockGasLimit": budget.INPUTS["block_gas_limit"],
            "mldsaBindingTxGas": pe.transfer_gas("proof"),
        }
        for name, value in fields.items():
            self.assertIn(f"def {name} : Nat := {value}", pool.splitlines())

    def test_raw_cost_against_account_layout(self):
        gate = (REPO / "proofs/verification/txgate/TxGateLayout.lean").read_text()
        values = dict(re.findall(r"^def (\w+) : Nat := (\d+)$", gate, re.MULTILINE))
        key = int(values["nodeGhostMLDSA44PublicKeySize"])
        signature = int(values["nodeGhostMLDSA44SignatureSize"])
        verify = int(values["nodeAccountTxVerifyGasMLDSA44"])
        byte_charge = int(values["nodeAccountTxSigByteGas"])
        self.assertEqual(pe.INPUTS["public_auth_bytes"], 2 + key + signature)
        self.assertEqual(pe.transfer_gas("raw"), 21_000 + byte_charge * (2 + key + signature) + verify)

    def test_only_one_root(self):
        with self.assertRaisesRegex(ValueError, "one public root"):
            pe.proof(changed(public_per_block=2 ** 16))
        self.assertEqual(pe.public_capacity("proof", changed(verifications_per_proof=100)), 100)

    def test_plain_transfer_gas_is_distinct_from_bytes(self):
        for name, gas, ceiling in (("raw", 83_744, 358), ("proof", 42_024, 713)):
            self.assertEqual(pe.transfer_gas(name), gas)
            self.assertEqual(budget.INPUTS["block_gas_limit"] // gas, ceiling)
            public_only = changed(private_per_block=0, private_bundles_per_block=0)
            self.assertLess(ceiling, pe.public_capacity(name, public_only))


class Raw(unittest.TestCase):
    def test_all_private_block(self):
        self.assertEqual(pe.raw(changed(public_per_block=0))["body_bytes_per_transaction"], 0)

    def test_raw_bytes_at_the_target(self):
        r = pe.raw()
        self.assertEqual(r["public_bytes"], 350 * 3_734)
        self.assertEqual(r["with_private_non_proof"], 1_512_039)
        self.assertEqual(r["with_aggregate_proofs"], 6_427_239)
        self.assertEqual(r["headroom_bytes"], 4_058_521)
        self.assertTrue(r["fits"])
        self.assertAlmostEqual(r["body_bytes_per_transaction"], 4_058_521 / 350)

    def test_historical_raw_bytes(self):
        r = pe.raw(STRESS)
        self.assertEqual(r["public_bytes"], 13_069_000)
        self.assertEqual(r["with_private_non_proof"], 14_283_500)
        self.assertEqual(r["message_cap_bytes"], CAP)
        self.assertFalse(r["fits"])
        self.assertEqual(r["with_aggregate_proofs"], 14_283_500 + 3 * 1_310_720)
        self.assertEqual(r["headroom_bytes"], CAP - r["with_aggregate_proofs"])
        self.assertEqual(r["body_bytes_per_transaction"], 0.0)

    def test_historical_raw_does_not_fit_even_without_aggregate_proofs(self):
        r = pe.raw(dict(STRESS, private_bundles_per_block=0))
        self.assertEqual(r["with_aggregate_proofs"], 14_283_500)
        self.assertFalse(r["fits"])
        self.assertEqual(r["headroom_bytes"], -3_797_740)

    def test_raw_capacity(self):
        room = CAP - 350 * 586 - 3 * (1_638_400 + 13)
        self.assertEqual(pe.public_capacity("raw"), room // 3_734)
        self.assertEqual(pe.public_capacity("raw"), 1_436)
        self.assertEqual(pe.public_capacity("raw", STRESS), 1_429)
        self.assertLess(pe.public_capacity("raw", STRESS), 3_500)

    def test_combined_bound_covers_every_launch_mix(self):
        for private in range(351):
            mix = changed(private_per_block=private, public_per_block=350 - private,
                          private_bundles_per_block=min(3, private))
            for model in (pe.raw, pe.proof):
                result = model(mix)
                self.assertTrue(result["fits"])
                self.assertLessEqual(result["with_aggregate_proofs"], model()["with_aggregate_proofs"])
                if private == 350:
                    self.assertEqual(result["public_bytes"], 0)
                    self.assertEqual(result["body_bytes_per_transaction"], 0)

    def test_unknown_encoding_is_refused(self):
        with self.assertRaises(ValueError):
            pe.public_capacity("unsupported")


class Proof(unittest.TestCase):
    def test_proof_variant_at_the_target(self):
        p = pe.proof()
        self.assertEqual(p["binding_bytes"], 20 + 32 + 32)
        self.assertEqual(p["public_bytes"], 350 * (2 * 84 + 2) + 1_638_400 + 13)
        self.assertEqual(p["with_aggregate_proofs"], 6_818_252)
        self.assertTrue(p["fits"])
        self.assertEqual(p["headroom_bytes"], 3_667_508)
        self.assertAlmostEqual(p["body_bytes_per_transaction"], 3_667_508 / 350)
        self.assertEqual(p["verifications_per_block"], 350)
        self.assertEqual(p["proofs_per_block"], 1)
        self.assertIsNone(p["proving_seconds"])

    def test_historical_proof_variant(self):
        p = pe.proof(STRESS)
        self.assertEqual(p["public_bytes"], 3_500 * 84 + 1_310_720)
        self.assertEqual(p["with_aggregate_proofs"], 3_500 * 84 + 1_310_720 + 3_500 * 347 + 3 * 1_310_720)
        self.assertEqual(p["with_aggregate_proofs"], 6_751_380)
        self.assertTrue(p["fits"])
        self.assertEqual(p["headroom_bytes"], 3_734_380)
        self.assertAlmostEqual(p["body_bytes_per_transaction"], 3_734_380 / 3_500)
        self.assertEqual(p["verifications_per_block"], 3_500)
        self.assertEqual(p["proofs_per_block"], 1)
        self.assertIsNone(p["proving_seconds"])

    def test_more_proofs_cost_bytes(self):
        one = pe.proof(STRESS)
        seven = pe.proof(dict(STRESS, verifications_per_proof=500))
        self.assertEqual(seven["proofs_per_block"], 7)
        self.assertEqual(seven["verifications_per_block"], 3_500)
        self.assertEqual(seven["public_bytes"] - one["public_bytes"], 6 * 1_310_720)
        self.assertFalse(seven["fits"])

    def test_binding_bytes_are_inputs(self):
        wide = pe.proof(changed(account_bytes=32, key_identity_bytes=64, transaction_hash_bytes=64))
        self.assertEqual(wide["binding_bytes"], 160)
        self.assertEqual(wide["public_bytes"], 350 * (2 * 160 + 2) + 1_638_400 + 13)

    def test_a_large_proof_can_break_the_fit(self):
        # The largest proof that fits is the headroom plus the stated proof size.
        for inputs, limit in ((pe.INPUTS, 5_305_908), (STRESS, 5_045_100)):
            exact = pe.proof(dict(inputs, verification_proof_bytes=limit))
            self.assertTrue(exact["fits"])
            self.assertEqual(exact["headroom_bytes"], 0)
            self.assertFalse(pe.proof(dict(inputs, verification_proof_bytes=limit + 1))["fits"])

    def test_proof_capacity(self):
        self.assertEqual(pe.public_capacity("proof"), 21_923)
        self.assertEqual(pe.public_capacity("proof", STRESS), 10_500)
        # A capacity is never more than fits: one more transaction overflows.
        for inputs in (pe.INPUTS, dict(STRESS, verifications_per_proof=100)):
            n = pe.public_capacity("proof", inputs)
            self.assertTrue(pe.proof(dict(inputs, public_per_block=n))["fits"])
            self.assertFalse(pe.proof(dict(inputs, public_per_block=n + 1))["fits"])


class Document(unittest.TestCase):
    def test_command_line_prints_the_table(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(pe.main([]), 0)
        self.assertIn("1,306,900 (modeled)", out.getvalue())
        self.assertIn("350 total per block", out.getvalue())
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(pe.main(["--historical"]), 0)
        self.assertIn("13,069,000 (modeled)", out.getvalue())
        self.assertIn("historical stress workload", out.getvalue())
        self.assertIn("not yet established", out.getvalue())

    def test_document_quotes_the_computed_table(self):
        text = DOC.read_text(encoding="utf-8")
        for line in (pe.report() + "\n" + pe.report(STRESS)).splitlines():
            if line.startswith("| raw") or line.startswith("| signature"):
                with self.subTest(line=line):
                    self.assertIn(line, text)
        for heading in ("## Raw encoding", "## Signature replaced by a proof", "## What is not yet established"):
            self.assertIn(heading, text)
        self.assertIn("python3 benchmarks/scale/public_encoding.py", text)
        self.assertEqual(labels.check_text(text), [])


if __name__ == "__main__":
    unittest.main()
