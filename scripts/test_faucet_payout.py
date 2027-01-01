import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import faucet_payout as payout


SENDER = "0x" + "2" * 40
RECIPIENT = "0x" + "1" * 40
TX_HASH = "0x" + "f" * 64
BLOCK_HASH = "0x" + "e" * 64
CONFIG = {
    "faucet_test_address": RECIPIENT,
    "faucet_sender_address": SENDER,
    "faucet_daily_hour": 0,
    "faucet": "https://faucet.example.com/test-faucet",
    "rpc_endpoints": ["https://rpc.example.com"],
    "faucet_rpc_origin": "https://wallet.example.com",
}


class PayoutCheckTest(unittest.TestCase):
    def setUp(self):
        folder = self.enterContext(tempfile.TemporaryDirectory())
        self.folder = Path(folder)
        self.config = CONFIG
        self.rpc = self.enterContext(patch.object(payout, "rpc"))
        self.request = self.enterContext(patch.object(payout, "request"))
        self.enterContext(patch.object(payout.time, "sleep"))
        self.enterContext(patch.object(payout.time, "monotonic", side_effect=range(0, 900)))
        self.rpc.side_effect = self.rpc_result

    def rpc_result(self, url, ip, method, params, timeout, origin):
        if method == "eth_blockNumber":
            return "0x100"
        if method == "eth_getTransactionCount":
            self.assertEqual(params, [SENDER, "pending"])
            return "0x6"
        if method == "eth_getBlockByNumber" and params == ["0x101", True]:
            return {"hash": BLOCK_HASH, "transactions": [self.transfer]}
        if method == "eth_getTransactionReceipt" and params == [TX_HASH]:
            return {"status": "0x1", "blockHash": BLOCK_HASH}
        return None

    @property
    def transfer(self):
        return {
            "hash": TX_HASH, "from": SENDER, "to": RECIPIENT,
            "value": hex(payout.PAYOUT_WEI), "nonce": "0x6",
        }

    def run_check(self):
        payout.faucet_paid_check(self.config, self.folder, lambda _: "192.0.2.1")
        return json.loads((self.folder / "faucet-daily.jsonl").read_text())

    def test_timeout_still_checks_receipt_and_records_payment(self):
        self.request.return_value = payout.Reply(curl_exit=28, timing={"total_s": 195.0})
        row = self.run_check()
        self.assertTrue(row["ok"])
        self.assertEqual(row["status"], 0)
        self.assertEqual(row["outcome"], "paid_without_request_hash")
        self.assertEqual(row["curl_exit"], 28)
        self.assertEqual(row["timing"], {"total_s": 195.0})
        self.assertEqual(json.loads(row["answer"]), {"transactionHash": TX_HASH})
        self.assertEqual(row, self.run_check())
        self.request.assert_called_once()
        self.assertEqual(self.request.call_args.args[3], payout.PAYOUT_TIMEOUT)

    def test_lost_http_body_still_checks_receipt(self):
        self.request.return_value = payout.Reply(status=200, curl_exit=18)
        self.assertTrue(self.run_check()["ok"])

    def test_gateway_timeout_still_checks_receipt(self):
        self.request.return_value = payout.Reply(status=504, curl_exit=0)
        self.assertTrue(self.run_check()["ok"])

    def test_earlier_pending_payment_cannot_confirm_new_payment(self):
        with patch.object(type(self), "transfer", {**self.transfer, "nonce": "0x5"}):
            self.request.return_value = payout.Reply(curl_exit=28)
            row = self.run_check()
        self.assertFalse(row["ok"])
        self.assertEqual(row["outcome"], "unconfirmed")
        self.request.assert_called_once()

    def test_unrelated_sender_cannot_confirm_payment(self):
        with patch.object(type(self), "transfer", {**self.transfer, "from": "0x" + "3" * 40}):
            self.request.return_value = payout.Reply(curl_exit=28)
            self.assertFalse(self.run_check()["ok"])

    def test_connection_failure_cannot_confirm_payment(self):
        self.request.return_value = payout.Reply(curl_exit=7)
        row = self.run_check()
        self.assertFalse(row["ok"])
        self.assertEqual(row["outcome"], "request_unavailable")
        self.assertEqual(self.rpc.call_count, 2)

    def test_reported_transaction_must_match_receipt(self):
        different = "0x" + "a" * 64
        self.request.return_value = payout.Reply(
            status=200, body=json.dumps({"transactionHash": different}), curl_exit=0,
        )
        self.assertFalse(self.run_check()["ok"])

    def test_interrupted_submission_is_observed_without_a_second_post(self):
        self.request.side_effect = InterruptedError
        with self.assertRaises(InterruptedError):
            self.run_check()
        self.assertEqual(len(list(self.folder.glob("faucet-attempt-*.json"))), 1)
        row = self.run_check()
        self.assertTrue(row["ok"])
        self.assertTrue(row["resumed"])
        self.request.assert_called_once()

    def test_interrupted_observation_keeps_the_reported_hash(self):
        different = "0x" + "a" * 64
        self.request.return_value = payout.Reply(
            status=200, body=json.dumps({"transactionHash": different}), curl_exit=0,
        )
        with patch.object(payout, "find_receipt", side_effect=InterruptedError):
            with self.assertRaises(InterruptedError):
                self.run_check()
        row = self.run_check()
        self.assertFalse(row["ok"])
        self.assertTrue(row["resumed"])
        self.assertEqual(row["status"], 200)
        self.request.assert_called_once()

    def test_incomplete_legacy_log_record_is_preserved_separately(self):
        path = self.folder / "faucet-daily.jsonl"
        earlier = '{"day":"2000-01-01","ok":true,"t":0}'
        fragment = '{"day":'
        path.write_text(earlier + "\n" + fragment)
        self.request.return_value = payout.Reply(curl_exit=28)
        payout.faucet_paid_check(self.config, self.folder, lambda _: "192.0.2.1")
        old, new = path.read_text().splitlines()
        self.assertEqual(old, earlier)
        self.assertTrue(json.loads(new)["ok"])
        self.assertEqual(path.with_suffix(".incomplete").read_text(), fragment + "\n")

    def test_http_rejection_does_not_look_like_payment(self):
        self.request.return_value = payout.Reply(status=429, curl_exit=0)
        row = self.run_check()
        self.assertFalse(row["ok"])
        self.assertEqual(row["outcome"], "http_rejected")
        self.assertEqual(self.rpc.call_count, 2)

    def test_baseline_unavailable_does_not_request_payment(self):
        self.rpc.side_effect = None
        self.rpc.return_value = None
        row = self.run_check()
        self.assertFalse(row["ok"])
        self.assertEqual(row["outcome"], "baseline_unavailable")
        self.request.assert_not_called()


class CurlMetadataTest(unittest.TestCase):
    def test_curl_exit_and_timing_are_captured_on_timeout(self):
        result = subprocess.CompletedProcess(
            [], 28, "\n000 195.000 0.025 0.092 0.000", "",
        )
        with patch.object(payout.subprocess, "run", return_value=result) as run:
            reply = payout.request("https://faucet.example.com/", "192.0.2.1", {}, 195)

        self.assertEqual(reply.status, 0)
        self.assertEqual(reply.curl_exit, 28)
        self.assertEqual(reply.timing["total_s"], 195)
        self.assertEqual(reply.timing["connect_s"], 0.025)
        self.assertEqual(reply.timing["tls_s"], 0.092)
        self.assertEqual(reply.timing["first_byte_s"], 0)
        command = run.call_args.args[0]
        self.assertEqual(command[command.index("--max-time") + 1], "195.000")
        self.assertEqual(run.call_args.kwargs["input"], "{}")


if __name__ == "__main__":
    unittest.main()
