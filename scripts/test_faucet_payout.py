import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import faucet_payout as payout


CONFIG = {
    "faucet_test_address": "0x" + "1" * 40,
    "faucet_daily_hour": 0,
    "faucet": "https://faucet.example.com/test-faucet",
    "rpc_endpoints": ["https://rpc.example.com"],
    "faucet_rpc_origin": "https://wallet.example.com",
}


class PayoutCheckTest(unittest.TestCase):
    def run_check(self, reply, balances):
        with tempfile.TemporaryDirectory() as folder:
            with (
                patch.object(payout, "request", return_value=reply) as request,
                patch.object(payout, "balance", side_effect=balances) as balance,
                patch.object(payout.time, "monotonic", side_effect=range(0, 120, 3)),
                patch.object(payout.time, "sleep"),
            ):
                payout.faucet_paid_check(CONFIG, folder, lambda _: "192.0.2.1")
                # A later invocation on the same day must never send a duplicate.
                payout.faucet_paid_check(CONFIG, folder, lambda _: "192.0.2.1")
            path = Path(folder) / "faucet-daily.jsonl"
            return json.loads(path.read_text()), request, balance

    def test_timeout_still_checks_balance_and_records_payment(self):
        reply = payout.Reply(curl_exit=28, timing={"total_s": 195.0})
        row, request, balance = self.run_check(
            reply, [0, None, 0, payout.PAYOUT_WEI],
        )
        self.assertTrue(row["ok"])
        self.assertEqual(row["status"], 0)
        self.assertEqual(row["curl_exit"], 28)
        self.assertEqual(row["timing"], {"total_s": 195.0})
        self.assertEqual(row["balance_after_wei"], payout.PAYOUT_WEI)
        self.assertEqual(request.call_count, 1)
        self.assertEqual(request.call_args.args[3], payout.PAYOUT_TIMEOUT)
        self.assertEqual(balance.call_count, 4)

    def test_lost_http_body_still_checks_balance(self):
        row, request, _ = self.run_check(
            payout.Reply(status=200, curl_exit=18), [15, 15 + payout.PAYOUT_WEI],
        )
        self.assertTrue(row["ok"])
        self.assertEqual(row["curl_exit"], 18)
        request.assert_called_once()

    def test_gateway_timeout_can_follow_submission(self):
        row, request, _ = self.run_check(
            payout.Reply(status=504, curl_exit=0), [15, 15 + payout.PAYOUT_WEI],
        )
        self.assertTrue(row["ok"])
        request.assert_called_once()

    def test_unconfirmed_payout_is_never_retried(self):
        row, request, balance = self.run_check(
            payout.Reply(curl_exit=28), [0] + [1] * 14,
        )
        self.assertFalse(row["ok"])
        self.assertEqual(row["outcome"], "unconfirmed")
        self.assertEqual(row["balance_after_wei"], 1)
        self.assertGreater(balance.call_count, 1)
        request.assert_called_once()

    def test_successful_reply_still_requires_balance_increase(self):
        tx_hash = "0x" + "f" * 64
        row, _, _ = self.run_check(
            payout.Reply(status=200, body=json.dumps({"transactionHash": tx_hash}), curl_exit=0),
            [payout.PAYOUT_WEI, 2 * payout.PAYOUT_WEI],
        )
        self.assertTrue(row["ok"])
        self.assertEqual(json.loads(row["answer"]), {"transactionHash": tx_hash})

    def test_http_rejection_does_not_look_like_payment(self):
        row, request, balance = self.run_check(
            payout.Reply(status=429, curl_exit=0), [0],
        )
        self.assertFalse(row["ok"])
        self.assertEqual(row["outcome"], "http_rejected")
        request.assert_called_once()
        balance.assert_called_once()

    def test_baseline_unavailable_does_not_request_payment(self):
        row, request, _ = self.run_check(payout.Reply(), [None])
        self.assertFalse(row["ok"])
        self.assertEqual(row["outcome"], "baseline_unavailable")
        request.assert_not_called()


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
