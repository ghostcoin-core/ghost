"""Run one daily payout check for a testnet address reserved for the monitor."""

import datetime as dt
import fcntl
import json
import os
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import urlsplit
from zoneinfo import ZoneInfo


PAYOUT_TIMEOUT = 195
OBSERVE_TIMEOUT = 45
RPC_TIMEOUT = 5
POLL_INTERVAL = 3
MAX_RECEIPT_BLOCKS = 64
PAYOUT_WEI = 10 * 10**18
PACIFIC = ZoneInfo("America/Los_Angeles")


@dataclass(frozen=True)
class Reply:
    status: int = 0
    body: str = ""
    curl_exit: int | None = None
    timing: dict | None = None
    error: str | None = None


def request(url, ip, payload, timeout, headers=()):
    """Capture curl's status and timings even if the response could not be read."""
    if not ip:
        return Reply(error="no_public_dns_answer")
    hostname = urlsplit(url).hostname
    command = [
        "curl", "--disable", "--silent", "--show-error", "--max-time", f"{timeout:.3f}",
        "--resolve", f"{hostname}:443:{ip}",
        "--header", "Content-Type: application/json",
        "--data-binary", "@-",
        "--write-out",
        "\n%{http_code} %{time_total} %{time_connect} %{time_appconnect} %{time_starttransfer}",
    ]
    for header in headers:
        command.extend(("--header", header))
    command.extend(("--url", url))
    started = time.monotonic()
    try:
        result = subprocess.run(
            command, input=json.dumps(payload), capture_output=True, text=True,
            errors="replace", timeout=timeout + 1, check=False,
        )
    except subprocess.TimeoutExpired:
        return Reply(timing={"elapsed_s": time.monotonic() - started}, error="process_timeout")
    except OSError:
        return Reply(timing={"elapsed_s": time.monotonic() - started}, error="curl_unavailable")

    body, _, trailer = result.stdout.rpartition("\n")
    timing = {"elapsed_s": time.monotonic() - started}
    try:
        status, total, connect, tls, first_byte = trailer.split()
        status = int(status)
        timing.update(
            total_s=float(total), connect_s=float(connect), tls_s=float(tls),
            first_byte_s=float(first_byte),
        )
    except ValueError:
        return Reply(curl_exit=result.returncode, timing=timing, error="missing_curl_metadata")
    return Reply(status, body, result.returncode, timing)


def rpc(url, ip, method, params, timeout, origin):
    reply = request(
        url, ip, {"jsonrpc": "2.0", "id": 1, "method": method, "params": params},
        timeout, headers=(f"Origin: {origin}",),
    )
    if reply.curl_exit != 0 or reply.status != 200:
        return None
    try:
        return json.loads(reply.body)["result"]
    except (KeyError, TypeError, ValueError):
        return None


def hex_int(value):
    try:
        return int(value, 16)
    except (TypeError, ValueError):
        return None


def transaction_hash(reply):
    try:
        value = json.loads(reply.body)["transactionHash"]
    except (KeyError, TypeError, ValueError):
        return None
    if isinstance(value, str) and re.fullmatch(r"0x[0-9a-fA-F]{64}", value):
        return value
    return None


def replace_state(path, contents):
    # Replace complete files under a separate lock so interruption cannot leave
    # an unreadable daily log or partially recorded submission.
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            if path.exists():
                os.fchmod(stream.fileno(), path.stat().st_mode & 0o777)
            stream.write(contents)
            stream.flush()
            os.fsync(stream.fileno())
            os.replace(temporary, path)
            directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
            try:
                os.fsync(directory)
            finally:
                os.close(directory)
        finally:
            temporary.unlink(missing_ok=True)


def daily_records(path):
    if not path.exists():
        return []
    valid = []
    incomplete = []
    for line in path.read_text().splitlines():
        try:
            json.loads(line)
            valid.append(line + "\n")
        except ValueError:
            incomplete.append(line + "\n")
    if incomplete:
        archive = path.with_suffix(".incomplete")
        old = archive.read_text() if archive.exists() else ""
        replace_state(archive, old + "".join(incomplete))
        replace_state(path, "".join(valid))
    return valid


def find_receipt(read_rpc, attempt, expected_hash):
    """Observe a new transfer from the payout account without sending again."""
    start = attempt["head"] + 1
    next_height = start
    deadline = time.monotonic() + OBSERVE_TIMEOUT

    def read(method, *params):
        remaining = deadline - time.monotonic()
        if remaining <= 0.01:
            return None
        return read_rpc(method, list(params), min(RPC_TIMEOUT, remaining))

    while time.monotonic() < deadline and next_height < start + MAX_RECEIPT_BLOCKS:
        block = read("eth_getBlockByNumber", hex(next_height), True)
        if block is not None:
            incomplete = False
            for tx in block["transactions"]:
                nonce = hex_int(tx["nonce"])
                if not (
                    tx["from"].lower() == attempt["sender"]
                    and (tx["to"] or "").lower() == attempt["recipient"]
                    and hex_int(tx["value"]) == PAYOUT_WEI
                    and nonce is not None and nonce >= attempt["pending_nonce"]
                    and (expected_hash is None or tx["hash"].lower() == expected_hash.lower())
                ):
                    continue
                receipt = read("eth_getTransactionReceipt", tx["hash"])
                if receipt is None or receipt.get("blockHash") != block["hash"]:
                    incomplete = True
                elif receipt.get("status") == "0x1":
                    return tx["hash"]
            if not incomplete:
                next_height += 1
                continue
        time.sleep(min(POLL_INTERVAL, max(0, deadline - time.monotonic())))
    return None


def check_attempt(cfg, attempt_path, public_ip):
    address = cfg["faucet_test_address"].lower()
    sender = cfg["faucet_sender_address"].lower()
    rpc_url = cfg["rpc_endpoints"][0]
    rpc_host = urlsplit(rpc_url).hostname
    rpc_ip = public_ip(rpc_host)

    def read_rpc(method, params, timeout=RPC_TIMEOUT):
        return rpc(rpc_url, rpc_ip, method, params, timeout, cfg["faucet_rpc_origin"])

    reply = Reply()
    resumed = attempt_path.exists()
    if resumed:
        try:
            attempt = json.loads(attempt_path.read_text())
        except ValueError:
            return reply, "attempt_record_unreadable", None, resumed
        reply = Reply(**attempt.get("reply", {}))
        if attempt["sender"] != sender or attempt["recipient"] != address:
            return reply, "attempt_configuration_changed", None, resumed
    else:
        head = hex_int(read_rpc("eth_blockNumber", []))
        nonce = hex_int(read_rpc("eth_getTransactionCount", [sender, "pending"]))
        if head is None or nonce is None:
            return reply, "baseline_unavailable", None, resumed
        attempt = {"head": head, "pending_nonce": nonce, "sender": sender, "recipient": address}
        faucet_url = cfg["faucet"].rstrip("/") + "/"
        faucet_host = urlsplit(faucet_url).hostname
        faucet_ip = rpc_ip if faucet_host == rpc_host else public_ip(faucet_host)
        replace_state(attempt_path, json.dumps(attempt))
        reply = request(faucet_url, faucet_ip, {"address": address}, PAYOUT_TIMEOUT)
        submitted_hash = transaction_hash(reply)
        attempt["reply"] = {
            "status": reply.status, "curl_exit": reply.curl_exit,
            "timing": reply.timing, "error": reply.error,
        }
        attempt["transaction_hash"] = submitted_hash
        replace_state(attempt_path, json.dumps(attempt))
    if reply.error == "no_public_dns_answer" or (reply.status == 0 and reply.curl_exit in (5, 6, 7)):
        return reply, "request_unavailable", None, resumed
    if reply.curl_exit == 0 and 400 <= reply.status < 500 and reply.status != 408:
        return reply, "http_rejected", None, resumed

    expected_hash = attempt.get("transaction_hash")
    tx_hash = find_receipt(read_rpc, attempt, expected_hash)
    outcome = "unconfirmed"
    if tx_hash:
        outcome = "paid" if expected_hash else "paid_without_request_hash"
    return reply, outcome, tx_hash, resumed


def faucet_paid_check(cfg, state_dir, public_ip):
    """Append a daily result compatible with the uptime monitor's hourly reader."""
    now = dt.datetime.now(PACIFIC)
    if not cfg.get("faucet_test_address") or now.hour < cfg["faucet_daily_hour"]:
        return
    day = now.date().isoformat()
    folder = Path(state_dir)
    path = folder / "faucet-daily.jsonl"
    with (folder / "faucet-daily.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        records = daily_records(path)
        if any(json.loads(line)["day"] == day for line in records):
            return
        reply, outcome, tx_hash, resumed = check_attempt(
            cfg, folder / f"faucet-attempt-{day}.json", public_ip,
        )
        row = {
            "day": day,
            "t": int(time.time()),
            "ok": tx_hash is not None,
            "status": reply.status,
            "answer": json.dumps({"transactionHash": tx_hash}) if tx_hash else "",
            "outcome": outcome,
            "curl_exit": reply.curl_exit,
            "timing": reply.timing,
            "request_error": reply.error,
            "resumed": resumed,
        }
        records.append(json.dumps(row) + "\n")
        replace_state(path, "".join(records))
