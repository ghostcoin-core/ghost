"""Run one daily payout check for a testnet address reserved for the monitor."""

import datetime as dt
import json
import re
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import urlsplit
from zoneinfo import ZoneInfo


PAYOUT_TIMEOUT = 195
OBSERVE_TIMEOUT = 45
BALANCE_TIMEOUT = 5
POLL_INTERVAL = 3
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


def balance(url, ip, address, timeout, origin):
    reply = request(
        url, ip, {"jsonrpc": "2.0", "id": 1, "method": "eth_getBalance",
                  "params": [address, "latest"]}, timeout, headers=(f"Origin: {origin}",),
    )
    if reply.curl_exit != 0 or reply.status != 200:
        return None
    try:
        return int(json.loads(reply.body)["result"], 16)
    except (KeyError, TypeError, ValueError):
        return None


def transaction_hash(reply):
    try:
        value = json.loads(reply.body)["transactionHash"]
    except (KeyError, TypeError, ValueError):
        return None
    if isinstance(value, str) and re.fullmatch(r"0x[0-9a-fA-F]{64}", value):
        return value
    return None


def faucet_paid_check(cfg, state_dir, public_ip):
    """Append a daily result compatible with the uptime monitor's hourly reader.

    Call serially from the monitor. The caller supplies its existing public DNS
    resolver and an address used exclusively by this check.
    """
    address = cfg.get("faucet_test_address")
    now = dt.datetime.now(PACIFIC)
    if not address or now.hour < cfg["faucet_daily_hour"]:
        return
    path = Path(state_dir) / "faucet-daily.jsonl"
    if path.exists():
        with path.open() as stream:
            if any(json.loads(line)["day"] == now.date().isoformat() for line in stream if line.strip()):
                return

    rpc_url = cfg["rpc_endpoints"][0]
    faucet_url = cfg["faucet"].rstrip("/") + "/"
    origin = cfg["faucet_rpc_origin"]
    rpc_host = urlsplit(rpc_url).hostname
    faucet_host = urlsplit(faucet_url).hostname
    rpc_ip = public_ip(rpc_host)
    before = balance(rpc_url, rpc_ip, address, BALANCE_TIMEOUT, origin)

    reply = Reply()
    outcome = "baseline_unavailable"
    after = None
    if before is not None:
        faucet_ip = rpc_ip if faucet_host == rpc_host else public_ip(faucet_host)
        reply = request(faucet_url, faucet_ip, {"address": address}, PAYOUT_TIMEOUT)
        if reply.curl_exit == 0 and 400 <= reply.status < 500 and reply.status != 408:
            outcome = "http_rejected"
        elif reply.error == "no_public_dns_answer":
            outcome = "request_unavailable"
        else:
            # A timeout, interrupted HTTP response or upstream error can follow
            # submission. Observe the balance without posting a second request.
            outcome = "unconfirmed"
            deadline = time.monotonic() + OBSERVE_TIMEOUT
            while (remaining := deadline - time.monotonic()) > 0.01:
                observed = balance(rpc_url, rpc_ip, address, min(BALANCE_TIMEOUT, remaining), origin)
                if observed is not None:
                    after = observed
                    if after - before >= PAYOUT_WEI:
                        outcome = "paid"
                        break
                time.sleep(min(POLL_INTERVAL, max(0, deadline - time.monotonic())))

    tx_hash = transaction_hash(reply)
    row = {
        "day": now.date().isoformat(),
        "t": int(time.time()),
        "ok": outcome == "paid",
        "status": reply.status,
        "answer": json.dumps({"transactionHash": tx_hash}) if tx_hash else "",
        "outcome": outcome,
        "balance_before_wei": before,
        "balance_after_wei": after,
        "curl_exit": reply.curl_exit,
        "timing": reply.timing,
        "request_error": reply.error,
    }
    with path.open("a") as stream:
        stream.write(json.dumps(row) + "\n")
