# Daily faucet payout check

The payout check uses a testnet address reserved for monitoring. It reads
the balance, requests one payout, and verifies that the same public RPC
reports an increase of at least 10 test GHOST. A missing HTTP response or
upstream error can follow submission, so the check still polls for the
balance increase. An ambiguous payment is never retried in the same
daily run.

The payout request allows 195 seconds for receipt latency. The check then
allows up to 45 seconds for the balance to appear. The daily log records
curl's exit code, HTTP status, connection timing, TLS timing, and time to
first byte when available.

Put [`faucet_payout.py`](../scripts/faucet_payout.py) on the monitor's
Python import path. Import `faucet_paid_check` from it and replace the
monitor's daily payout call with `faucet_paid_check(cfg, state_dir, public_ip)`.
Use the existing state directory and public DNS resolver. The configuration
provides the faucet URL, test address, daily hour, RPC endpoints, and the
wallet origin in `faucet_rpc_origin`. Run the check from a single scheduler.
When setting the scheduler's timeout, allow for DNS, the initial balance
query, payout, and observation, plus any other work in that invocation.

Run the offline fixtures used in CI.

```sh
python3 -B -m unittest discover -s scripts -p test_faucet_payout.py
```
