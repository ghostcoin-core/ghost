# Daily faucet payout check

The payout check records the chain head and the faucet account's pending
transaction count before requesting a payment to a dedicated testnet
address. It verifies a successful receipt for a new transfer from the
configured faucet account to that address. A missing HTTP response or
upstream error can follow submission, so the check still looks for a
receipt. If interrupted, it resumes receipt checks from the saved
attempt without submitting a second payout that day. When the faucet returns
a transaction hash, the receipt must match it, including after a restart.
Without that hash, the result records a new payment to the test address
without claiming the HTTP request was acknowledged.

The payout request allows 195 seconds for receipt latency. The check then
allows up to 45 seconds to look for a matching receipt in the first 64
blocks after the recorded head. The daily log records curl's exit code,
HTTP status, connection timing, TLS timing, and time to first byte when
available.

Put [`faucet_payout.py`](../scripts/faucet_payout.py) on the monitor's
Python import path. Import `faucet_paid_check` from it and replace the
monitor's daily payout call with `faucet_paid_check(cfg, state_dir, public_ip)`.
Use the existing state directory and public DNS resolver. The configuration
provides the faucet URL, test address, daily hour, RPC endpoints, the faucet's
public account in `faucet_sender_address`, and the wallet origin in
`faucet_rpc_origin`. Use the public RPC served by the faucet's own node
so the pending transaction count includes transfers the faucet has submitted.
When setting the scheduler's timeout, allow for DNS, the initial RPC reads,
payout, and observation, plus any other work in that invocation.

Run the offline fixtures used in CI.

```sh
python3 -B -m unittest discover -s scripts -p test_faucet_payout.py
```
