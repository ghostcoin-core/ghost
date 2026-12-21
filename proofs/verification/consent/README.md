# What can the page submit after a wallet prompt?

A wallet response is only one input to submission. The page retains the
original request and checks a snapshot of the returned bytes. At the page's
default limits the maximum gas expense of one accepted commit is 0.01
SPECTER. The amount being committed is additional.

## Checked decisions

- [CommitCost](CommitCost.lean) checks the gas estimate plus 63,256, the
  500,000 gas limit, priority cap, gas price, total expense, remaining
  balance and available next nonce. For any actual usage and price within
  the signed limits, the resulting debit fits the observed balance. Even
  the worst allowed sum fits in 128 bits.
- [CheckPayment](CheckPayment.lean) relates each accepted snapshot and
  reported identifier to the verifier output for those bytes, chain and
  genesis. The sender and nine account fields must match, including
  destination, data, amount and the empty access list. The theorem assumes
  a faithful verifier. It does not prove the signature algorithm.
- [Submission](Submission.lean) checks the six connection observations, the
  request at each observation, and the exact bytes passed to submission.
  A change observed at one of those checks blocks a send. A lost reply
  permits a lookup by the locally verified identifier. The modeled function
  submits at most once per invocation, regardless of that lookup. An
  inconsistent reply cannot replace the identifier. Continuing to the
  receipt check does not establish inclusion.

## What runs

From the repository root run `bash scripts/check-ledger.sh /path/to/node-checkout`.
[The projection](project.py) checks the source digests, runs the browser's
actual submission function with [local callbacks](capture.mjs) and compiles
the Rust request and field comparisons with [typed fixtures](fields.rs).
The tests include exact limits, one extra unit, cancellation at the last
callback, reuse of a response buffer and a missing reply. The comparison
rejects a changed sender and each individually changed account field.
[ApprovalExamples](ApprovalExamples.lean) computes the submission, lookup,
retained identifier presence and continuation decisions for all 26
[recorded cases](SubmissionRows.lean). [The checker](check.py) requires six
deliberately false claims to fail.

The model projects the completed function onto these observable outcomes.
It assumes the request and signer inputs, copied buffers, execution of the
connection checks, a response or handled error and honest execution of the
client. Some early exits occur at different points in the model. The
fixtures supply the verifier's public output and replace the network.
No real wallet or account is used. The cap is the default for this page.
It says nothing about a different wallet, multiple invocations, final
block selection or a later reorganization.
