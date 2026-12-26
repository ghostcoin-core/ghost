# Ordinary public account gas and fees

This package covers non-blob Ghost account calls (`0x52`) with EIP-1559
and EIP-3529 active, a nonnegative block base fee, and `NoBaseFee` off.
The input is an ordinary message entering the fee checks with the other
admission conditions met. All monetary amounts use the smallest account
unit. The block gas pool and the ledger's escrow pool are separate.

## Proven results

- [Prepayment](Prepayment.lean) characterizes the fee and gas gate.
  The sender must cover `limit × cap + value` within one 256-bit word.
  The debit is `limit × min(cap, base + tip)`. An unsuccessful gate
  leaves both balance and block gas pool unchanged.
- [Settlement](Settlement.lean) proves the exact largest allowed refund.
  For gas `left` immediately after the call, `gross = limit − left` and
  `refund = min(counter, floor(gross / 5))`. The receipt charges
  `gross − refund`. The sender receives `(left + refund) × price`,
  the beneficiary receives `charged × min(tip, cap − base)`, and
  `charged × base` leaves circulation. These three amounts sum to the
  original debit. The proofs bound the products and gas counters and
  preserve the sum of cumulative receipt gas and the remaining block pool.
- [RetainedGas](RetainedGas.lean) allows intervening operations covered
  by the existing [ledger relation](../chain/Moves.lean) from the
  prepaid state. Given its initial supply bound, backing, and distinct
  holder list containing the parties, `retained` proves conservation
  including retired fees, and `creditWords` bounds both balance credits.
  Retirement records the base fee in the mathematical ledger. The node
  leaves that amount uncredited.
- [PublicCall](PublicCall.lean) and [GasOutcome](GasOutcome.lean)
  specialize to calls where the only retained balance effect inside
  execution is the top-level value transfer on success. `balanceAt`
  proves the change at each address even if the sender, recipient and
  beneficiary coincide. `accountStep` turns the upfront debit, call,
  refund and tip into ledger steps and preserves the receipt budget.
  With a restored zero refund counter, REVERT charges only consumed
  gas. An exceptional interpreter halt that exhausts the gas charges
  the full limit. Neither failure retains the value transfer. A sender
  receiving its own tip therefore loses only the base fee on failure.

A failed call with a receipt differs from a rejected transaction. An
intrinsic gas shortfall occurs **after** purchase and leaves the debit and
reservation in the working state. A statement-checker error explicitly
returns the full reservation to the gas pool. Both paths produce no
receipt. These local results make no claim that the transition itself
undoes all changes on rejection.

## Correspondence and checks

From the repository root, use the [verification tools](../README.md)
and a local checkout of the [pinned node](../../../webapp/test/e2e/NODE_COMMIT).

```sh
work=$(mktemp -d)
python3 -B proofs/verification/gasfees/project.py /path/to/ghost-node "$work/gasfees"
python3 -B proofs/verification/gasfees/check.py "$work/gasfees"
```

[project.py](project.py) checks 15 file digests. [project.go](project.go)
parses selected Go expressions and checks the order of key operations
from message conversion through receipt creation. It regenerates
[GasRules](GasRules.lean) byte for byte. Ten edits to temporary Go
copies must change the generated rules or stop the projection.

The [test overlay](record_test.go) runs 25 signed transaction cases
against an in-memory state with the Ghost test profile and an isolated
genesis label. It reads gas and the counter before refund, records actual
debits and credits, and repeats each case with an unwrapped StateDB
through `applyTransaction`. It compares receipts, gas, balances, storage
and nonce across the two paths. Two additional constructed messages test
the fee width checks. Extreme gas pools and fee bids are arithmetic
fixtures without any claim about admissible block headers.

[GasDifferential](GasDifferential.lean) checks all [observed rows](GasObserved.lean)
against [predictions](GasTrials.lean). Clearing eight slots gives a
counter of 38,400 against 123,792 gross gas, so 24,758 is returned
and 99,034 charged. Clearing two slots then reverting restores the
counter to zero and charges 93,762 gas.

[check.py](check.py) checks 44 named Lean results and their dependencies
using the repository's standard axiom policy. It requires ten false
claims to fail and recompiles the settlement proof against the old
one-half refund cap to verify rejection. A standalone run builds the
ledger imports. An integrated run can supply the already checked ledger
objects in the work directory before invoking `check.py`.

## Scope of the evidence

The mapping from Go expressions and guarded branches to Lean, Go
compilation, state operations, and the VM's call and snapshot semantics
are trusted. The proofs take intrinsic gas, the halt, remaining gas
bounded by the limit, and the counter at settlement as inputs. The
compiled cases check these inputs on selected paths. The package does
not derive them for arbitrary bytecode or prove general VM execution,
authentication, block validity, storage persistence, or other transaction
types.
