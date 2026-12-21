# Can the wallet still use a finished reveal?

A proof takes time. Its fee can still work when the next block belongs to
a different fee window. For a quote from the current window, the rest of
that window and the following four blocks all recognize the fee on the
same history. The including block must still be covered. After that, the
number can recur if another window has the same price.

## Checked properties

- [NextPrice](NextPrice.lean) compares the two integer formulas for the
  next base fee. It checks the one-unit minimum rise, rounded fall,
  odd block gas limits, and 128-bit bounds. When the gas target is at
  least 2,500, even an odd limit with a full block fits the single growth
  step. The native word proof uses a gas limit at most 30,000,000 and
  parent base fee below 2^96.
- [Agreement](Agreement.lean) and [WalletPrice](WalletPrice.lean) connect
  the browser and native decisions to the [node fee model](../bundle/README.md).
  A recognized fee needs the current or immediately previous quote and
  enough to pay for the including base fee. The split sums to the fee.
  The native client additionally enforces its class maximum, including
  the data reserve. The browser comparison is for coins.
- [Reuse](Reuse.lean) bounds the history reference and the remaining slots.
  The page's initial wait signal is advisory. A later check of the actual
  fee decides whether a finished proof is still priced for the next block.
  The window lookup is at most seven parent links back, independent of
  absolute height.

## Comparison with the implementations

Run `bash scripts/check-ledger.sh /path/to/node-checkout` from the repository
root. The [projection](project.py) pins the source files. A temporary
[Go test](record_test.go) runs the actual next-base, window and cover logic
on 4,914 choices of candidate and class, with repeated prices and both
valid and invalid offers. [The native comparison](client.rs) runs the
client's actual fee functions on decoded tuples for all those choices.
[The browser](browser.mjs) checks all 2,457 coin cases. [PriceChecks](PriceChecks.lean)
also compares 78 selected decisions, including the number of ancestor
reads. [The checker](check.py) requires five false examples to fail.

The fixtures isolate fee decisions. Their synthetic header links carry no
proof of mining or valid transition history. The theorems assume the
readers have the same available, valid headers and parameters. The
browser uses exact integer heights up through the required additions.
The model states the necessary range conditions explicitly. A quoted
fee alone guarantees neither inclusion nor ownership, and a quote on
a discarded branch does not establish a price on a replacement branch.
