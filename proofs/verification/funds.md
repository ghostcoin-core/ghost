# Where a committed coin goes

For a sequence that starts with one funded deposit and follows its
change, [fromDeposit](CashChain.lean) gives this equality in wei.

```text
debit at deposit = payouts + producer tips + retired fees + remaining change
```

The debit is the drop in the sender's balance across the deposit itself.
The deposit increases the private incoming total by that amount. A
later payout back to the sender counts as a new credit. A failed call,
a call rolled back by its parent and a refused retry contribute zero.
The series takes all retained withdrawals in the selected sequence.
Each must spend the previous change after the first. The theorem does
not assign someone else's withdrawal to this coin.

## Connecting the entries

Run `scripts/check-spend-once.sh --openings` as in the
[opening guide](openings.md). The check has three parts.

1. [BackedInput](BackedInput.lean) matches the deposit's encoded
   fingerprint and amount to the first input using two paths to the
   same root at the recorded position. [Connected](CashChain.lean)
   requires a corresponding link from each change output to the next
   input. Both use the [membership proofs](Change.lean) and local
   binding assumptions. A matching balance alone is insufficient.
2. [Money](Money.lean) reads account balances and the two shared
   counter words from the journal model. [Postings](Postings.lean)
   defines the money edits in each retained phase, including phases
   with no money effect. Each addition uses the balance left by the
   previous phase. This matters if the recipient also earns the tip.
   [Solvent](Solvent.lean) proves the additions fit in 256 bits under
   the initial bounds and admission conditions below.
3. [Books](Books.lean) reconciles the resulting journal with the
   ordinary accounting model. `allAccounts` gives an equality for
   any address. `hiddenAccount` connects the change in the shared
   reserve to deposits and the debits of the retained uses.
   `commonBook` preserves the sum of the observed public balances,
   private reserve and retired amount. This part allows unrelated
   ordinary operations, including both data purposes.

A data deposit locks the fixed reserve. A successful release or
revocation removes it once. Neither pays a recipient. The tip goes to
the producer, and the fee burn and forfeited balance are counted as
retired. The [opening check](openings.md) distinguishes the two events.

## What the examples check

[CashCases](CashCases.lean) uses the sample payment and change packets
with a modeled deposit, a failure, a discarded payment, a retained
payment, a duplicate attempt and a spend of the change. The receiver
also earns both tips. Of the original 10^18 wei, 940114056467570416
reach that account and 59885943532429584 are retired. The directions,
amounts and fee inputs are fixed for this example. The [deposit check](deposits.md) supplies
the corresponding membership evidence and applies the general series
theorem to this journal. The runner also replaces the combined credit
with just the tip in a temporary copy. Lean must reject the posting
even with the final balance assertions removed.

For an implementation check, the node's `TestRealProofOrdinaryAlternatives`
and `TestRealProofDataAlternatives` exercise the ordered credits and
read the balances after applying signed examples. Run the two fixture
commands from the [opening guide](openings.md) at node revision
`72861b7548e3f5b9a841ae8c9d5059ac38056416`. These tests run separately
from the pinned source projection.

## Conditions

- The [journal conditions](journal.md) apply. The selected calls,
  account addresses, deposit values, fee inputs and positions must be
  faithful to execution. The [source checks](project-journal.go)
  cover the node's balance accessors, arithmetic calls and journal
  restoration. `Posted` still requires the exact ordered projection
  of all balance and counter writes of each retained call. The proof
  assumes correct account lookup, integer primitives, storage and
  execution of the checked source.
- The observed addresses form a finite list without duplicates,
  covering each retained sender debited, recipient and producer.
  Initially outgoing does not exceed incoming, incoming fits a word
  and observed balances plus reserve plus retired value fit a word.
  Each deposit is funded and has room in the incoming counter. Each
  reveal meets the fee rule and has a covered private debit.
- The root and position evidence must come from the chosen tree and
  history. The statement and binding premises of the opening check
  still apply. Inclusion, finality and the authenticity of the initial
  state require separate evidence.
- This is a projection of ordinary deposit and reveal calls. External
  gas charges, rewards, minting, unrelated balance changes, escrow
  and other transaction formats are outside it. It cannot establish
  total issuance or the supply of a live network.
