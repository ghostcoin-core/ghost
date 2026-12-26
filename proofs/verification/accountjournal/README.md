# Account changes across a call snapshot

An ordinary account call pays for gas and increments its nonce before
taking the EVM snapshot. A failed call rolls back tentative writes. The
node still refunds remaining gas and credits the beneficiary. A caller
can hold an earlier snapshot that also covers those payments.

## What Lean checks

[The earlier rollback proof](../rollback/README.md) starts at individual
journal edits. This package starts at `StateDB` setters. It reuses the
revision search result and adds the balance write paths, live and deleted
objects, cache records, account lifecycle and the fee call sequence.

- [Writes](AccountWrites.lean) and [inverse operations](AccountReverse.lean)
  prove that every supported write leaves all earlier rewinds available.
  A reset restores the previous object, first destruction marker,
  pending and dirty membership, account and storage caches, and their
  origin entries. A present nil account origin differs from a missing key.
- [History](AccountHistory.lean) proves equality with independently saved
  full copies for any finite interleaving of writes, snapshots, restores
  and finalization. A restore consumes its target and every newer revision
  even with equal journal positions. Fresh identifiers keep increasing.
  Invalid identifiers map to the node's panic outcome.
- [Lifecycle](AccountLifecycle.lean) distinguishes a live replacement
  carrying the prior balance from recreation after deletion, which starts
  at zero. Destruction clears the amount and leaves the object live until
  finalization. The restricted variant requires an object created in this
  transaction. Direct setter checks do not establish opcode availability.
- [Touches](AccountTouches.lean) and [counts](AccountDirties.lean) prove
  the retained multiplicity of each dirty account. Adding zero to an empty
  object touches it. Subtracting zero can still create a missing object.
  At address 3 each explicit extra increment survives the corresponding
  journal rewind. Repeated touches are covered at arbitrary lengths.
- [Payments](AccountPayment.lean) and [fees](AccountFees.lean) connect
  the balance additions and subtractions to [the gas ledger](../gasfees/README.md).
  For an eligible, ordinary public account call with a covered, bounded
  initial supply, `transactionAccounts` recovers the ledger at every address,
  including coincident sender, recipient and beneficiary. On success the
  model allows the transfer and refund-counter increments. On failure the
  tentative writes can be any list of the modeled operations. An initially
  zero refund counter returns to zero. The payer nonce increment remains.
- [Call order](AccountOrder.lean) proves that expanding the fee procedure
  into the ordered StateDB operations gives the same result.
  [Enclosing rollback](AccountOuter.lean) proves a restore to the caller's
  earlier revision also cancels the fee settlement and nonce increment.

## Reproduce

With Lean 4.24.0, the project Go toolchain and `NODE` pointing at an archive
of the [selected revision](../../../webapp/test/e2e/NODE_COMMIT), run from
this directory

```sh
work=$(mktemp -d)
python3 -B project.py "$NODE" "$work/accountjournal"
python3 -B check.py "$work/accountjournal"
```

[The runner](project.py) pins 15 source files. [The extractor](project.go)
parses selected Go statements and generates [account rules](AccountRules.lean)
and [call rules](AccountCalls.lean), checking the expected bodies or
ordered operations for the remaining branches. The runner requires each
of 31 source changes to alter the projection or fail its checks.
[The proof checker](check.py) rebuilds the changed destruction-marker
condition and checks rejection in both reset cases. It checks 100 named
results against the project axiom allowlist and rejects 20 false claims.
Standalone runs build the ledger imports. The integrated run reuses the
freshly checked `gasfees` objects.

[Compiled state traces](record_test.go) cover 75 checkpoints on each
of the hash and path trie backends, including four invalid restores.
For two cache scenarios the test commits and reopens the trie over the
same in-memory store and checks balances, nonces, code and storage.
[Compiled calls](record_fee_test.go) observe 76 operations from eight
signed account transactions and their outer rollbacks. Clearing a storage
slot exercises ordinary return, REVERT and exceptional halt. Each outer
rollback must recover the initial root. [Lean compares](AccountChecks.lean)
the observed writes and intermediate values with the projections.

## Limits

The theorems assume faithful projection and compilation, successful
stable reads, independent account keys, well-formed caches and value copies
that are not mutated through aliases. Account origin, code and stored map
contents use equality labels. A missing row has no associated cache or
dirty-set entry. Inputs use node word widths and non-overflowing revision
and dirty counters. The ordinary call profile assumes EIP-161, EIP-1559
and EIP-3529, excludes precompiles, and takes interpreter outcomes and
remaining gas as inputs. The package covers the listed StateDB operations.
Other journal kinds, bytecode execution, full transaction admission,
storage trie internals and crash recovery remain outside these theorems.
