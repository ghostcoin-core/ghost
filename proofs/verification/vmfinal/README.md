# Public messages through storage finalization

Run this package from its directory with Lean 4.24.0, the pinned node checkout and a fresh build directory.

```sh
python3 -B project.py "$NODE" "$BUILD/vmfinal"
python3 -B check.py "$BUILD/vmfinal"
```

The standalone checker rebuilds the imported modules. In a trusted fresh build it can reuse objects from preceding package stages when their sources match. The [sibling call](../vmsiblings/README.md) and [state finalization](../statefinal/README.md) checks still run their respective concrete trials separately.

## What the proofs cover

Two deployed contracts share a block with a distinct payer and beneficiary. Public messages can vary calldata, access lists, gas limits and fee caps. Every transaction starts from the previous cursor. The only initial storage input is the pair of starting images. The [message evaluator](FinalMessage.lean) checks the public account gas gate, intrinsic amount including the 62,744 account surcharge, and the supported VM profile. It uses the gas remaining after purchase and intrinsic charging to replay ordinary zero-value CALL and STATICCALL visits to the same child. Execution witnesses specify local instruction counts. [Uniqueness](FinalComposition.lean) shows that accepted witnesses cannot change the replay for fixed messages and checkpoint choices.

* [Storage execution](FinalScript.lean) follows the VM edit tree including nested failed scopes. It uses the projected StateDB getters, writes and reverse replay of saved values. [Journal correspondence](FinalJournal.lean) proves the exact chronological storage changes for each owner, with interleaved changes to other addresses. No-op stores have no saved entry. Undo can leave a dirty map entry containing the restored value.
* [Dirty counts](FinalDirty.lean) determine whether a contract is selected for finalization. [Enclosing payments](FinalPayer.lean) prove that the separate payer's gas purchase and nonce update, gas return and beneficiary credit leave those entries and counts unchanged. The result uses the existing snapshot executor with arbitrary starting revision identifiers. The payment projection follows separate existing accounts and omits any unrelated empty-account touch. Nonce eligibility is an input to the public message path.
* [Physical finalization](FinalAccount.lean) uses those surviving changes to move dirty words to the pending layer. It supports the next transaction, intermediate root and a successful commit with reopen. [Readback](FinalViews.lean) relates the parent and peer VM storage to both getters for every key and either modeled read source. A failed parent leaves both logical storage images unchanged.
* [History](FinalHistory.lean) composes any finite accepted list. It preserves the block gas pool, accounts for cumulative gas, the refund limit, log offsets, the beneficiary credit and the base fee burn. [Continuity](FinalContinuity.lean) identifies the original and current cells at the start of each following transaction with its predecessor's readback. Every executed store in that transaction has the same original for its key, including stores inside scopes that later revert. The transaction starts with a fresh refund counter, transient storage and frame logs.
* [Receipt totals](FinalSummary.lean) relate the ordered VM results to the observations. [Kernel replay](FinalChecks.lean) and [the final checkpoint](FinalEvidence.lean) verify the compiled history, including final balances and the storage cache contents after reopen.

## Compiled comparison

The [Go overlay](record_test.go) passes seven preconverted public account messages through the real `applyTransaction` with one EVM and one gas pool. Both the hash and path trie schemes use temporary Pebble directories. The fixture commits and reopens the initial state, processes three messages, computes an intermediate root, processes four more, commits, closes the database and reopens the resulting root. It requires identical output on the two schemes. The [probes](probe.go) observe both getters, dirty and pending maps for slots 0, 1 and 2, saved journal values, the dirty counts and the reset of refund, journal and revisions. Probing can populate the origin cache. The comparison observes values and excludes cache-hit timing.

The [recorded rows](FinalObserved.lean) contain 390 parent and 539 child dispatches, 14 zero-value CALLs, 27 executed stores, 10 surviving storage entries and 10 logs. They include parent revert, parent exception, child revert and child exception, repeated and no-op writes, clearing and restoring values. The separate sibling trials exercise STATICCALL. The block segment consumes 878,341 gas and leaves 1,621,659 in its pool. The sender and beneficiary end with 40,338,350 and 3,513,393 units. The burn is 6,148,387. Reopened parent slots read 88, 7 and 0. The peer slots read 11, 13 and 0.

The [projector](project.py) checks source pins, the existing VM and storage projections, processor and journal ordering, and modified Go source controls. The [checker](check.py) verifies 73 named results and their reported axioms, the inverted storage no-op guard and 52 false claims.

## Boundaries

These are proofs of the accepted Lean projection. Its correspondence with Go rests on pinned sources, selected method checks, extracted rules and finite compiled observations. The messages start after conversion. Authentication, external cancellation, policy changes, unmodeled native calls, changing code, deeper dynamic call trees, value transfers, account creation or destruction and concurrent execution are outside this profile. No rejected input is treated as an accepted failed receipt. The model assumes the selected launch rules, matching context inputs, sufficient allocation, bounded unmodeled machine fields and no additional changes to the two contracts. Hashes and identifiers are opaque. Storage commit assumes a successful write and a faithful reopen of its image. The proof does not establish disk crash recovery or general Go equivalence.
