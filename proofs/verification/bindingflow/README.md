# Public roots through account settlement

Run `scripts/check-protocol.sh --settlement <node-repository>` at the repository root. The runner checks [ordinary settlement](../blocksettlement/README.md) first. Both stages use the same fresh build. The grouped stage compares the checked module sources before reusing their objects.

## Model

A successful public root (type `0x56`) precedes a nonempty list of plain binding transfers (type `0x57`). The root produces a receipt without consuming execution gas. Each transfer has an empty payload and access list, an ordinary recipient without code, and no refund.

- [Orders](BindingOrder.lean) use the same chain, payer, nonce, recipient, amount, gas and scheme fields for the observed message digest and the ledger. [Coverage](BindingCoverage.lean) matches each root position to its live registry key and charge. Given the payment bridge's verifier assumption, the same position also selects the corresponding checked payment and wire row.
- [Nonce order](BindingNonce.lean) counts prior sends by that payer, including when other accounts intervene. [The ordered check](BindingStream.lean) uses that uniqueness to match each observed digest at its own position. It is equivalent to looking up the digest by order and walking the root list.
- [Processing](BindingQueue.lean) connects the claimed list, root-time scan and per-transaction consumption. [Receipt order](BindingReceipts.lean) relates a successful import to cumulative gas, logs, receipt commitment and bloom. A disagreement with the checked post-state or receipt observations stops publication.
- [Gas and balances](BindingGas.lean) apply the affordability and reservation gates to each intermediate state. [Finalization](BindingFinal.lean) proves that the ending public balance sum plus burned fees equals the starting sum plus the supplied block reward. The escrow book and slots do not change.
- [Saved balances](BindingCached.lean) materialize the tracked accounts between steps. Restoring the saved values gives the original state for every address, including untracked addresses. Replaying with these values preserves both the outcome of all funding checks and the final state.

An ordinary binding uses 42,024 gas. A permitted rescue scheme adds 512. The model gives an upper bound of 713 ordinary transfers in 30,000,000 gas. A payment may need a higher initial reservation than its final charge. Payload size, proving, block propagation and other work can also limit throughput.

## Evidence and limits

[The Go comparison](record_test.go) uses the existing isolated public-root test fixture. Two accounts register in the first block. The second block holds 1, 2, 6, 9 or 713 payments. The cases include a recipient who later sends, repeated payers, self-transfers, a payment to the beneficiary, unused gas and a capped tip. The reader checks canonical import, transaction and receipt roots, bloom, state root, ordered receipts, key records, balances and nonces. A separate candidate with 714 payments fails at the gas gate and leaves the previous head unchanged.

[The projection](project.py) checks the pinned sources and observation digest, then emits Lean inputs. [Small cases](BindingEvents.lean) remain in the repository. The large witness is regenerated in the build directory. The kernel checks the complete 713-payment witness and [its capacity result](BindingCapacity.lean), including 714 receipts, 29,963,112 gas used and 36,888 left. [Readback](BindingEvidence.lean) connects the observed fields to the modeled accounts, fees and receipt order. The checks use kernel reduction and inspect the reported axioms.

The fixture supplies header acceptance and a test verifier. The general payment theorem is conditional on the existing verifier and signature observations. The model treats digests, receipt encodings and matching header fields as observations. It assumes valid transaction shapes, consistent addresses, a stable registry for these transfers, a complete account list, sufficient word bounds and successful database operations. The internal network reward is an input. Other message types and contract execution, arbitrary Go programs, proof generation, crashes and concurrent writes are outside this profile.
