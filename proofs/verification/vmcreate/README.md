# One CREATE or CREATE2 through public receipt settlement

Run in this directory with Lean 4.24.0, Go and a local checkout of the pinned node. Use a fresh work directory.

```sh
python3 -B project.py "$NODE" "$BUILD/vmcreate"
python3 -B check.py "$BUILD/vmcreate"
```

A shared run can place this stage after [vmflow](../vmflow/README.md) and its dependencies. The checker accepts matching Lean sources and compiled objects from trusted fresh sibling stages. It rebuilds missing dependencies from source. The two compiled overlays run only the creation test.

## What the proofs cover

This package uses the two opcodes that the ordinary frame table excludes. It keeps the much narrower state assumptions of this creation profile separate from that table. A public, already admitted transaction calls an existing contract with zero outer value. The contract attempts at most one creation, with any endowment it can fund. The initializer may produce code, revert or fail. Neither program performs additional persistent writes, account reads or external calls.

* `rows`, `next` and `gasGate` connect both active rows to the actual three or four stack operands, program counter advance, memory region and debit. The charge is 32,000 plus two or eight gas per rounded word and the expansion charge. The checks include the 49,152-byte initialization limit and the distinct overflow and affordability outcomes.
* `prepare` proves that the supplied initializer bytes come from the funded memory span. The host receives the remaining gas less its floor-divided one-sixty-fourth. `gasReturn` accounts for the returned gas and proves a strict decrease of at least 32,000 gas in the parent.
* `hostRun` distinguishes insufficient balance and exhausted nonce from collision and entry. The first two preserve the gas grant, nonce and access status. A collision consumes the grant after incrementing the creator nonce and warming the destination. The successful and failed constructor branches follow the same pre-snapshot ordering.
* `initRun`, `initComplete` and `initEffects` reuse the executable VM to run the constructor from the request, with empty calldata. The empty-code host shortcut has no VM events. `codeGate` and `codeDebit` prove the size and leading-byte checks, 200 gas per stored byte and the debit bound. Only a revert exposes bytes to RETURNDATA. Success places the opaque destination on the stack. A failure places zero there.
* `execute` and `settle` apply to any completed simulation under their stated bounds. They link every attempt and fee to the pre-dispatch machine, enforce event locations, bound step counts and telescope actual instruction charges including exceptional gas loss. The public gas proof carries those charges through the capped refund, pool, receipt and fee split.
* `journal` derives nested journal commands from the attempt and parent exit. The projection covers creator balance and nonce, target presence, balance, nonce and code label, and target access. A failed constructor reverts its account setup and transfer. A failed parent restores the original journal and live revisions, even after successful deployment. `conserved` proves that combined creator and destination balances are preserved. `replay` connects the compiled transaction traces to these commands and the observed columns for any matching valid initial journal.

## Correspondence

The projector checks 48 node source pins, regenerates the eight VM tables and rules, and checks the normalized Go bodies of the two instructions, the creation host, address callback routing, balance transfer and selected state operations. Four changed parameters invalidate Lean claims. Sixteen additional source controls check specific handler and journal changes. The reused snapshot, fee and intrinsic extractors add 31 controls. The checker verifies the 62-result inventory, the standard axiom allowlist and the negations of 60 false claims.

The Go overlay calls the actual `core.applyTransaction` on 56 synthetic account messages, split evenly between the two instructions. It records 645 parent dispatches and 40 constructor callbacks with 176 nested dispatches. Lean independently executes both programs, then compares the recorded PC, opcode, stack depth and top, gas, initializer bytes, value, optional salt, raw return, exit and remaining gas. The comparison also includes receipt status, charged and cumulative gas, pool, payer and beneficiary balances, creator and destination balances and nonces, destination code bytes and presence after database commit and reopening, and target warmth before commit. The overlay also checks that the creator code, transaction index, sender nonce and empty log set agree.

The cases include pre-funded, empty, occupied and prewarmed destinations, insufficient balance, nonce overflow, malformed stack depth, oversized input, dynamic and constant gas failures, exact and one-short deployment budgets, a rejected leading byte, reverted and failed constructors, and parent rollback. Eight initially successful deployments have a failing parent. A preliminary execution supplies the destination when the test needs to prepare that account. For early refusals without an address callback, the overlay reads an unrelated untouched marker.

Eight more direct Go host calls exercise runtime lengths 24,575 through 24,577 and the exact and one-short deposit boundaries. Go checks every returned and stored byte. `codeBoundary` replays the two pushes and proves the final RETURN produces exactly the specified number of zero bytes, then checks the host result, gas, stored length, nonces, presence and warmth. These eight calls do not exercise transaction settlement.

## Limits

This is a source-linked Lean model with finite compiled comparisons. The proof assumes the reviewed translation, the pinned launch rules, a mutable non-frozen frame, no external abort, ordinary Go word widths and sufficient allocation. The host depth is below the call limit. The creator, destination, sender and fee beneficiary are distinct and outside native handlers. The creator and destination observations must match the entry state. Destination starting storage is empty, balances fit the node representation and access-list setup is consistent.

Address derivation, code identity and hashing are opaque. Occupancy assumes the node's code label distinguishes nonempty code from the two non-code labels. Journal code labels are supplied consistently. The proof concerns the visible state and rollback projection. It abstracts zero-value touches and internal edit counts and assumes successful database operations. The comparison reopens an in-memory database. It does not cover crash recovery, authentication, signature checks, transaction admission before the synthetic message, block validity or general concurrent execution.

`passive` restricts both programs to local memory, calldata, code and return-data operations, word-stack manipulation, gas and size queries, STOP, RETURN, REVERT and INVALID. The parent can additionally invoke the creation instructions. The simulation is partial outside the profile. The correspondence theorem requires a completed simulation with at most one attempted creation. The model does not execute deployed code later in the same transaction or model other calls, policy handlers, self-destruction or additional state effects.
