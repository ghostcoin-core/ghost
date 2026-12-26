# From Ghost bytecode to a public receipt

Run in this directory using Lean 4.24.0, Go and a local copy of the pinned node with its dependencies. Use a fresh work directory.

```sh
python3 -B project.py "$NODE" "$BUILD/vmflow"
python3 -B check.py "$BUILD/vmflow"
```

A common build can run [rollback](../rollback/README.md), [vmstack](../vmstack/README.md), [vmmemory](../vmmemory/README.md) and [vmcalls](../vmcalls/README.md) in order first. The checker can also reuse [gasfees](../gasfees/README.md), [txgate](../txgate/README.md) and [intrinsic](../intrinsic/README.md). It checks the Lean sources in trusted fresh sibling stages before reusing objects. Missing prerequisites are built locally from the same sources. The projector independently regenerates the VM, snapshot, fee and intrinsic rules.

## Results

The active launch table has 105 defined instructions in this executable model, 110 invalid bytes with explicit exceptional exit and 41 defined instructions outside the model. The selected instructions include the full PUSH, DUP and SWAP families, jumps, PC, gas, unsigned arithmetic and bit operations, calldata and code reads, memory including MCOPY, ordinary and transient storage, STOP, RETURN and REVERT. `supported` checks all instruction boundaries, even unreachable ones. PUSH payloads may contain any byte.

* `total` and `unique` prove termination and determinism, including for backwards jumps. For initial frame gas below 2^63 and code length plus 32 below 2^63, the number of dispatches is at most gas plus one. Every event occurs at a bytecode boundary with stack depth at most 1,024. This includes a possible implicit STOP beyond a truncated PUSH. Taken jumps require a JUMPDEST outside PUSH data. A zero JUMPI condition skips target validation.
* `paidStep` and `telescope` sum the tariffs from the state before each instruction. Memory and copy charges use the same inputs as the VM memory proof. SSTORE uses the original and current value, new value and access status. Continuing steps strictly reduce gas. REVERT preserves output and unused gas. An exceptional exit forfeits all remaining frame gas. Both failures restore the initial refund counter.
* `mirrorRun` follows the edits derived from the interpreter, including the distinct refund edits, slot warming and transient state. `journalResult` applies the journal algorithm to a snapshot, a value transfer and those edits. Success preserves the modeled recipient state. Failure restores the whole initial journal and prior live revisions, including when a dynamic calculator changed the counter before an unaffordable debit.
* `accountJournal` combines admission at the fee gate, intrinsic charges from actual input bytes, access list and account fee, execution, snapshot settlement and the receipt. The result links the charged gas plus the capped journal refund to the intrinsic amount plus the instruction charges. It also bounds the gas pool, accounts for cumulative gas and splits the prepayment into returned value, beneficiary reward and burn. The block gas bound is below 2^63. This theorem starts after non-gas validation, at the post-purchase and post-nonce journal state with two distinct existing accounts, sufficient recipient balance space and matching prepared storage.

## Correspondence and limits

The projector checks 46 source pins. It recovers the active operation table, checks handler bodies and selected processor expressions, and compares the regenerated definitions byte for byte. Five changed tables invalidate individual Lean claims. A further 28 changed handler and processor copies fail the expected source checks. The snapshot, fee and intrinsic stages run 31 source controls. The checker verifies the inventory of 94 results, the standard axiom allowlist and 41 false statements.

The compiled overlay supplies a synthetic already-admitted message and transaction metadata to the actual Go `applyTransaction` path. It creates no keys and exercises no authorization or signature checks. A passive tracer records PC, opcode, gas, stack depth and top, frame gas and output, exit reason and refund counter. Lean replays 48 calls with 262 dispatches and checks receipt status and gas, cumulative gas, pool, balances and 336 storage reads after commit and reopening using the in-memory database. The finite comparison includes the refund cap, an unfunded backwards loop, invalid targets, padded pushes, memory growth failures, warm and dirty writes, reverts and exceptional exits.

The proofs cover one ordinary, mutable, non-frozen account call with no external abort, child frames, precompile target, policy checks inside the frame or unverifiable host results. Code, input, initial storage and transfer amounts are assumed to have their ordinary Go representations and word widths. Code is nonempty for correspondence with the traced interpreter. The model treats empty code as one implicit STOP, while the Go host returns before dispatch. The proof assumes the reviewed Go translation, 64-bit host, arithmetic and slice primitives, successful allocation, stable code and the sibling models. It assumes a single execution epoch with no unjournaled mutation, state errors, account replacement or finalization during execution. Persistent database behavior and host implementation correctness beyond these observations require separate arguments.
