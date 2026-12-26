# Ghost VM stack and bytecode dispatch

This package checks the block-zero Ghost opcode profile in the ordinary Go interpreter on a 64-bit host. It complements the gas and frozen policy proofs by checking how the interpreter uses the operand stack and the program counter.

Run from this directory with the pinned node sources, Go dependencies and Lean 4.24.0 available locally. The work directory must be new. There are no prerequisite proof packages.

```sh
python3 -B project.py "$NODE" "$WORK"
python3 -B check.py "$WORK"
```

## Results

* `VMRows` checks all 256 byte values in opcode order, including 146 defined instructions and 110 invalid entries. `VMEffects` folds the actual access lists to compute input requirements and resulting depths independently of the declared limits. `VMData` proves index bounds, the exact effect of DUP and SWAP on a bottom-first stack, and safety of every prefix of an allowed trace.
* `VMGate` proves the priority of frozen opcode checks, underflow, overflow and frozen external-address checks, including the error fields. At depth at most 1,024, the declared interval is exactly the interval where the trace respects all stack bounds. Its minimum input is sufficient and necessary. Every projected gas and memory stack read is in range on admission. The upper limit for an instruction that shrinks the stack can exceed 1,024. The largest reachable input also respects the incoming frame bound.
* `VMPush` proves the fetched bytes, big-endian value, right zero padding and 256-bit bound of a PUSH, including a truncated immediate. `VMScan` characterizes sequential instruction boundaries. `VMBytes` and `VMPacked` show that the first-byte OR, conditional following-byte writes and extra aligned zero bytes implement exactly that marking from a zero-filled bitmap. The proof covers every supported chunk width, every bit alignment, all allocated write indices and the read index for an in-range destination.
* `VMBranch` uses the packed bytes to characterize accepted JUMP destinations. It excludes JUMPDEST inside a payload, handles the counter wrap at destination zero and proves that JUMPI falls through on a zero condition. `VMRun` proves by induction from an empty frame that a continuing step preserves instruction alignment and the depth bound. Each step has its declared depth change. `VMWindow` proves that deeper words below the declared input are untouched, and that 256-bit inputs remain 256-bit when observed results also fit. PC pushes its own index. A step beyond the end fetches STOP. A terminal instruction has no continuing successor.
* `VMChecks` compares compiled observations with the model, including 16 full bitmap samples. The checker verifies the theorem inventory, permits only the standard three Lean axioms and requires each deliberately false claim to fail for the expected reason.

## Source correspondence

`project.py` checks 20 file digests and rebuilds `VMTable`, `VMRules` and `VMObserved` in isolation. `project.go` reads the Go AST, including the Ghost activation profile, instruction tables and updates, handler stack accesses, memory and dynamic gas callbacks, opcode masks and dispatch predicates. It checks the spelling and order of the relevant source operations before normalizing them. Examples include the repeated LOG topic pops, the two PUSH1 paths, generated DUP and SWAP handlers and callbacks with forwarded stack reads. Altered inputs must either fail the matching source check or generate a specific changed Lean module whose baseline witness becomes false.

A temporary Go test overlay executes the original handlers with zero operands at both reachable depth boundaries. A local table wrapper records the handler result before another instruction can consume it. The test also checks the internal and test network profiles’ limits and uses unwrapped runs with no remaining opcode gas for 92 underflow, 68 overflow, 25 early frozen and three paired external-address cases. Other tests exercise all 32 rearrangements with distinct input words, 132 immediate cases and seven complete jump programs. The compiled bitmap comparisons cover 4,752 truncated or complete prefixes and 8,712 adjacent PUSH pairs at every alignment, including bytes after the end of the code.

## Scope

These are theorems about a source-linked Lean model. They rely on the reviewed AST interpretation, Go and Lean toolchains and agreement of primitive stack and byte operations with their models. Finite interpreter runs check that link. They do not establish compiler equivalence.

The frame proof assumes stable code with `length + 32 < 2^63`, a correct analysis cache, no mutating tracer and the selected Ghost profile without extra instructions. Input words are natural-number labels. Arithmetic, cryptographic and host results, external-address permissions and continuing execution are observations. The proof concerns the projected stack accesses, their prefixes and successful frame progression. It does not prove gas cost, memory content, host effects, every error path, execution of nested frames or termination.
