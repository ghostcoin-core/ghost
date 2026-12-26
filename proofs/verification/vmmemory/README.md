# Ghost VM memory expansion and gas

This check runs after [vmstack](../vmstack/README.md) in the same isolated build. From this directory, use a new work directory whose sibling `vmstack` contains the checked stack modules.

```sh
python3 -B project.py "$NODE" "$BUILD/vmmemory"
python3 -B check.py "$BUILD/vmmemory"
```

## Theorems

The 22 Ghost instructions with memory-size callbacks include loads and stores, copies, logs, the data hashing fee, both creation instructions, four call variants, RETURN and REVERT. `MemRows` checks their complete callback index sets against the stack projection and proves that the stack gate supplies every operand. `instruction` in `MemGrowth` joins those bounds to the charge and resize result.

* For an offset and positive length, the required endpoint is their sum. A zero length ignores even a 256-bit offset. MCOPY uses both regions. A call uses the larger of its independently checked input and output endpoints. `MemRanges` proves the overflow and rounding rules against those definitions.
* `MemCost` proves the exact charge difference using the previous high-water mark. For `w` words the cumulative price is `3*w + floor(w*w/512)`. The first quadratic increment occurs at word 23. The biggest permitted request is 137,438,953,440 bytes or 4,294,967,295 words. Its total charge is 36,028,809,887,088,637 gas. The next word would overflow the uint64 square. Cost probes at this boundary perform arithmetic only.
* `MemDynamic` checks the other dynamic charges under the established size bound. These include copy and log costs, warm or cold access, init code limits, call transfer and account creation. `MemForward` handles both the call's temporary cold debit and the EIP-150 limit on forwarded gas, including the underfunded path where ordinary natural subtraction would give a different intermediate result.
* `correct` in `MemProof` proves that entry to the handler is equivalent to the expansion cap, the init-code rule and sufficient funding. It gives the exact memory, remaining gas and forwarded amount. The size overflow error occurs precisely when static gas was paid and the required endpoint exceeds `2^64 - 32`. Requests above the expansion cap but still representable after rounding fail as out of gas. `minimum` proves that the bill excluding forwarded gas suffices, leaves zero, and every smaller budget fails for an otherwise eligible request.
* On a failed charge no resize occurs. A dynamic error can still leave the frame's cost cache ahead of its byte length. `MemShort` proves that a callback started with enough gas for the static and cold debits but insufficient gas for its base returns the temporary cold debit and retains the updated cost cache. Its computed child quote never reaches the handler. The readiness invariant is preserved on successful steps only. `MemGrowth` proves the old contents are preserved, growth appends zeroes, and every nonempty requested span fits. `MemSequence` proves that expansion charges across successful requests telescope to the cost of the final peak allocation. Other charges, forwarded gas and intervening budgets are kept separate.

## Correspondence and checks

The source extractor reuses the Ghost Go table projection in a temporary build, verifies both stack outputs and projects the memory callbacks, guards and gas constants. The checker verifies the exact theorem inventory and standard Lean axiom allowlist. Deliberately changed sources must be rejected by named checks or produce specific altered Lean definitions which falsify previously true decisions.

The compiled overlay observes real interpreter frames before a target operation and stops at handler entry. Its memory sizing, charging and resize code runs unchanged. The 134 comparisons include exact funding, one gas short, retained memory, cold calls and width boundaries. All 28 observed failed charges that updated the cache kept the old byte length. Another 39 samples compare the standalone cost helper.

An unwrapped program runs at 1,000, 106 and 105 gas. `MemProgram` executes the same bytes using the stack interpreter and these memory rules. Two MSTORE8 operations, an overlapping MCOPY and RETURN produce 736 checked bytes. The 106-gas cost includes 70 for expansion, 12 for the memory operations' other charges and 24 for PUSH instructions. The 105-gas run fails.

## Scope

The proofs assume the selected 64-bit Ghost profile and an admitted stack, starting from a new frame or a previous successful charge with aligned storage and the correct cached cost. Host warmth and account emptiness are observations. The model assumes that allocation succeeds, that separate handler or host actions preserve the frame's allocation length and cost cache, and that primitive integer, slice and stack operations have the stated semantics. It relies on the reviewed Go translation, compiler and toolchain. Compiled comparisons are finite. General handler contents, child execution, post-call refunds, error unwinding, tracers, alternative forks and whole-program Go equivalence remain outside this result.
