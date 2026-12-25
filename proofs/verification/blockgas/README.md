# Gas from reservation to the header

[BlockGasStep](BlockGasStep.lean) checks the block gas pool for every
admitted transaction type. An account or binding reserves the full limit
before execution. Its unused gas, including any refund, returns to the
pool. A revert with a receipt still consumes the net amount. A reveal,
bundle or policy action consumes its fixed reservation. A public root
uses zero gas.

[BlockGasTrace](BlockGasTrace.lean) proves a necessary and sufficient
condition for a successful gas trace of arbitrary length, given ready
handlers. Each request must fit **before** returning unused gas. A block
with a net charge below its limit can still run out of gas at an earlier
reservation. For any such successful trace the credit guard cannot
overflow, each cumulative receipt fits a 64-bit word, and the gas left
plus the sum of receipt charges equals the initial limit.

[BlockGasImport](BlockGasImport.lean) passes the calculated cumulative
values to the [processor](../processor/README.md). For every matching
fresh [import](../importer/README.md) reaching a write request, the header
gas equals the sum of the individual charges. A different total prevents
the write request. This includes the empty block.

## Reproduce

Run `scripts/check-protocol.sh --imports` from the repository root.
An optional last argument gives the local node repository. The runner
builds the imported objects in a fresh directory before this package.

- [The extractor](project.go) translates the pool comparison operators
  and the native receipt charges. It checks the initial pool, amount and
  status fields, reservation, refund, binding call and cumulative updates
  in the selected Go syntax trees. Six edits must fail extraction. Three
  more must change the projection and fail a Lean boundary case.
- [The Go overlay](record_test.go) records 135 pool and account gas helper
  observations and 24 native receipt constructions, including totals at
  the unsigned limit. The receipt fixtures exercise the constructor
  directly with synthetic transaction metadata. No transaction is submitted.
- [The cases](BlockGasCases.lean) check those observations, a mixed trace
  and an earlier short reservation. Ten false claims must be rejected.

The model takes per-transaction gas limits, account gas remaining after
refund, and handler outcomes as observations. It requires a return no
larger than the original reservation. The transaction list and gas limit
must match the block. The proof does not derive VM execution, prove the
Go translation or compiler, or claim a failed handler undoes earlier
writes or restores the pool.
