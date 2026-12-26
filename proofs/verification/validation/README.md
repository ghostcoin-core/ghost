# Block validation

[Body](Body.lean) and [Validation](Validation.lean) give necessary and
sufficient conditions for the selected node's two validator decisions.
They identify the first failing check even when several fail. The body
model distinguishes unknown and pruned parents, nil and empty withdrawal
lists, sidecar positions and the integer quotient used for blob gas.
It models 64-bit Go counters including wraparound. The corollary excluding
all blobs on a supported RandomX header assumes the total fits a signed
64-bit counter.

[SharedRead](SharedRead.lean) compares rereading both trees with
forwarding the two validated frontiers to the lookup reader. It preserves
every field and the first error, including a failure after reading only
one list, and therefore preserves the state validation result. This
assumes stable reads of one post-block state and models the decoded trees,
lists, root methods and digest results as observations. A successful
header read saves two logical frontier loads. A separate lookup still
loads its own trees. The compiled comparisons exercise snapshots, full
trees, each block record key, storage reads and ordered errors.

[Trees](Trees.lean) separates state validation from header presence.
State validation alone accepts absent fields, three matching base fields
or all seven matching fields. Any carried field requires a successful
local read. Once EIP-1559 is active, the RandomX presence check combined
with state validation requires all seven values to match.

## Reproduce

In this directory with the project's Go and Lean toolchains, set
`NODE` to an archive of the selected ghost-node commit and run

```sh
work=$(mktemp -d)
python3 -B project.py "$NODE" "$work"
python3 -B check.py "$work"
```

[The extractor](project.go) type-checks the node, recognizes the complete
validator statements and generates the check order, tree tables and gas
unit. It also checks the two relevant RandomX header guards and the uncle
rule. Flipping either of two Go comparisons must break the projection.
[The overlay](record_test.go) uses an in-memory chain with empty genesis.
It runs 26 body cases, 210 state cases and all 128 field-presence masks
under both header modes. Faults include their field or transaction index
where the node returns it. The [kernel comparisons](ValidationCases.lean)
check all 492 outcomes. Eight deliberately false Lean claims must fail.

## Scope

The bridge assumes the recognizer maps the checked Go fragments faithfully.
The proofs use observations from normally returning calls, including
database lookups, engine checks, receipt and trie calculations, policy
registration and post-execution roots. Numeric labels preserve equality
within each comparison. These results cover the projected decisions.
They leave the compiler, execution, cryptography, other header checks,
storage and block publication outside the proof. Synthetic inputs to
the generic validator include features the RandomX header rejects.
