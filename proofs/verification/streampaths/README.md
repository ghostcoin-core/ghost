# Reusing a saved coin path

For an ordered sequence of leaves, [the fold](SiblingFold.lean) computes the
same root as an explicit tree padded to the chosen depth. For each retained
entry, [freezing](Retained.lean) returns the sibling at every level and a
path that reconstructs the returned root. Reading the root can populate
the cache without changing the retained paths.

For a single selected coin, [resumeReplay](ResumeReplay.lean) starts with
a valid frontier and the 32 siblings just returned by the freeze operation.
Restoring that selection with the original leaf succeeds. Continuing both
states with the same sequence of operations gives the same return codes,
root reads, count, final root and selected path. This includes rejected
appends. [The capacity checks](StreamLimit.lean) include the last valid
position and refusal once the tree is full.

The [projection](project.py) checks the native Rust source and the shared
frontier definitions. The [driver](driver.rs) compares the compiled stream
against explicit tree layers on 390 batches and 517 resumed suffixes. It
also checks cache reuse, refusals and a compressed full-tree fixture.
Run `scripts/check-protocol.sh --clients` to replay the comparisons and
the changed-source and false-claim controls.

The parent function and ordered leaves are inputs. The proof covers the
specified stream operations. It assumes a correct starting frontier and
does not establish the source of the leaves, settlement of a block or
correctness of the Rust compiler.
