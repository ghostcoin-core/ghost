# Receipt trie verification

The Rust client computes transaction and receipt roots from block-order
inputs. For RLP integer keys, indices 1 through 127 precede index zero.
Indices at least 128 follow in numeric order. The client visits this order
by rank and borrows the first value up front. It reuses one buffer for
encoded nodes.

## Checked properties

* [Keys](ReceiptKeys.lean) and [order](ReceiptOrder.lean) relate the
  client's 64-bit index encoding to the opening proof's integer bytes and
  nibble path. The opening's final 16 denotes termination. Each index
  occurs once, distinct keys have a differing nibble, and the input
  adapter calls remain in numeric order.
* [Intervals](ReceiptIntervals.lean) and [branches](ReceiptBranches.lean)
  compare the traversal with a full lexicographic sort. The shared prefix
  of the endpoints holds throughout each interval. The cursor emits
  the same 16 groups as filtering by each digit, in order, with no
  leftover paths or terminal value.
* [Construction](ReceiptBuild.lean) proves `sameRoot` for arbitrary
  input values, a common digest function and a common empty root, for
  counts at most 2^64. It compares two recursive models. The baseline
  uses Lean's merge sort and separate filters. The client uses ranks,
  runs and direct compact paths. The recursion bound is 19 levels.
  The answer is independent of the depth cutoff value.
* [Framing](ReceiptBuffer.lean) checks the header reservation and the
  parent update separately. Encodings shorter than 32 bytes are copied
  inline. Larger ones become a digest string. Lengths must fit in a
  64-bit word. [Receipt checks](ReceiptChecks.lean) characterize the root
  gate on captured bytes and preservation of all decoded topics,
  including the transition from two inline topics to a vector.
* [Scratch space](ReceiptSpace.lean) bounds logical bytes in the shared
  encoding buffer by `9072 + max(538, 29 + largest)` for a largest input
  value of `largest` bytes. This assumes 32-byte digests, one pending
  frame for each nonempty descent on an index key, and the stated
  bounds on prior branch slots and compact paths. Capacity growth,
  allocator overhead, stack, input slices, captured references and
  returned records are outside the bound.

## Reproduction and limits

Use a fresh output path with Lean 4.24.0 and the project's 64-bit Rust
toolchain. From this directory run the following commands.

```sh
work=$(mktemp -d)
python3 -B project.py "$work/receipttrie"
python3 -B check.py "$work/receipttrie"
```

The projector checks [the client source](../../../client/src/receipts.rs)
and the extracted definitions in [Leaf](../Leaf.lean),
[Receipt](../Receipt.lean) and [PositionStep](../PositionStep.lean).
It compiles selected Rust functions with a recording hash interface.
Each distinct input byte string receives a distinct token within a trace.
The materialized test trie and client traversal must match in encoded
bytes and recorded inputs. The [Lean examples](ReceiptExamples.lean)
check 28 index keys, 42 rank positions, 20 headers, 16 compact paths,
eight complete roots, four internal intervals and eight topic lists.
Ten additional block sizes are compared in Rust. The checker requires
75 named kernel results, 14 rejected claims and rejection of six
compiled source variants.

These finite comparisons connect the source to the models. Compiler and
runtime behavior, successful allocation, valid immutable inputs, the
hash implementation, receipt decoding outside the modeled checks, and
the authority of the header root remain assumptions. This package
establishes no transaction validity or block throughput claim.
