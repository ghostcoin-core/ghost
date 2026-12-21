# What keeps grouped reveals in order?

A batch has eight slots. A root has 29 slots for batches. The final
shrink has one slot for a root. A short group still uses the same circuit.
The [result for each reveal](BindOrder.lean) connects those three layers
to a list presented for verification.

## What Lean checks

* [The slot constraints](ActiveWires.lean) force a prefix of ones followed
  by zeros. A wire is allowed to be an extension element. The proof uses
  the zero product law to derive that it is zero or one.
* [The loop](ActiveExecution.lean) removes the whole inactive suffix
  without changing either count or digest. Each active child carries
  the required binding, contributes its complete list, and contributes
  its length exactly once. The count stays below the characteristic
  throughout the calculation.
* [The parent checks](ChildLinks.lean) force each active child index to
  equal its slot and each starting digest to agree with the preceding
  state. The layer result concatenates the children in slot order.
* [The pipeline](OrderedBatches.lean) bounds the result at 232 entries.
  The checked count and final digest are those of the ordered list.
  If the node supplies the same count and final digest from the same
  starting point, the two folds agree. Under the explicit binding
  assumption for those two folds, every presented entry at every
  position is the corresponding verified leaf with the common binding.

The list is a list of public inputs. Repeated public inputs count once
per occurrence. This theorem imposes no all-distinct rule or minimum
size. Separate node rules govern acceptance, spent markers, skips and
the [gas limit](../bundle/README.md).

## Implementation checks

Run the [opening check](../openings.md#run-the-check). In both isolated
builds [the projection](../project-layers.rs) checks every arithmetic
row and wire connection in the active-bit and sum builders for all 41
possible length settings over the three capacities. Lean compares the
masks, lengths and row counts with [the emitted schedules](LayerEquations.lean).
The test also exercises public ports, selection and absorption at every
batch position and every active length, including zero. It checks all
nine lanes against the native running digest using synthetic vectors.

[The example](NonemptyLayer.lean) constructs two batches with three
active entries, 27 inactive root slots and a final shrink. It uses
integer arithmetic and decimal digits to make the order observable.
For these digits [the last check](LayerExamples.lean) proves binding
directly. This example uses no cryptographic primitive.

## Limits

This is a mathematical model of layer composition. It assumes sound
child verification on the supplied tag, index and public values, the
listed field laws, faithful public input encoding, and correct execution
of the projected checks. The digest condition is local to the compared
inputs. It is an assumption for the production hash. The proof covers
neither its cryptographic strength nor the full recursive verifier.

The parent loop, the mapping of public ports and the choice of shrink
capacity are reviewed against pinned source. The check stops on changes
to the layer interface, circuit builder or aggregation loop. The model
does not compile or translate those Rust functions into Lean.
