# From grouped reveal bytes to a receipt

A private group has two orders to keep straight. The wire body starts with
version and chain and puts the marker before the root. The proof input
starts with chain and version, includes the genesis hash and statement
identifiers, puts the root first and ends with the binding digest.

[BundleEnvelope](BundleEnvelope.lean) recovers all 586 body bytes from
the corresponding 655-byte proof row. The route checks use the projected
ordinary reveal offsets with the type byte and individual proof omitted.
[BundleItem](BundleItem.lean) checks the recipient, amounts, marker,
root, change, encrypted note and lookup tag. Equal rows give equal
payment fields without assuming that arbitrary packets are equal.

[BundleCertificate](BundleCertificate.lean) and
[BundleNetwork](BundleNetwork.lean) combine the root decoder with the
recursive verifier model. Each position, even one the node later skips,
has a verified row in the same order and on the same chain. The group
binding checks chain and versions. Each individual statement carries
its own genesis domain. The node supplies the expected network.

[BundleFees](BundleFees.lean) selects the successful subsequence and
matches payment fees to the node's accepted fee windows.
[BatchReceipt](BatchReceipt.lean) proves that a locally selected group
replays with the same state given the same starting state and outcomes.
For the successful subsequence the sum of private inputs equals public
payouts plus private change, burns and tips. Skips pay nothing. Gas
reserves space for **every** body. At the current gas limit 31 bodies
fit, even though a proof can cover 232 and the decoder can read 1,408.

## What has to be trusted

The result assumes a checked root for exactly the decoded row list,
sound recursive and leaf verification, the stated field laws, and binding
of the running digest on the two folds being compared. The row relation
uses the ordinary marker, binding and output equations. It assumes the
node's actual selection, fee and state checks produce the modeled
outcomes. This proof does not establish membership, absence of double
spending across histories, runtime safety or the security of the
underlying primitives. The receipt describes one local selection.
Historical replay does not enforce the local selection policy.

## Repeat the checks

Run `scripts/check-spend-once.sh --openings` with the selected node and
library as described in the [parent guide](../README.md), plus
`scripts/check-ledger.sh` with that node checkout. The first command
checks the Lean proofs and nine deliberately false claims. The second
rebuilds ten cases from the selected Go node, compares the body fields
and complete proof rows byte for byte, and checks sizes, gas and fee
totals against [the captured values](GroupedSizes.lean). The tests use
synthetic contents and empty proof slots for encoding. They never
submit a payment or use those slots as evidence of proof acceptance.
