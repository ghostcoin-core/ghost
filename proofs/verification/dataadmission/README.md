# Native data request admission

[AdmissionRecovery](AdmissionRecovery.lean) connects a data commitment
recovered from receipt bytes to two client decisions. The client can
request a reveal or revocation proof, or answer a holding challenge.
The proof covers entry into the proving stage. Submission also depends
on the public statement returned by that stage.

## Results

- `releaseFromWire` and `holdFromWire` give necessary and sufficient
  conditions for a recovered row from a complete history. Both require
  the current network and tip hash and absence of a spend anywhere
  through that tip. Selection of openings stops at the settled height.
  `retainedSpend` proves that a matching reveal or revocation blocks both
  operations at that tip before any ownership, price or context call.
- `refreshed` includes spends in a previously saved prefix. `replacement`
  compares two successful suffixes at the same saved selection height.
  An opening keeps its slot. If the old suffix spent its marker, both old
  requests stop. With the replacement record, admission depends on the
  retained prefix, the new suffix and each operation's own conditions.
- [AdmissionRules](AdmissionRules.lean) and
  [AdmissionOrder](AdmissionOrder.lean) check the first error and the
  associated calls for ownership, quotes, domain, context and witness
  roots. Field accessors are pure. A release requires 1 through
  250,000,000,000,000,000 wei inclusive, ownership and a successful
  quote. A hold requires a valid context, exact chain ID, version and
  genesis domain, matching data root and fingerprint, a present and
  equal witness root, and ownership. An earlier mismatch skips the
  remaining calls.
- [AdmissionWire](AdmissionWire.lean) checks purpose, zero padding,
  party, empty rule, big-endian fee, and the transition to
  [tracked encoding](../revealencoding). `sharedStatus` and
  `sharedFeeError` relate the native methods shared with the encoder.
  `differentQuote` distinguishes the two price checks. The initial guard
  accepts any successful response. The encoder requires equality to
  the entire requested fee word. A deliberately different response is
  a synthetic observation here.
- `receiptToPacket` covers a same-tip request and tracked packet,
  including its selected source receipt, proof size, exact fee and
  pending network and digest. `submissionIff` also covers submission
  against a later record. `selectedBytes` reads the chain ID, marker and
  settled root directly from offsets 3, 11 and 43 of the 1,638,747-byte
  packet. It checks the purpose, party, fee and fingerprint at offsets
  75, 107, 159 and 1,638,591 against the request and refreshed record.

## Source and assumptions

[project.py](project.py) stages the public statement prefixes of
[`FoundData::prove_data_reveal`](../../../client/src/data.rs) and
[`FoundData::prove_data_hold`](../../../client/src/data/hold.rs).
It replaces the signatures and returns the public operands just before
private proof inputs would be read. It includes the native parameter
constructor, fee adapter and the encoder fixture's original status
and packet methods. [extract.rs](extract.rs) reads their Rust syntax
to translate the admission guards, comparisons, short-circuit order,
errors, constants and request layout. The exact excerpts and generated
rules are pinned. This is a reviewed translation with compiled examples.
The Rust compiler and translation are outside the Lean kernel.

[RepresentsRow](AdmissionRecovery.lean) relates a client snapshot to
the [data visitor](../datavisitor) record, including tip, spent flag,
marker, chain and selected root. The fingerprint is supplied separately.
Receipt roots, chain decisions, openings, witness roots, context checks,
ownership, quotes, proving and digests are external observations.
`Widths` uses native public field sizes. Theorems about a built proof
require its public projection to equal `handoff`. The same-tip result
uses one immutable quote function. No key, private witness, randomness,
proof construction, network or challenge redemption is exercised.

[driver.rs](driver.rs) runs 25 reveals, 25 revocations and 20 holding
requests with synthetic public fields. For admitted releases it supplies
a matching public statement and three proof bytes, checks each packet
byte and verifies the tracking arguments. `compiledDecisions` compares
the returned parameters, request fields, errors, calls and submission
results with independent Lean inputs. Eighteen edited Rust prefixes
must change compiled results and the expected translated rule, and
Lean must reject the corresponding baseline claim. Eight additional
edits exercise the source pin. The kernel also rejects 18 separate
false implications.

## Replay

Use the repository toolchains and cached dependencies. Set `NODE`
to the matching node checkout. Keep the sibling directories from the
same run so the last stage imports the checked parent objects.

```sh
work=$(mktemp -d)
export GOMAXPROCS=2 CARGO_BUILD_JOBS=2 CARGO_NET_OFFLINE=true
export GOPROXY=off GOSUMDB=off GOTOOLCHAIN=local
cd proofs/verification
python3 -B receiptread/project.py "$NODE" "$work/receiptread"
python3 -B receiptread/check.py "$work/receiptread"
for package in datarecovery datavisitor revealencoding dataadmission; do
  python3 -B "$package/project.py" "$work/$package"
  python3 -B "$package/check.py" "$work/$package"
done
```
