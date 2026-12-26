# Stored history callback

Run `receiptfields` and `historyrecords` first in sibling directories under
one fresh work root. Then run from this directory

```sh
python3 -B project.py "$NODE" "$WORK/historycallback"
python3 -B check.py "$WORK/historycallback"
```

The typed projector checks the body and receipt reads, both storage
decoders, the callback and the relevant RLP loop. It extracts the sizing,
growth and count guards and rejects 25 changed operations. A test overlay
calls the compiled `BlockChain.treeRecords` on 14 stored blocks. It checks
the full records and error text against ordinary reads when the transaction
count matches. The kernel compares projected results and database read
counts. The checker also rejects 11 false claims and five changed guards.

* `ordinaryBlooms` retains the original derived bloom for every decoded
  receipt. `exactFields` preserves status or root, cumulative gas and log
  order. `retryOriginal` preserves the fallback to the original decoder
  on the same bytes for a failed decode or an unusable sizing hint.
* `eligible` applies the four-byte minimum per encoded receipt. `roomFits`
  checks that the extra slot fits the integer bound. `noGrowth` covers
  the end-of-list probe when the transaction and receipt counts match.
  These results concern growth of the outer receipt slice.
* `sameCallback` preserves the callback result and read order for any body
  result and receipt input. `onlyBody` and `oneReceiptRead` distinguish
  missing, empty and populated bodies. `countFirst`, `invalidStatus`,
  `malformedBatch` and `refuseLog` specify refusal order. `acceptedRows`
  connects valid storage to the direct receipt specification.
  `returnedCopies` lifts the salt ownership result to the callback.

The boundary is a fully decoded body or its original failure, and a fixed
receipt byte array. Structural decoding is opaque and shared, including
canonical framing and exact consumption. Invalid framing and missing data
both have no rows. The fallback preserves Go diagnostics by reusing the
ordinary decoder, while Lean models the callback's externally returned
outcome. A read denotes one logical request for a body or receipt array.
The underlying database can perform multiple operations. The proof relies
on the Go checker, projector, compiler and runtime, stable inputs, fresh
arrays, successful allocation and the stated receipt and history model
assumptions. It treats the bloom function and topic identities as opaque.
