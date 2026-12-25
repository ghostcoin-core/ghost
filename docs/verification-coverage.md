# Verification coverage

Generated from [coverage.json](../proofs/verification/coverage.json) by
`python3 -B proofs/verification/check-coverage.py --write`. Do not edit by hand.

## Summary

| Metric | Value |
| --- | --- |
| Pinned node commit | `3f80470e1ac7d0f073ceac8ce492c8140a71718c` |
| Lean verification packages | 39 |
| Lean source files | 493 |
| Lean lines | 42952 |
| Checked theorems and lemmas | 2964 |
| Forbidden constructs (`sorry`, `admit`, custom `axiom`, `native_decide`) | 0 |
| Threat-model claims with Lean proofs (`L1`–`L4`) | 32 / 48 |
| Chain entry points and precompiles with Lean proofs (`L1`–`L4`) | 11 / 15 |

## Proof strength levels

| Level | Meaning |
| --- | --- |
| `L1` | Source-pinned Lean 4 protocol model with AST/symbolic checks, test overlays, and negative controls. |
| `L2` | Complete exported symbolic AIR circuit constraints checked in Lean 4 over full-height traces. |
| `L3` | Mechanically AST/code-extracted production Rust or Go functions verified directly in Lean 4. |
| `L4` | Mechanized cryptographic game-hopping reduction in Lean 4 with explicit primitive assumptions. |
| `TCB` | Outside formal proof (cryptographic hardness, proof-of-work economics, operational/hardware limits). |
| `Disclaimer` | Explicit non-guarantee recorded in the threat model. |

## Packages

| Package | Level | CI job | Files | Lines | Theorems | Scope |
| --- | --- | --- | ---: | ---: | ---: | --- |
| [`(root)`](../proofs/verification/README.md) | `L1` | `reveal-conservation` | 107 | 11400 | 714 | Ordinary coin/data conservation, one-use markers, openings, rule switch, framing, journal, frontier, roots, receipts, and deposit-to-spend funding |
| [`amounts`](../proofs/verification/amounts/README.md) | `L1` | `reveal-conservation` | 11 | 879 | 82 | Exact forward and reverse 96-bit amount witness existence for ordinary v2 reveal |
| [`best`](../proofs/verification/best/README.md) | `L1` | `escrow-ledger` | 13 | 1026 | 77 | Heaviest-work branch selection and confirmation survival under reorganization |
| [`bits`](../proofs/verification/bits/README.md) | `L1` | `reveal-conservation` | 8 | 491 | 49 | Canonical bit decomposition in recursive verification |
| [`bundle`](../proofs/verification/bundle/README.md) | `L1` | `escrow-ledger` | 13 | 884 | 72 | Private bundle gas reservation, fee windows, skipped entries, and local vs historical replay |
| [`bundlelink`](../proofs/verification/bundlelink/README.md) | `L1` | `reveal-conservation` | 8 | 567 | 47 | Byte-order correspondence from grouped reveal wire bodies to proof inputs and receipts |
| [`chain`](../proofs/verification/chain/README.md) | `L1` | `escrow-ledger` | 10 | 592 | 36 | Chain-wide supply equation across public balances, private pool, escrow, retired fees, and issuance |
| [`claim`](../proofs/verification/claim/README.md) | `L1` | `reveal-conservation` | 4 | 442 | 33 | Wallet claim, partial/full payout change routing, fee ceiling, and save check |
| [`clock`](../proofs/verification/clock/README.md) | `L1` | `escrow-ledger` | 19 | 1387 | 102 | ASERT difficulty, signed rounding, timestamp window, and 256-bit work agreement between node and client |
| [`consent`](../proofs/verification/consent/README.md) | `L1` | `escrow-ledger` | 6 | 606 | 35 | Web app commit approval ceiling, signed fields, and single-submission safety |
| [`datareturn`](../proofs/verification/datareturn/README.md) | `L1` | `reveal-conservation` | 8 | 753 | 60 | Data commitment recovery and release vs revocation receipt reporting |
| [`display`](../proofs/verification/display/README.md) | `L1` | `reveal-conservation` | 14 | 1248 | 63 | Checked coin history paging, resume, and display confirmation rules |
| [`emission`](../proofs/verification/emission/README.md) | `L1` | `escrow-ledger` | 11 | 632 | 52 | Block reward schedule monotonicity, bounds, and tail emission on both chains |
| [`expand`](../proofs/verification/expand/README.md) | `L1` | `reveal-conservation` | 12 | 1038 | 90 | ML-DSA-44 in-circuit matrix expansion coefficient selection, order, and padding |
| `gaps` | `L1` | `reveal-conservation` | 6 | 673 | 44 | Unique predecessor interval and 256-bit byte-subtraction borrow witnesses for marker absence |
| [`guard`](../proofs/verification/guard/README.md) | `L1` | `escrow-ledger` | 16 | 926 | 60 | Bytecode-level interpreter proof of the 348-byte frozen Guard runtime (hold floors, release, cancel) |
| [`hint`](../proofs/verification/hint/README.md) | `L1` | `reveal-conservation` | 12 | 1030 | 85 | ML-DSA-44 in-circuit signature hint rounding and bit-packing arithmetic |
| [`holding`](../proofs/verification/holding/README.md) | `L1` | `reveal-conservation` | 9 | 743 | 60 | Off-chain data holding request binding, deadlines, and single-use challenge redemption |
| [`layers`](../proofs/verification/layers/README.md) | `L1` | `reveal-conservation` | 9 | 729 | 50 | Three-layer recursive aggregation ordering, counts, and padding up to 232 reveals |
| [`links`](../proofs/verification/links/README.md) | `L1` | `reveal-conservation` | 9 | 643 | 46 | Ordered marker-set sentinel walk covering every charged marker in strict key order |
| [`lookup`](../proofs/verification/lookup/README.md) | `L1` | `reveal-conservation` | 9 | 828 | 52 | Authenticated lookup index completeness, ordering, and bounded witness cost |
| [`meter`](../proofs/verification/meter/README.md) | `L1` | `escrow-ledger` | 11 | 1361 | 53 | Instruction-level gas metering proving Guard release and cancel fit the 250,000 action allowance |
| [`mixed`](../proofs/verification/mixed/README.md) | `L1` | `escrow-ledger` | 8 | 600 | 48 | Shared single-use coin/data markers and action nonces across mixed ordinary, bundle, and policy histories |
| [`payment`](../proofs/verification/payment/README.md) | `L1` | `reveal-conservation` | 7 | 568 | 46 | Block-level linkage from registered keys to public-root signature slots |
| [`policy`](../proofs/verification/policy/README.md) | `L1` | `escrow-ledger` | 12 | 1154 | 68 | Escrow slot conservation, action nonces, forfeiture, and 8-word storage reload |
| [`quota`](../proofs/verification/quota/README.md) | `L1` | `escrow-ledger` | 11 | 1006 | 68 | Bounded 132-probe restore snapshot admission independent of chain height |
| [`quotes`](../proofs/verification/quotes/README.md) | `L1` | `escrow-ledger` | 6 | 564 | 38 | Reveal fee quote window persistence across browser, native client, and node |
| [`range`](../proofs/verification/range/README.md) | `L1` | `escrow-ledger` | 27 | 1996 | 134 | Header MMR range commitment binding and 6,048-byte path bound |
| [`registry`](../proofs/verification/registry/README.md) | `L1` | `escrow-ledger` | 6 | 598 | 35 | Public-root key registry binding, cursor consumption, and rescue sunset check |
| [`restore`](../proofs/verification/restore/README.md) | `L1` | `escrow-ledger` | 15 | 1080 | 95 | Private restore (PIR) multi-word query sum, carry, and modulus arithmetic |
| [`retry`](../proofs/verification/retry/README.md) | `L1` | `reveal-conservation` | 7 | 635 | 38 | Wallet payment retry identity pinning across fee updates and replacement blocks |
| [`rootbatch`](../proofs/verification/rootbatch/README.md) | `L1` | `reveal-conservation` | 8 | 922 | 67 | First-height root index publication and orphan-branch exclusion |
| [`rootwire`](../proofs/verification/rootwire/README.md) | `L1` | `reveal-conservation` | 6 | 375 | 33 | Round-trip wire encoding from node ordered root inputs to proof library decoders |
| [`signed`](../proofs/verification/signed/README.md) | `L1` | `reveal-conservation` | 7 | 451 | 37 | Four-layer public-root signature grouping up to 7,424 active payments |
| [`stock`](../proofs/verification/stock/README.md) | `L1` | `escrow-ledger` | 7 | 675 | 46 | Separation of outstanding private coin balances from live data reserves |
| [`units`](../proofs/verification/units/README.md) | `L1` | `escrow-ledger` | 8 | 607 | 60 | Exact 18-decimal SPECTER-to-wei and 32-byte field encoding across browser and native client |
| [`updates`](../proofs/verification/updates/README.md) | `L1` | `escrow-ledger` | 13 | 1232 | 74 | Numbered node update authority continuity, hybrid offline approval, and interrupted install safety |
| [`witness`](../proofs/verification/witness/README.md) | `L1` | `escrow-ledger` | 13 | 1043 | 73 | Public payment confirmation depth, checkpoint age, and dual-source branch agreement |
| [`writes`](../proofs/verification/writes/README.md) | `L1` | `escrow-ledger` | 7 | 568 | 42 | Storage write inventory and nested EVM frame isolation preserving spent markers |

## Entry points and precompiles

| Entry point | Level | Packages | Verified theorems | Explicit trust boundary |
| --- | --- | --- | --- | --- |
| `tx-0x50-v1` (Ordinary coin reveal v1) | `L1` | `(root)` | `Ghost.Variants.wholeTrail`, `Ghost.Frame.exactBytes` | Amount layout and framing checked; legacy v1 full admission and retirement remain open. |
| `tx-0x50-v2` (Ordinary coin reveal v2) | `L1` | `(root)`, `amounts`, `mixed`, `writes`, `chain`, `stock`, `quotes`, `retry` | `Ghost.conservation`, `Ghost.Amounts.exactGates`, `Ghost.Opening.onePerCommitment`, `Ghost.Rule.restrictedCannotPay`, `Ghost.Frame.intentBound`, `Ghost.Journal.allOrNone`, `Ghost.Writes.preserved`, `Ghost.Supply.completeSupply` | STARK soundness, Keccak collision resistance, full-height AIR evaluator correspondence, and Go/Rust compiler correctness. |
| `tx-0x51` (Data reveal or revoke) | `L1` | `(root)`, `mixed`, `writes`, `stock`, `datareturn` | `Ghost.Spend.releaseExcludesRevoke`, `Ghost.Opening.revokeRulesOutRelease`, `Ghost.Frame.releaseDiffers`, `Ghost.Opening.dataBound`, `Ghost.Stock.coveredParts` | STARK soundness, Keccak collision resistance, and off-chain plaintext verification against content fingerprint. |
| `tx-0x52` (Signed quantum-safe account transaction) | `L1` | `(root)`, `chain`, `consent`, `writes` | `Ghost.Opening.fromDeposit`, `Ghost.Supply.completeSupply`, `Ghost.Approval.costBound`, `Ghost.Writes.preserved` | ML-DSA-44 and SLH-DSA signature verification; full scheme/sunset dispatch gate pending Track 1 txgate. |
| `tx-0x53` (Policy reveal v1) | `L1` | `(root)`, `policy`, `mixed`, `chain` | `Ghost.Variants.policyEmpty`, `Ghost.Escrow.accounting`, `Ghost.Mixed.bundleMarks`, `Ghost.Supply.completeSupply` | STARK soundness, policy registration integrity, and EVM execution outside frozen Guard. |
| `tx-0x54` (Policy action v1) | `L1` | `policy`, `guard`, `meter`, `mixed` | `Ghost.Escrow.actionTrace`, `Ghost.Guard.cancelCloses`, `Ghost.Meter.actualCancel`, `Ghost.Mixed.bundleMarks` | STARK soundness, stop-root secrecy, and EVM/native execution. |
| `tx-0x55` (Private bundle root) | `L1` | `bundle`, `bundlelink`, `layers`, `rootwire`, `mixed` | `Ghost.Bundle.revertSkipped`, `Ghost.Grouped.paired`, `Ghost.Layers.activeExecution`, `Ghost.RootWire.allItems`, `Ghost.Mixed.bundleMarks` | 5 open recursive STARK security obligations in docs/scale/bundle-security.md and Plonky3 batch-STARK soundness. |
| `tx-0x56` (Public signature root) | `L1` | `signed`, `payment`, `registry`, `rootwire`, `expand`, `hint`, `bits` | `Ghost.Signed.authorizedSlot`, `Ghost.PaymentBridge.allPayments`, `Ghost.Registry.coverage`, `Ghost.RootWire.allItems`, `Ghost.Expand.sameResidue`, `Ghost.Hint.reduced`, `Ghost.Bits.recover` | Recursive STARK extraction, ML-DSA-44 unforgeability, and full circuit AIR soundness. |
| `tx-0x57` (Root-backed binding transaction) | `L1` | `registry`, `payment` | `Ghost.Registry.coverage`, `Ghost.Registry.noRescue`, `Ghost.PaymentBridge.allPayments` | Requires matching 0x56 public root; subpool refusal pending Track 1 txpool. |
| `tx-0x58-refused` (Direct reveal 0x58 block gate refusal) | `TCB` | none | none | Enforced by Go block type gate and tests; Lean proof scheduled in Track 1 txgate. |
| `tx-legacy-refused` (Legacy secp256k1 transaction refusal) | `TCB` | none | none | Enforced by Go block/pool type gate and tests; Lean proof scheduled in Track 1 txgate. |
| `precompile-0x51` (Signature verification precompile 0x51) | `TCB` | none | none | Enforced by Go precompile tests (scheme 0x0001 only, refuses ghost/tx/ context); Lean proof scheduled in Track 1 txgate. |
| `precompile-0x60` (Escrow native precompile 0x60) | `L1` | `policy`, `guard`, `meter`, `writes` | `Ghost.Escrow.accounting`, `Ghost.Guard.bothFloors`, `Ghost.Guard.cancelCloses`, `Ghost.Meter.actualRelease`, `Ghost.Writes.preserved` | EVM frame isolation and Go native implementation correspondence. |
| `precompile-0x61` (Statement checker precompile 0x61) | `TCB` | none | none | Enforced by Go tests including panic-to-unverifiable fail-closed; Lean proof scheduled in Track 1 txgate and ffibounds. |
| `precompile-0x62` (Policy factory precompile 0x62) | `L1` | `writes`, `guard` | `Ghost.Writes.preserved`, `Ghost.Guard.runtimeExact` | Constructor isolation and reserved-address refusal scheduled in Track 1 txgate. |

## Threat-model claims (C1–C48)

| Claim | Level | Packages | Verified theorems | Explicit trust boundary |
| --- | --- | --- | --- | --- |
| `C1` (Only the holder can act; no admin, miner, or committee can take a commitment) | `L1` | `(root)`, `writes`, `guard` | `Ghost.Opening.onePerCommitment`, `Ghost.Rule.restrictedCannotPay`, `Ghost.Writes.preserved`, `Ghost.Guard.bothFloors` | Hash/STARK soundness, holder custody (A7), and miner censorship outside scope. |
| `C2` (Quantum-safe cryptography throughout at NIST Category 1+) | `TCB` | none | none | Cryptographic primitive hardness (A1, A2, A12), standalone STARK gate (starkmath in Track 4B), and 5 open recursive bundle obligations. |
| `C3` (No cryptographic link between commit and reveal) | `TCB` | none | none | STARK zero-knowledge (A3), unlinkability reduction scheduled in Track 4A security, and statistical correlation excluded (A10). |
| `C4` (Two kinds of reveal: one-time spend/release and repeatable proof of holding) | `L1` | `(root)`, `holding` | `Ghost.Opening.onePerCommitment`, `Ghost.Opening.holdingDoesNotSpend`, `Ghost.Opening.noHoldAfterRetainedUse`, `Ghost.HoldCheck.usedBeforeExpiry` | Authentic marker-set root, STARK soundness, and verifier challenge hygiene (A11). |
| `C5` (Rules fixed at commit are enforced on reveal) | `L1` | `(root)`, `guard`, `policy`, `meter` | `Ghost.Rule.restrictedCannotPay`, `Ghost.Rule.fundedRule`, `Ghost.Guard.bothFloors`, `Ghost.Guard.cancelCloses`, `Ghost.Escrow.accounting` | STARK soundness, hash binding, and timestamp drift within allowed consensus bounds. |
| `C6` (Chain can prove a commitment has not been revealed as of a block) | `L1` | `(root)`, `links`, `gaps`, `holding` | `Ghost.Opening.holdingUnspent`, `Ghost.Links.orderAgrees`, `Ghost.Borrow.realGap`, `Ghost.HoldCheck.usedBeforeExpiry` | Authentic marker-set root on canonical chain (A4, A9, A11). |
| `C7` (Chain cannot prove nobody viewed off-chain contents; copies persist) | `Disclaimer` | none | none | Explicit non-guarantee disclaimer in docs/threat-model.md. |
| `C8` (Vanish burns public GHOST and tracks bounded mint authority) | `L1` | `(root)`, `chain`, `stock` | `Ghost.Opening.sharedBalance`, `Ghost.Supply.completeSupply`, `Ghost.Stock.coveredParts` | Go transition equivalence and STARK soundness (A2, A5). |
| `C9` (Open proof-of-work launch with zero premine, treasury, or founder allocation) | `TCB` | none | none | Emission and supply theorems hold from arbitrary starting balances; zero-premine genesis allocation is verified by genesis inspection and tests, not yet a Lean genesis theorem. |
| `C10` (Designed for post-quantum security within defined threat model) | `TCB` | none | none | Same cryptographic and STARK soundness assumptions as C2. |
| `C11` (Off-chain verification against block headers without submitting a transaction) | `L1` | `holding`, `clock`, `best`, `range` | `Ghost.HoldCheck.usedBeforeExpiry`, `Ghost.Clock.clientArithmetic`, `Ghost.Best.includedOnWinner`, `Ghost.Range.authenticPosition` | Verifier sees heaviest honest header chain (not eclipsed, A4, A9, A11). |
| `C12` (Standard cryptographic primitives, pinned and license-checked dependencies) | `TCB` | none | none | Cryptographic assumptions (A1, A2) and build/dependency integrity (A8). |
| `C13` (Tree states committed in every block header for header-only verification) | `L1` | `(root)`, `range`, `rootbatch` | `Ghost.Opening.Frontier.authenticated`, `Ghost.Range.authenticPosition`, `Ghost.RootBatch.entriesFit` | Authentic header chain and marker root inclusion for non-membership. |
| `C14` (Off-chain content viewing without granting reveal authority) | `TCB` | none | none | Requires key-derivation domain separation and cryptographic viewer security reduction (scheduled in Track 1 clientcrypto and Track 4A security). |
| `C15` (Historical canonical tree roots stay valid; orphan roots rejected) | `L1` | `(root)`, `rootbatch`, `best` | `Ghost.Root.orphanExcluded`, `Ghost.RootBatch.entriesFit`, `Ghost.Best.droppedByWork` | Honest branch selection and faithful root-index storage. |
| `C16` (Proofs bound to purpose, recipient, amount, marker, fee, chain, version, domain) | `L1` | `(root)`, `rootwire`, `bundlelink`, `holding` | `Ghost.Frame.intentBound`, `Ghost.Frame.releaseDiffers`, `Ghost.Opening.paymentBound`, `Ghost.Opening.dataBound`, `Ghost.Opening.holdingBound`, `Ghost.RootWire.allItems` | Keccak binding and STARK transcript soundness (A1, A2, A11). |
| `C17` (Wallet proves against a settled tree root covering its leaf) | `L1` | `(root)`, `display`, `witness` | `Ghost.Opening.Frontier.authenticated`, `Ghost.Display.amountCountOnce`, `Ghost.Witness.included` | Crowd size and timing anonymity remain user/network dependent (A10). |
| `C18` (Fixed-length encrypted note recovers details using derived note key) | `TCB` | none | none | ChaCha20-Poly1305 security and OS RNG; fixed 380-byte note framing proof scheduled in Track 1 clientcrypto. |
| `C19` (Bearer Phantom Key semantics: first included reveal wins, no recovery) | `L1` | `(root)`, `claim` | `Ghost.Opening.claimExcludesPayout`, `Ghost.Opening.onePerCommitment`, `Ghost.Claim.afterClaim` | Holder custody (A7) and miner transaction ordering. |
| `C20` (24-word 256-bit salted Phantom Key with checksum) | `TCB` | none | none | Secure OS randomness (A6); 24-word encoding injectivity & checksum proof scheduled in Track 1 clientcrypto. |
| `C21` (Digits alone restore everything without leaking linkage) | `L1` | `lookup`, `restore`, `quota`, `display` | `Ghost.Lookup.orderedEq`, `Ghost.PIR.checkedRows`, `Ghost.Quota.alwaysBounded`, `Ghost.Display.amountCountOnce` | History availability (A9) and PIR query-shape privacy proof scheduled in Track 1 pir. |
| `C22` (Coin commitments arise only from deposits, issuance, or conserving reveals; data cannot mint) | `L1` | `(root)`, `chain`, `stock` | `Ghost.conservation`, `Ghost.Opening.fromDeposit`, `Ghost.Opening.separateDomains`, `Ghost.Supply.completeSupply`, `Ghost.Stock.coveredParts` | STARK soundness and hash collision resistance (A1, A2). |
| `C23` (Public GHOST burned on commit and minted on reveal; no custodian reserve) | `L1` | `(root)`, `chain` | `Ghost.Opening.fromDeposit`, `Ghost.Opening.sharedBalance`, `Ghost.Supply.completeSupply` | Go state transition correspondence (A5) and STARK soundness (A2). |
| `C24` (Node binds burned public amount into computed coin commitment) | `L1` | `(root)`, `units` | `Ghost.Opening.fromDeposit`, `Ghost.Units.parseIff` | Keccak commitment binding (A1) and Go deposit handler equivalence. |
| `C25` (No contract address can mint; only native reveal rule mints) | `L1` | `chain`, `writes`, `guard` | `Ghost.Supply.completeSupply`, `Ghost.Writes.preserved`, `Ghost.Guard.runtimeExact` | Built-in EVM isolation; precompile 0x61 non-minting proof scheduled in Track 1 txgate. |
| `C26` (Partial reveals conserve value across arbitrary sequences with fresh remainders) | `L1` | `(root)`, `amounts`, `claim` | `Ghost.sequenceConservation`, `Ghost.emptyCannotPay`, `Ghost.Opening.consumesChange`, `Ghost.Opening.changeBudget`, `Ghost.Amounts.exactGates`, `Ghost.Claim.afterClaim` | Fresh random salt/blinding per remainder (A6) and STARK soundness (A2). |
| `C27` (Public hidden total counter bounds maximum mintable value as backstop) | `L1` | `(root)`, `chain`, `stock` | `Ghost.Opening.sharedBalance`, `Ghost.Supply.completeSupply`, `Ghost.Stock.coveredParts` | Go counter arithmetic correspondence (A5). |
| `C28` (Reveal is a native accountless transaction authorized solely by its proof) | `L1` | `(root)`, `mixed`, `writes` | `Ghost.Frame.intentBound`, `Ghost.Mixed.bundleMarks`, `Ghost.Writes.preserved` | STARK soundness (A2) and tx-type gate proof scheduled in Track 1 txgate. |
| `C29` (Reveal fees paid from commitment inside proof with uniform private tx shape) | `L1` | `(root)`, `quotes`, `bundle` | `Ghost.conservation`, `Ghost.Quote.acceptedCover`, `Ghost.Bundle.revertSkipped` | Fixed proof padding and STARK zero-knowledge (A3). |
| `C30` (Public transfers follow EVM account rules with quantum-safe accounts) | `L1` | `chain`, `registry`, `payment` | `Ghost.Supply.completeSupply`, `Ghost.Registry.coverage`, `Ghost.PaymentBridge.allPayments` | EVM interpreter correctness and quantum-safe signature verification (A12). |
| `C31` (No cryptographic link; amounts, timing, and network data can still correlate) | `Disclaimer` | none | none | Honest statistical-privacy boundary stated in docs/threat-model.md (A10). |
| `C32` (Chain stores only commitments and small encrypted note; data stays off-chain) | `L1` | `(root)`, `datareturn` | `Ghost.Opening.dataBound`, `Ghost.Recovery.acceptIffRange` | Off-chain storage availability and holder key custody (A7). |
| `C33` (Hash-based zero-knowledge proofs with no trusted setup and privacy mode on) | `TCB` | none | none | Plonky3 hiding FRI/MMCS implementation (A2, A3); security gate proof scheduled in Track 4B starkmath. |
| `C34` (Browser proving performance target (10 seconds or less on named hardware)) | `Disclaimer` | none | none | Performance benchmark goal, not a formal security invariant. |
| `C35` (Quantum-safe accounts from genesis (ML-DSA-44/SLH-DSA; secp256k1 refused)) | `L1` | `registry`, `signed`, `payment`, `expand`, `hint` | `Ghost.Registry.noRescue`, `Ghost.Signed.authorizedSlot`, `Ghost.PaymentBridge.allPayments`, `Ghost.Expand.sameResidue`, `Ghost.Hint.reduced` | ML-DSA-44/SLH-DSA hardness (A12); legacy secp256k1 refusal proof scheduled in Track 1 txgate. |
| `C36` (Off-chain proof of holding and one-time reveal as single-use ticket) | `L1` | `(root)`, `holding` | `Ghost.Opening.holdingUnspent`, `Ghost.Opening.onePerCommitment`, `Ghost.HoldCheck.usedBeforeExpiry` | Canonical finality (A4) and application-level capability binding (A11). |
| `C37` (General statement checker 0x61 can never stand in for coin checks or mint) | `TCB` | none | none | Precompile 0x61 isolation, non-minting, and panic fail-closed proof scheduled in Track 1 txgate and ffibounds. |
| `C38` (Plain RandomX proof of work from block one; full reward to miner) | `L1` | `clock`, `best`, `emission` | `Ghost.Clock.clientArithmetic`, `Ghost.Best.includedOnWinner`, `Ghost.Emission.bounded` | RandomX PoW security and honest-majority hashrate (A4); epoch/seal wrapper scheduled in Track 1 randomx. |
| `C39` (Fixed emission schedule declining smoothly to tail reward; starting supply zero) | `L1` | `emission`, `chain` | `Ghost.Emission.genesisAndFirst`, `Ghost.Emission.noIncrease`, `Ghost.Emission.atTail`, `Ghost.Emission.permanentFloor`, `Ghost.Emission.bounded`, `Ghost.Supply.completeSupply` | Proves zero genesis reward, non-increasing rewards, tail floor, and supply conservation from starting balances; zero genesis allocation and Go code equivalence remain outside L1 (code proof in Track 3 codeproofs). |
| `C40` (Web app verifies headers, receipts, amounts, and limits without trusting endpoint) | `L1` | `clock`, `best`, `range`, `units`, `consent`, `display`, `witness`, `retry` | `Ghost.Clock.clientArithmetic`, `Ghost.Best.includedOnWinner`, `Ghost.Range.authenticPosition`, `Ghost.Units.parseIff`, `Ghost.Approval.costBound`, `Ghost.Display.amountCountOnce`, `Ghost.Witness.included`, `Ghost.Retry.sameIff` | Uncompromised web host or self-verified static build (A8, A13) and pinned start header. |
| `C41` (Clean-device restore from digits alone without single-leaf query leakage) | `L1` | `lookup`, `restore`, `quota`, `display`, `datareturn` | `Ghost.Lookup.orderedEq`, `Ghost.PIR.checkedRows`, `Ghost.Quota.alwaysBounded`, `Ghost.Display.amountCountOnce`, `Ghost.Recovery.acceptIffRange` | Honest history availability (A9); PIR query-shape independence scheduled in Track 1 pir. |
| `C42` (Second reveal rejected on canonical branch; recovery survives reorgs) | `L1` | `(root)`, `best`, `mixed`, `retry`, `rootbatch` | `Ghost.Spend.recordedOnce`, `Ghost.Opening.oneAfterReorg`, `Ghost.Best.droppedByWork`, `Ghost.Mixed.bundleMarks`, `Ghost.Retry.sameIff`, `Ghost.RootBatch.entriesFit` | Probabilistic PoW finality (A4) and storage persistence. |
| `C43` (Revoke consumes data commitment so subsequent proofs of holding fail) | `L1` | `(root)`, `links`, `gaps`, `holding`, `datareturn` | `Ghost.Spend.releaseExcludesRevoke`, `Ghost.Opening.noHoldAfterRetainedUse`, `Ghost.Links.orderAgrees`, `Ghost.Borrow.realGap`, `Ghost.HoldCheck.usedBeforeExpiry`, `Ghost.Recovery.acceptIffRange` | Verifier checks current marker-set root on canonical chain (A4, A11). |
| `C44` (Fair PoW launch embedding recent Bitcoin block hash with zero premine) | `TCB` | none | none | Launch ceremony timing, Bitcoin block hash freshness, and zero-premine genesis allocation are verified by tests and public inspection rather than emission/supply theorems. |
| `C45` (Installer verifies release signatures and build continuity) | `L1` | `updates` | `Ghost.Updates.authorizedRotation` | First-fetch host trust unless verified out-of-band by hash/key fingerprint (A8). |
| `C46` (Signed, rebuildable releases with independent authority; maintainers cannot alter chain rules) | `L1` | `updates` | `Ghost.Updates.authorizedRotation` | Independent offline key custody and reproducible build verification (A8). |
| `C47` (Fork upgrades activate only at set block heights when operators upgrade) | `TCB` | none | none | General fork activation across node operators is a consensus/operational property; only individual height guards (such as rescue sunset) are modeled in Lean. |
| `C48` (Delegated scoped authority through general statement checker (future/developer scope)) | `Disclaimer` | `writes` | `Ghost.Writes.preserved` | Only chain-level non-minting/isolation applies today; application delegation policies are out of scope. |
