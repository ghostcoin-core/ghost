import PoolRows

namespace Ghost.TxPool

theorem observedConstantsMatch :
    observedMinBindingGas = minBindingTxGas ∧
    observedMaxBundleCap = bundleGasCapacity maxBlockGasLimit := by
  decide

def routingRowOk (row : Nat × TypeVerdict × Bool × Bool × Bool × Bool × ValidateTypeGate) : Bool :=
  let (t, cv, lf, gf, bf, ft, vg) := row
  checkTxType t == cv &&
  legacyFilter true t == lf &&
  ghostFilter t == gf &&
  blobFilter t == bf &&
  filterType true t == ft &&
  validateTypeGate true t == vg

theorem routingRowsMatch :
    routingRows.length = 13 ∧ routingRows.all routingRowOk = true := by
  decide

def publicRootRowOk
    (row : Nat × Nat × Bool × PublicRootVerifierAnswer × PublicRootVerdict × Bool × Bool × Bool) : Bool :=
  let (gl, cnt, stOk, ans, verd, ver, chg, held) := row
  let res := admitPublicRoot [] 0 false gl cnt true true stOk ans
  res.verdict == verd &&
  res.verified == ver &&
  res.peerCharged == chg &&
  (!res.heldAfter.isEmpty) == held

theorem publicRootRowsMatch :
    publicRootRows.length = 5 ∧ publicRootRows.all publicRootRowOk = true := by
  decide

def proofGateRowOk
    (row : PreimageOutcome × ProofGateVerdict × Bool × Bool × Bool × Bool × Bool) : Bool :=
  let (out, verd, chg, rej, pas, bar31, bar32) := row
  let (g1, v1) := proofGateCheck (proofGateInit 1) .peer 17 10 1 101 true true true out
  let (_, v31) := proofGateCheck g1 .peer 18 (10 + proofSenderBarBlocks - 1) 1 102 true true true .ok
  let (_, v32) := proofGateCheck g1 .peer 19 (10 + proofSenderBarBlocks) 1 103 true true true .ok
  v1 == verd &&
  proofCharged v1 == chg &&
  g1.rejected.contains 101 == rej &&
  g1.passed.contains 101 == pas &&
  (v31 == .errProofSenderBarred) == bar31 &&
  (v32 == .errProofSenderBarred) == bar32

theorem proofGateRowsMatch :
    proofGateRows.length = 5 ∧ proofGateRows.all proofGateRowOk = true := by
  decide

def proofSizeRowOk
    (row : Nat × Bool × Nat × Nat × ProofTxSizeVerdict × Bool) : Bool :=
  let (t, hasTo, sz, dlen, verd, chg) := row
  checkProofTxSize t hasTo sz dlen == verd &&
  sizeVerdictCharged verd == chg

theorem proofSizeRowsMatch :
    proofSizeRows.length = 5 ∧ proofSizeRows.all proofSizeRowOk = true := by
  decide

/-- Concrete anti-squatting, duplicate-marker, and canonical-spend replay
    matching the live observations in `markerLiveFlags`. -/
def sampleBadRev : MarkerReveal :=
  ⟨1001, ghostRevealTxType, ⟨.coin, 10⟩, ghostRevealEnvelopeSize, true, true, false⟩

def sampleGoodRev : MarkerReveal :=
  ⟨1002, ghostRevealTxType, ⟨.coin, 10⟩, ghostRevealEnvelopeSize, true, true, true⟩

def sampleDupRev : MarkerReveal :=
  ⟨1003, ghostRevealTxType, ⟨.coin, 10⟩, ghostRevealEnvelopeSize, true, true, true⟩

def sampleSpentRev : MarkerReveal :=
  ⟨1004, ghostRevealTxType, ⟨.coin, 30⟩, ghostRevealEnvelopeSize, true, true, true⟩

theorem markerLiveMatchesModel :
    markerLiveFlags = (false, false, true, true, true, true) ∧
    (let s0 := markerPoolInit (fun _ => false)
     let (s1, outBad, _) := submitReveal s0 sampleBadRev
     let (s2, outGood, _) := submitReveal s1 sampleGoodRev
     let (s3, outDup, _) := submitReveal s2 sampleDupRev
     let s4 := resetMarkers s2 (fun k => k == ⟨.coin, 10⟩) (fun _ => true)
     let (_, outSpent, checkedSpent) := submitReveal (markerPoolInit (fun k => k == ⟨.coin, 30⟩)) sampleSpentRev
     outBad = .badProof ∧ outGood = .admitted ∧ outDup = .markerPending ∧
     s3.held.length = s2.held.length ∧ hasMarker s4 ⟨.coin, 10⟩ = false ∧
     outSpent = .spentCanonical ∧ checkedSpent = false) := by
  decide

def fillSixteenReveals : GhostPoolState :=
  (List.range maxReveals).foldl
    (fun s i => ghostPoolStep s (.admitReveal ⟨2000 + i, ghostRevealEnvelopeSize, 0⟩ true))
    (ghostPoolInit maxBlockGasLimit)

theorem ghostCapMatchesModel :
    ghostCapObservation = (maxReveals, true, maxReveals * ghostRevealEnvelopeSize) ∧
    fillSixteenReveals.reveals.length = maxReveals ∧
    fillSixteenReveals.revealBytes = maxReveals * ghostRevealEnvelopeSize ∧
    fillSixteenReveals.revealBytes ≤ maxBytes ∧
    (ghostPoolStep fillSixteenReveals (.admitReveal ⟨2999, ghostRevealEnvelopeSize, 0⟩ true)).reveals.length = maxReveals := by
  decide

def replaceRowOk (row : Nat × Nat × Nat × Bool × Nat × Bool) : Bool :=
  let (bump, oldP, newP, ok, cnt, removed) := row
  priceBumpOk bump oldP oldP newP newP == ok &&
  cnt == 1 &&
  removed == ok

theorem replaceRowsMatch :
    replaceRows.length = 3 ∧ replaceRows.all replaceRowOk = true := by
  decide

/-- Concrete 5-slot LegacyPool trace matching `evictionObservation` and `replaceRows`. -/
def legacyTraceSample : LegacyPoolState :=
  let mk (h sender nonce price : Nat) (pend : Bool) : AccountTx :=
    ⟨h, sender, nonce, price, price, price, 1, false, pend, false⟩
  let ops : List LegacyOp := [
    .insertOrReplace (mk 1 1 0 100 true),
    .insertOrReplace (mk 2 1 0 100 true), -- equal: rejected
    .insertOrReplace (mk 3 1 0 109 true), -- +9%: rejected
    .insertOrReplace (mk 4 1 0 110 true), -- +10%: replaces hash 1
    .insertOrReplace (mk 5 2 0 200 true),
    .insertOrReplace (mk 6 3 0 210 true),
    .insertOrReplace (mk 7 4 0 220 true),
    .insertOrReplace (mk 8 5 1 230 false),
    .insertOrReplace (mk 9 6 0 50 true),  -- underpriced: rejected
    .insertOrReplace (mk 10 7 0 300 true) -- higher priced: evicts hash 4 (110)
  ]
  ops.foldl legacyStep (legacyPoolInit 5 defaultPriceBump)

theorem evictionMatchesModel :
    evictionObservation = (true, true, true, 5, 5) ∧
    legacyTraceSample.usedSlots = 5 ∧
    legacyTraceSample.entries.length = 5 ∧
    legacyTraceSample.entries.any (fun e => e.hash == 4) = false ∧
    legacyTraceSample.entries.any (fun e => e.hash == 9) = false ∧
    legacyTraceSample.entries.any (fun e => e.hash == 10) = true := by
  decide

end Ghost.TxPool

#print axioms Ghost.TxPool.observedConstantsMatch
#print axioms Ghost.TxPool.routingRowsMatch
#print axioms Ghost.TxPool.publicRootRowsMatch
#print axioms Ghost.TxPool.proofGateRowsMatch
#print axioms Ghost.TxPool.proofSizeRowsMatch
#print axioms Ghost.TxPool.markerLiveMatchesModel
#print axioms Ghost.TxPool.ghostCapMatchesModel
#print axioms Ghost.TxPool.replaceRowsMatch
#print axioms Ghost.TxPool.evictionMatchesModel
