import PirLayout
import SnapshotRing
import ServeBounds
import QueryPrivacy
import PirRows

namespace Ghost.PIRProtocol

-- Verify AST-extracted constants satisfy all protocol structural relations.
theorem layoutConstantsConsistent :
    ringN = 2 ^ logN ∧
    modulusQ = 2 ^ 50 - 16383 ∧
    cellBytes = ringN * pBits / 8 ∧
    headerBytes = 40 ∧
    queryMagic.length = 4 ∧
    answerMagic.length = 4 ∧
    queryMagic ≠ answerMagic ∧
    snapshotInterval = 20 ∧
    tableCount = 8 ∧
    snapshotterSlots = 1 ∧
    bulkServerSlots = 1 ∧
    hintBucketRecordSize = hintBucketHeaderBytes + hintSlots * hintEntryBytes ∧
    hintOverflowRecordSize = hintEntryBytes ∧
    noteRecordSize = 32 + noteBytes + 1 + saltBytes ∧
    defaultPerClient ≤ defaultTotal ∧
    maxTopNodes = 4096 ∧
    maxQueryBytes = 209715240 ∧
    maxAnswerBytes = 234881064 := by
  decide

-- Convert an observed Go shape row into the modeled Shape and check validity + bounds.
def shapeOfObserved (r : ObservedShape) : Shape :=
  ⟨1, r.recordSize, r.records, r.recordsPerCell, r.cellsPerRecord, r.rows, r.cols⟩

def checkObservedShape (r : ObservedShape) : Bool :=
  let s := shapeOfObserved r
  let packOk :=
    if s.recordSize ≤ cellBytes then
      s.cellsPerRecord == 1 && s.recordsPerCell == cellBytes / s.recordSize
    else
      s.recordsPerCell == 1 && s.cellsPerRecord == (s.recordSize + cellBytes - 1) / cellBytes
  decide (0 < s.recordSize) &&
  decide (0 < s.records) &&
  decide (0 < s.recordsPerCell) &&
  decide (0 < s.cellsPerRecord) &&
  packOk &&
  decide (0 < s.rows && s.rows ≤ maxRows) &&
  decide (0 < s.cols && s.cols ≤ maxCols) &&
  decide (s.rows % s.cellsPerRecord = 0) &&
  decide (cellCount s ≤ s.rows * s.cols) &&
  decide (s.rows * (s.cols - 1) < cellCount s) &&
  decide (r.queryBytes = expectedQueryBytes s.cols) &&
  decide (r.answerBytes = expectedAnswerBytes s.rows) &&
  decide (r.queryBytes ≤ maxQueryBytes) &&
  decide (r.answerBytes ≤ maxAnswerBytes) &&
  decide (cellProducts s ≤ maxCellProducts) &&
  decide (macOps s ≤ maxMacOps)

theorem observedShapesValid :
    observedShapes.all checkObservedShape = true := by
  decide

-- Check every live Go refusal row by replaying it through decodeQueryGate and serveRequest.
def decodeErrorCode : DecodeError → Nat
  | .errQueryShape => 1
  | .errStaleSnapshot => 2
  | .errQueryCoefficient => 3

def validZeroCol : List Nat := List.replicate ringN 0
def badCoeffCol : List Nat := modulusQ :: List.replicate (ringN - 1) 0

private theorem validZeroCol_ok :
    (validZeroCol.length == ringN && validZeroCol.all (fun c => decide (c < modulusQ))) = true := by
  simp [validZeroCol, List.length_replicate, List.all_replicate, modulusQ]

private theorem allCoeffsBelowQ_validZero (n : Nat) :
    allCoeffsBelowQ (List.replicate n validZeroCol) = true := by
  simp [allCoeffsBelowQ, List.all_replicate, validZeroCol_ok]

private theorem allCoeffsBelowQ_badCoeff (rest : List (List Nat)) :
    allCoeffsBelowQ (badCoeffCol :: rest) = false := by
  simp [allCoeffsBelowQ, badCoeffCol, modulusQ]

def packetOfRefusal (r : ObservedRefusal) : Shape × QueryPacket :=
  let s : Shape := ⟨1, 380, 300, 10, 1, 6, r.expectedCols⟩
  let cols : List (List Nat) :=
    if r.coeffTooBig then
      match r.expectedCols with
      | 0 => []
      | n + 1 => badCoeffCol :: List.replicate n validZeroCol
    else
      List.replicate r.expectedCols validZeroCol
  let q : QueryPacket :=
    ⟨if r.magicOk then queryMagic else [0, 0, 0, 0],
     if r.seedOk then 1 else 2,
     r.headerCount,
     r.wireLen,
     cols⟩
  (s, q)

def checkObservedRefusal (r : ObservedRefusal) : Bool :=
  let (s, q) := packetOfRefusal r
  let res := serveRequest s true q
  let gotErr :=
    match decodeQueryGate s q with
    | .ok _ => 0
    | .error e => decodeErrorCode e
  decide (gotErr = r.errCode) && decide (gotErr ≠ 0) &&
    (!r.answered) && (res == ⟨none, 0, 0, 0⟩)

private theorem checkObservedRefusal_eq (r : ObservedRefusal)
    (hcols : r.coeffTooBig = true → 0 < r.expectedCols) :
    checkObservedRefusal r =
      let gotErr :=
        if r.wireLen != expectedQueryBytes r.expectedCols then 1
        else if !r.magicOk then 1
        else if !r.seedOk then 2
        else if r.headerCount != r.expectedCols then 1
        else if r.coeffTooBig then 3
        else 0
      decide (gotErr = r.errCode) && decide (gotErr ≠ 0) && (!r.answered) := by
  unfold checkObservedRefusal packetOfRefusal serveRequest decodeQueryGate
  by_cases hlen : r.wireLen = expectedQueryBytes r.expectedCols
  · cases hmag : r.magicOk
    · simp [hlen, queryMagic, decodeErrorCode]
    · cases hseed : r.seedOk
      · simp [hlen, decodeErrorCode]
      · by_cases hcnt : r.headerCount = r.expectedCols
        · cases hcoeff : r.coeffTooBig
          · simp [hlen, hcnt, List.length_replicate, allCoeffsBelowQ_validZero]
          · have hpos := hcols hcoeff
            cases hEC : r.expectedCols with
            | zero => omega
            | succ n =>
              simp [hlen, hcnt, hEC, List.length_replicate, allCoeffsBelowQ_badCoeff, decodeErrorCode]
        · simp [hlen, hcnt, decodeErrorCode]
  · simp [hlen, decodeErrorCode]

private theorem all_cons_true {α : Type} (p : α → Bool) (x : α) (xs : List α)
    (hx : p x = true) (hxs : xs.all p = true) : (x :: xs).all p = true := by
  simp [hx, hxs]

theorem observedRefusalsMatch :
    observedRefusals.all checkObservedRefusal = true := by
  unfold observedRefusals
  repeat
    apply all_cons_true
    · rw [checkObservedRefusal_eq _ (by decide)]
      decide
  rfl

-- Check every live Go distinct-target pair has distinct grid cells yet identical wire/server observables.
def shapeOfPair (p : ObservedPair) : Shape :=
  let rpc := if p.recordSize ≤ cellBytes then cellBytes / p.recordSize else 1
  let cpr := if p.recordSize ≤ cellBytes then 1 else (p.recordSize + cellBytes - 1) / cellBytes
  ⟨1, p.recordSize, p.records, rpc, cpr, p.rows, p.cols⟩

def checkObservedPair (p : ObservedPair) : Bool :=
  let s := shapeOfPair p
  decide (p.idxA ≠ p.idxB) &&
  decide (p.colA ≠ p.colB) &&
  decide (p.rowA ≠ p.rowB) &&
  (locateOpt s p.idxA == some (p.colA, p.rowA)) &&
  (locateOpt s p.idxB == some (p.colB, p.rowB)) &&
  decide (p.queryBytesA = p.queryBytesB) &&
  decide (p.queryBytesA = expectedQueryBytes p.cols) &&
  decide (p.answerBytesA = p.answerBytesB) &&
  decide (p.answerBytesA = expectedAnswerBytes p.rows) &&
  p.queryHeaderEq && p.answerHeaderEq && p.logEq && p.decodedEq

theorem observedPairsEqualShape :
    observedPairs.all checkObservedPair = true := by
  decide

-- Check live Go Snapshotter lifecycle and single-slot eviction rows.
def checkObservedLife (r : ObservedLifecycle) : Bool :=
  decide (r.anchor = snapshotNumber r.head) &&
  decide (r.anchor % snapshotInterval = 0) &&
  decide (r.head - r.anchor < snapshotInterval) &&
  decide (r.retainedCount ≤ snapshotterSlots)

theorem observedLifecycleValid :
    observedLifecycle.all checkObservedLife = true ∧
    (observedLifecycle.map (fun r => r.rebuilds)) = [1, 2, 2, 3] ∧
    (observedLifecycle.map (fun r => r.oldEvicted)) = [false, true, false, true] := by
  decide

-- Check live Go BulkServer restart recovery rows match our BulkServerState transitions.
def observedRestartModel : List BulkServerState :=
  let s0 := BulkServerState.empty
  let s1 := bulkStep s0 (.restartPruned 40)
  let s2 := bulkStep s1 (.updateOk 100 40 59)
  let s3 := bulkStep s2 (.updateOk 200 60 60)
  let s4 := bulkStep s3 (.updateOk 200 60 61)
  [s1, s2, s3, s4]

def checkRestartPair (r : ObservedRestart) (st : BulkServerState) : Bool :=
  decide (r.expectedAnchor = snapshotNumber r.head) &&
  match st.cur with
  | none => (!r.served) && decide (r.tailBlocks = 0)
  | some b =>
      r.served &&
      decide (r.servedAnchor = b.anchorHeight) &&
      decide (r.tailBlocks = b.headHeight - b.anchorHeight) &&
      decide (r.tailBlocks < snapshotInterval)

theorem observedRestartValid :
    observedRestart.length = observedRestartModel.length ∧
    (List.zipWith checkRestartPair observedRestart observedRestartModel).all id = true := by
  decide

-- Check live Go bulk fallback Blocks(after) observations match serveBlocks exactly.
def checkObservedBulk (r : ObservedBulk) : Bool :=
  let blks := serveBlocks r.head r.after
  let first := blks.head?.getD 0
  let last := blks.getLast?.getD 0
  decide (r.anchor = snapshotNumber r.head) &&
  decide (blks.length = r.returned) &&
  decide (r.returned ≤ snapshotInterval - 1) &&
  decide (first = r.firstBlock) &&
  decide (last = r.lastBlock)

theorem observedBulkValid :
    observedBulk.all checkObservedBulk = true := by
  decide

-- Check live Go hint table overflow bounds match buildHintBuckets.
theorem observedHintValid :
    let res := buildHintBuckets [observedHint.bucketTotal]
    res.1 = [⟨observedHint.bucketTotal, observedHint.inlineSlots,
              observedHint.overflowOffset, observedHint.overflowCount⟩] ∧
    res.2 = observedHint.totalOverflow ∧
    observedHint.inlineSlots ≤ hintSlots ∧
    observedHint.overflowOffset + observedHint.overflowCount ≤ observedHint.totalOverflow := by
  decide

end Ghost.PIRProtocol

#print axioms Ghost.PIRProtocol.layoutConstantsConsistent
#print axioms Ghost.PIRProtocol.observedShapesValid
#print axioms Ghost.PIRProtocol.observedRefusalsMatch
#print axioms Ghost.PIRProtocol.observedPairsEqualShape
#print axioms Ghost.PIRProtocol.observedLifecycleValid
#print axioms Ghost.PIRProtocol.observedRestartValid
#print axioms Ghost.PIRProtocol.observedBulkValid
#print axioms Ghost.PIRProtocol.observedHintValid
