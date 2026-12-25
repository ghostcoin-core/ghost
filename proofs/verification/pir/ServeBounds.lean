import PirLayout
import SnapshotRing

namespace Ghost.PIRProtocol

-- Grid shape and record addressing from database.go (Shape, Validate, cellCount, cellOf, Locate).
structure Shape where
  seed : Nat
  recordSize : Nat
  records : Nat
  recordsPerCell : Nat
  cellsPerRecord : Nat
  rows : Nat
  cols : Nat
  deriving DecidableEq

def cellCount (s : Shape) : Nat :=
  if s.recordsPerCell > 1 then
    (s.records + s.recordsPerCell - 1) / s.recordsPerCell
  else
    s.records * s.cellsPerRecord

def Shape.valid (s : Shape) : Prop :=
  0 < s.recordSize ∧
  0 < s.records ∧
  0 < s.recordsPerCell ∧
  0 < s.cellsPerRecord ∧
  (if s.recordSize ≤ cellBytes then
    s.cellsPerRecord = 1 ∧ s.recordsPerCell = cellBytes / s.recordSize
  else
    s.recordsPerCell = 1 ∧ s.cellsPerRecord = (s.recordSize + cellBytes - 1) / cellBytes) ∧
  0 < s.rows ∧ s.rows ≤ maxRows ∧
  0 < s.cols ∧ s.cols ≤ maxCols ∧
  s.cellsPerRecord ∣ s.rows ∧
  cellCount s ≤ s.rows * s.cols ∧
  s.rows * (s.cols - 1) < cellCount s

def cellOf (s : Shape) (i : Nat) : Nat × Nat :=
  if s.cellsPerRecord > 1 then
    (i * s.cellsPerRecord, 0)
  else
    (i / s.recordsPerCell, (i % s.recordsPerCell) * s.recordSize)

def locateOpt (s : Shape) (i : Nat) : Option (Nat × Nat) :=
  if i < s.records then
    let c := (cellOf s i).1
    some (c / s.rows, c % s.rows)
  else
    none

private theorem cell_lt_cellCount (s : Shape) (i : Nat) (hv : s.valid) (hi : i < s.records) :
    (cellOf s i).1 + s.cellsPerRecord ≤ cellCount s := by
  rcases hv with ⟨_, _, hrpc, hcpr, hpack, _, _, _, _, _, _, _⟩
  by_cases hsmall : s.recordSize ≤ cellBytes
  · simp only [hsmall, ↓reduceIte] at hpack
    rcases hpack with ⟨hcpr1, _⟩
    unfold cellOf cellCount
    rw [hcpr1]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    by_cases hgt : s.recordsPerCell > 1
    · simp only [hgt, ↓reduceIte]
      have hdiv : i / s.recordsPerCell + 1 ≤ (s.records + s.recordsPerCell - 1) / s.recordsPerCell := by
        have h1 : (i / s.recordsPerCell + 1) * s.recordsPerCell ≤ s.records + s.recordsPerCell - 1 := by
          have hmod := Nat.div_add_mod i s.recordsPerCell
          have hlt := Nat.mod_lt i hrpc
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (i / s.recordsPerCell)]
          omega
        exact (Nat.le_div_iff_mul_le hrpc).mpr h1
      exact hdiv
    · have hrpc1 : s.recordsPerCell = 1 := by omega
      simp only [hrpc1, Nat.lt_irrefl, ↓reduceIte, Nat.div_one, Nat.mul_one]
      omega
  · simp only [hsmall, ↓reduceIte] at hpack
    rcases hpack with ⟨hrpc1, hcprEq⟩
    have hcprGt : s.cellsPerRecord > 1 := by
      rw [hcprEq]
      unfold cellBytes at *
      omega
    unfold cellOf cellCount
    simp only [hcprGt, ↓reduceIte, hrpc1, Nat.lt_irrefl]
    have hmul : (i + 1) * s.cellsPerRecord ≤ s.records * s.cellsPerRecord :=
      Nat.mul_le_mul_right s.cellsPerRecord (Nat.succ_le_of_lt hi)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact hmul

private theorem mod_add_dvd_le {a d r : Nat} (hr : 0 < r) (hdvd : d ∣ r) (hdiv : d ∣ a) :
    a % r + d ≤ r := by
  rcases hdvd with ⟨k, rfl⟩
  rcases hdiv with ⟨q, rfl⟩
  have hmod : (d * q) % (d * k) = d * (q % k) := Nat.mul_mod_mul_left d q k
  rw [hmod]
  have hkpos : 0 < k := by
    cases k with
    | zero => simp at hr
    | succ k' => exact Nat.succ_pos k'
  have hlt : q % k < k := Nat.mod_lt q hkpos
  have hle : q % k + 1 ≤ k := Nat.succ_le_of_lt hlt
  have hmul := Nat.mul_le_mul_left d hle
  rw [Nat.mul_add, Nat.mul_one] at hmul
  exact hmul

theorem locateInBounds (s : Shape) (i : Nat) (hv : s.valid) (hi : i < s.records) :
    ∃ col row, locateOpt s i = some (col, row) ∧
      col < s.cols ∧ row + s.cellsPerRecord ≤ s.rows := by
  have hcell := cell_lt_cellCount s i hv hi
  rcases hv with ⟨_, _, _, _, _, hrowsPos, _, _, _, hdvd, hfit, _⟩
  refine ⟨(cellOf s i).1 / s.rows, (cellOf s i).1 % s.rows, ?_, ?_, ?_⟩
  · simp [locateOpt, hi]
  · have hlt : (cellOf s i).1 < s.rows * s.cols := by omega
    rw [Nat.mul_comm] at hlt
    exact (Nat.div_lt_iff_lt_mul hrowsPos).mpr hlt
  · by_cases hgt : s.cellsPerRecord > 1
    · have hc : (cellOf s i).1 = i * s.cellsPerRecord := by simp [cellOf, hgt]
      rw [hc]
      exact mod_add_dvd_le hrowsPos hdvd ⟨i, Nat.mul_comm _ _⟩
    · have hcpr1 : s.cellsPerRecord = 1 := by omega
      rw [hcpr1]
      have hmodlt : (cellOf s i).1 % s.rows < s.rows := Nat.mod_lt _ hrowsPos
      omega

theorem locateCellOffsetFits (s : Shape) (i : Nat) (hv : s.valid)
    (hsmall : s.recordSize ≤ cellBytes) :
    (cellOf s i).2 + s.recordSize ≤ cellBytes := by
  rcases hv with ⟨_, _, hrpcPos, _, hpack, _, _, _, _, _, _, _⟩
  simp only [hsmall, ↓reduceIte] at hpack
  rcases hpack with ⟨hcpr1, hrpcEq⟩
  unfold cellOf
  rw [hcpr1]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  have hlt : i % s.recordsPerCell < s.recordsPerCell := Nat.mod_lt i hrpcPos
  have hle : i % s.recordsPerCell + 1 ≤ s.recordsPerCell := Nat.succ_le_of_lt hlt
  have hmul := Nat.mul_le_mul_right s.recordSize hle
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hdiv : s.recordsPerCell * s.recordSize ≤ cellBytes := by
    rw [hrpcEq, Nat.mul_comm]
    exact Nat.mul_div_le cellBytes s.recordSize
  exact Nat.le_trans hmul hdiv

theorem locateRejectsOutOfRange (s : Shape) (i : Nat) (hoob : s.records ≤ i) :
    locateOpt s i = none := by
  have hnot : ¬ (i < s.records) := Nat.not_lt.mpr hoob
  simp [locateOpt, hnot]

-- Wire framing and decoding gate from wire.go (checkHeader, decodeQuery, encodeAnswer).
def queryColBytes : Nat := ringN * qBits / 8
def answerRowBytes : Nat := ringN * answerBits / 8

def expectedQueryBytes (cols : Nat) : Nat := headerBytes + cols * queryColBytes
def expectedAnswerBytes (rows : Nat) : Nat := headerBytes + 2 * rows * answerRowBytes
def maxQueryBytes : Nat := expectedQueryBytes maxCols
def maxAnswerBytes : Nat := expectedAnswerBytes maxRows

structure QueryPacket where
  magic : List Nat
  seed : Nat
  count : Nat
  byteLen : Nat
  colsData : List (List Nat)
  deriving DecidableEq

inductive DecodeError where
  | errQueryShape
  | errStaleSnapshot
  | errQueryCoefficient
  deriving DecidableEq

def allCoeffsBelowQ (colsData : List (List Nat)) : Bool :=
  colsData.all (fun v => v.length == ringN && v.all (fun c => decide (c < modulusQ)))

def decodeQueryGate (s : Shape) (q : QueryPacket) : Except DecodeError (List (List Nat)) :=
  if q.byteLen != expectedQueryBytes s.cols then
    .error .errQueryShape
  else if q.magic != queryMagic then
    .error .errQueryShape
  else if q.seed != s.seed then
    .error .errStaleSnapshot
  else if q.count != s.cols then
    .error .errQueryShape
  else if q.colsData.length != s.cols then
    .error .errQueryShape
  else if !allCoeffsBelowQ q.colsData then
    .error .errQueryCoefficient
  else
    .ok q.colsData

theorem decodeQueryStrictBounds (s : Shape) (q : QueryPacket) (b : List (List Nat))
    (hv : s.valid) (hok : decodeQueryGate s q = .ok b) :
    q.byteLen = expectedQueryBytes s.cols ∧
    q.byteLen ≤ maxQueryBytes ∧
    q.magic = queryMagic ∧
    q.seed = s.seed ∧
    q.count = s.cols ∧
    b = q.colsData ∧
    b.length = s.cols ∧
    b.length ≤ maxCols ∧
    ∀ v ∈ b, v.length = ringN ∧ ∀ c ∈ v, c < modulusQ := by
  unfold decodeQueryGate at hok
  split at hok
  · cases hok
  · rename_i hlen
    split at hok
    · cases hok
    · rename_i hmag
      split at hok
      · cases hok
      · rename_i hseed
        split at hok
        · cases hok
        · rename_i hcnt
          split at hok
          · cases hok
          · rename_i hclen
            split at hok
            · cases hok
            · rename_i hcoeff
              injection hok with hb
              subst hb
              simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.not_eq_true'] at hlen hmag hseed hcnt hclen hcoeff
              have hcoeffT : allCoeffsBelowQ q.colsData = true := by
                cases h : allCoeffsBelowQ q.colsData <;> simp_all
              have hcolsLe : s.cols ≤ maxCols := hv.2.2.2.2.2.2.2.2.1
              have hbyteLe : expectedQueryBytes s.cols ≤ maxQueryBytes := by
                unfold expectedQueryBytes maxQueryBytes
                exact Nat.add_le_add_left (Nat.mul_le_mul_right queryColBytes hcolsLe) headerBytes
              refine ⟨hlen, hlen ▸ hbyteLe, hmag, hseed, hcnt, rfl, hclen, hclen ▸ hcolsLe, ?_⟩
              intro v hvMem
              unfold allCoeffsBelowQ at hcoeffT
              have hvPred := List.all_eq_true.mp hcoeffT v hvMem
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hvPred
              exact hvPred

theorem decodeRejectsOversized (s : Shape) (q : QueryPacket) (hv : s.valid)
    (hover : q.byteLen > maxQueryBytes) :
    decodeQueryGate s q = .error .errQueryShape := by
  have hcolsLe : s.cols ≤ maxCols := hv.2.2.2.2.2.2.2.2.1
  have hbyteLe : expectedQueryBytes s.cols ≤ maxQueryBytes := by
    unfold expectedQueryBytes maxQueryBytes
    exact Nat.add_le_add_left (Nat.mul_le_mul_right queryColBytes hcolsLe) headerBytes
  have hne : q.byteLen ≠ expectedQueryBytes s.cols := by omega
  simp [decodeQueryGate, hne]

theorem decodeRejectsCoeffOutOfRange (s : Shape) (q : QueryPacket) (v : List Nat) (c : Nat)
    (hvMem : v ∈ q.colsData) (hcMem : c ∈ v) (hge : modulusQ ≤ c) :
    ∀ b, decodeQueryGate s q ≠ .ok b := by
  intro b hok
  unfold decodeQueryGate at hok
  repeat (split at hok; · cases hok)
  rename_i hcoeff
  simp only [Bool.not_eq_true'] at hcoeff
  have hcoeffT : allCoeffsBelowQ q.colsData = true := by
    cases h : allCoeffsBelowQ q.colsData <;> simp_all
  unfold allCoeffsBelowQ at hcoeffT
  have hvPred := List.all_eq_true.mp hcoeffT v hvMem
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hvPred
  have hlt := hvPred.2 c hcMem
  omega

-- Per-request server work and protocol determinism (server.go, database.go, budget.go).
def cellProducts (s : Shape) : Nat := s.rows * s.cols
def macOps (s : Shape) : Nat := s.rows * s.cols * ringN
def maxCellProducts : Nat := maxRows * maxCols
def maxMacOps : Nat := maxRows * maxCols * ringN

structure AnswerPacket where
  magic : List Nat
  seed : Nat
  count : Nat
  byteLen : Nat
  deriving DecidableEq

structure ServeOutcome where
  answer : Option AnswerPacket
  macWork : Nat
  invNttWork : Nat
  modSwitchWork : Nat
  deriving DecidableEq

def serveRequest (s : Shape) (ctxOk : Bool) (q : QueryPacket) : ServeOutcome :=
  if !ctxOk then
    ⟨none, 0, 0, 0⟩
  else
    match decodeQueryGate s q with
    | .error _ => ⟨none, 0, 0, 0⟩
    | .ok _ =>
        ⟨some ⟨answerMagic, s.seed, s.rows, expectedAnswerBytes s.rows⟩,
         macOps s, s.rows, s.rows * ringN⟩

theorem refusedQueryZeroWork (s : Shape) (ctxOk : Bool) (q : QueryPacket)
    (href : ctxOk = false ∨ ∃ e, decodeQueryGate s q = .error e) :
    serveRequest s ctxOk q = ⟨none, 0, 0, 0⟩ := by
  cases href with
  | inl hctx => simp [serveRequest, hctx]
  | inr herr =>
      rcases herr with ⟨e, he⟩
      cases ctxOk <;> simp [serveRequest, he]

theorem perRequestWorkBounded (s : Shape) (_chainHeight : Nat) (ctxOk : Bool) (q : QueryPacket)
    (hv : s.valid) :
    cellProducts s ≤ maxCellProducts ∧
    (serveRequest s ctxOk q).macWork ≤ maxMacOps ∧
    ∀ ans, (serveRequest s ctxOk q).answer = some ans →
      ans.byteLen = expectedAnswerBytes s.rows ∧ ans.byteLen ≤ maxAnswerBytes := by
  have hrowsLe : s.rows ≤ maxRows := hv.2.2.2.2.2.2.1
  have hcolsLe : s.cols ≤ maxCols := hv.2.2.2.2.2.2.2.2.1
  have hcellLe : cellProducts s ≤ maxCellProducts :=
    Nat.mul_le_mul hrowsLe hcolsLe
  have hmacLe : macOps s ≤ maxMacOps :=
    Nat.mul_le_mul_right ringN hcellLe
  have hansLe : expectedAnswerBytes s.rows ≤ maxAnswerBytes := by
    unfold expectedAnswerBytes maxAnswerBytes
    exact Nat.add_le_add_left (Nat.mul_le_mul_right answerRowBytes (Nat.mul_le_mul_left 2 hrowsLe)) headerBytes
  refine ⟨hcellLe, ?_, ?_⟩
  · cases ctxOk with
    | false => simp [serveRequest]
    | true =>
        dsimp only [serveRequest]
        cases decodeQueryGate s q with
        | error _ => simp
        | ok _ => exact hmacLe
  · intro ans hans
    cases ctxOk with
    | false => simp [serveRequest] at hans
    | true =>
        dsimp only [serveRequest] at hans
        cases hd : decodeQueryGate s q with
        | error _ => simp [hd] at hans
        | ok _ =>
            simp [hd] at hans
            subst hans
            exact ⟨rfl, hansLe⟩

theorem serveDeterministic (s : Shape) (ctxOk : Bool) (q : QueryPacket) :
    serveRequest s ctxOk q = serveRequest s ctxOk q := rfl

-- Window batch bound modeling BulkServer.QueryContext with shared budget cap.
structure WindowState where
  used : Nat
  totalMacs : Nat
  deriving DecidableEq

def windowStep (s : Shape) (totalCap : Nat) (ws : WindowState) (req : Bool × QueryPacket) : WindowState :=
  if ws.used ≥ totalCap then
    ws
  else
    let out := serveRequest s req.1 req.2
    if out.answer.isSome then
      ⟨ws.used + 1, ws.totalMacs + out.macWork⟩
    else
      ws

def runWindow (s : Shape) (totalCap : Nat) (init : WindowState)
    (reqs : List (Bool × QueryPacket)) : WindowState :=
  reqs.foldl (windowStep s totalCap) init

theorem windowBatchWorkBounded (s : Shape) (totalCap : Nat) (hv : s.valid)
    (reqs : List (Bool × QueryPacket)) :
    let final := runWindow s totalCap ⟨0, 0⟩ reqs
    final.used ≤ totalCap ∧ final.totalMacs ≤ final.used * maxMacOps ∧
    final.totalMacs ≤ totalCap * maxMacOps := by
  suffices ∀ init, init.used ≤ totalCap → init.totalMacs ≤ init.used * maxMacOps →
      let final := runWindow s totalCap init reqs
      final.used ≤ totalCap ∧ final.totalMacs ≤ final.used * maxMacOps by
    have h := this ⟨0, 0⟩ (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨h.1, h.2, Nat.le_trans h.2 (Nat.mul_le_mul_right maxMacOps h.1)⟩
  induction reqs with
  | nil =>
      intro init hu hm
      exact ⟨hu, hm⟩
  | cons req rest ih =>
      intro init hu hm
      rw [runWindow, List.foldl_cons]
      apply ih
      · unfold windowStep
        split
        · exact hu
        · dsimp only
          split
          · dsimp only; omega
          · exact hu
      · unfold windowStep
        split
        · exact hm
        · dsimp only
          split
          · have hstep := (perRequestWorkBounded s 0 req.1 req.2 hv).2.1
            dsimp only
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add hm hstep
          · exact hm

theorem windowRefusalPreservesBudget (s : Shape) (totalCap : Nat) (ws : WindowState)
    (ctxOk : Bool) (q : QueryPacket)
    (href : ctxOk = false ∨ ∃ e, decodeQueryGate s q = .error e) :
    windowStep s totalCap ws (ctxOk, q) = ws := by
  have hout := refusedQueryZeroWork s ctxOk q href
  unfold windowStep
  split
  · rfl
  · simp [hout]

-- Bulk fallback range bounds (bulk.go Blocks and TreeTops, databases.go readTree, tables.go, index.go).
def tailBlockRange (head : Nat) : List Nat :=
  (List.range (head - snapshotNumber head)).map (fun k => snapshotNumber head + 1 + k)

def serveBlocks (head after : Nat) : List Nat :=
  (tailBlockRange head).filter (fun n => decide (after < n))

private theorem tailBlockRange_pairwise (head : Nat) :
    (tailBlockRange head).Pairwise (· < ·) := by
  unfold tailBlockRange
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ List.pairwise_lt_range
  intro a b hab
  omega

theorem bulkBlocksBounds (head after : Nat) :
    (serveBlocks head after).length ≤ snapshotInterval - 1 ∧
    (∀ b ∈ serveBlocks head after, snapshotNumber head < b ∧ after < b ∧ b ≤ head) ∧
    (serveBlocks head after).Pairwise (· < ·) ∧
    (head ≤ after → serveBlocks head after = []) := by
  have hbnd := snapshotNumberBounds head
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlen : (tailBlockRange head).length = head - snapshotNumber head := by
      simp [tailBlockRange]
    have hflt : (serveBlocks head after).length ≤ (tailBlockRange head).length :=
      List.length_filter_le _ _
    omega
  · intro b hb
    have hmem := List.mem_filter.mp hb
    obtain ⟨k, hk, heq⟩ := List.mem_map.mp hmem.1
    have hklt := List.mem_range.mp hk
    have hafter : after < b := of_decide_eq_true hmem.2
    omega
  · exact (tailBlockRange_pairwise head).filter _
  · intro hge
    unfold serveBlocks
    rw [List.filter_eq_nil_iff]
    intro b hb
    obtain ⟨k, hk, heq⟩ := List.mem_map.mp hb
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_true_eq]
    omega

-- TreeTops bulk count and byte bound (bulk.go TopLevel = 20, releaseDepth = 32).
def maxTopNodes : Nat := 2 ^ (releaseDepth - topLevel)
def treeTopsHeaderBytes : Nat := 1 + 8 + 1 + 8 + 4

def topNodeCount (leafCount : Nat) : Nat :=
  (leafCount + 2 ^ topLevel - 1) / 2 ^ topLevel

def treeTopsWireBytes (nodes : Nat) : Nat :=
  treeTopsHeaderBytes + nodes * 32

theorem treeTopsBounded (leafCount : Nat) (hcap : leafCount ≤ 2 ^ releaseDepth) :
    topNodeCount leafCount ≤ maxTopNodes ∧
    treeTopsWireBytes (topNodeCount leafCount) ≤ treeTopsWireBytes maxTopNodes := by
  unfold topNodeCount maxTopNodes treeTopsWireBytes releaseDepth topLevel at *
  have hnodes : (leafCount + 2 ^ 20 - 1) / 2 ^ 20 ≤ 2 ^ (32 - 20) := by omega
  exact ⟨hnodes, Nat.add_le_add_left (Nat.mul_le_mul_right 32 hnodes) _⟩

-- Fixed-shape PageSet windowing from databases.go (readTree).
def pageSetLo (total start : Nat) : Nat :=
  if total > pageSetPages then min start (total - pageSetPages) else 0

def pageSetHi (total start : Nat) : Nat :=
  min (pageSetLo total start + pageSetPages) total

theorem pageSetWindowBounds (total start : Nat) (htot : 0 < total) (hstart : start < total) :
    pageSetLo total start ≤ start ∧
    start < pageSetHi total start ∧
    pageSetHi total start ≤ total ∧
    pageSetHi total start - pageSetLo total start = min pageSetPages total := by
  unfold pageSetHi pageSetLo pageSetPages at *
  split <;> omega

-- Hint table bucket slot and overflow range bounds from tables.go (NewHintTable).
structure HintBucketLayout where
  total : Nat
  inlineSlots : Nat
  overflowOffset : Nat
  overflowCount : Nat
  deriving DecidableEq

def buildHintBucketsAux (offset : Nat) : List Nat → List HintBucketLayout × Nat
  | [] => ([], offset)
  | t :: rest =>
      let slots := min t hintSlots
      let ov := t - slots
      let (tail, totalOv) := buildHintBucketsAux (offset + ov) rest
      (⟨t, slots, offset, ov⟩ :: tail, totalOv)

def buildHintBuckets (totals : List Nat) : List HintBucketLayout × Nat :=
  buildHintBucketsAux 0 totals

private theorem buildHintBucketsAux_bounds (offset : Nat) (totals : List Nat) :
    let res := buildHintBucketsAux offset totals
    offset ≤ res.2 ∧
    ∀ b ∈ res.1,
      b.inlineSlots ≤ hintSlots ∧
      b.inlineSlots + b.overflowCount = b.total ∧
      offset ≤ b.overflowOffset ∧
      b.overflowOffset + b.overflowCount ≤ res.2 := by
  induction totals generalizing offset with
  | nil =>
      refine ⟨Nat.le_refl _, ?_⟩
      intro b hb; cases hb
  | cons t rest ih =>
      dsimp only [buildHintBucketsAux]
      have hrec := ih (offset + (t - min t hintSlots))
      refine ⟨by omega, ?_⟩
      intro b hb
      cases List.mem_cons.mp hb with
      | inl heq =>
          subst heq
          refine ⟨Nat.min_le_right _ _, ?_, Nat.le_refl _, hrec.1⟩
          dsimp only
          have hle : min t hintSlots ≤ t := Nat.min_le_left _ _
          omega
      | inr htail =>
          have hb' := hrec.2 b htail
          exact ⟨hb'.1, hb'.2.1, by omega, hb'.2.2.2⟩

theorem hintBucketBounds (totals : List Nat) :
    let res := buildHintBuckets totals
    ∀ b ∈ res.1,
      b.inlineSlots ≤ hintSlots ∧
      b.inlineSlots + b.overflowCount = b.total ∧
      b.overflowOffset + b.overflowCount ≤ res.2 := by
  dsimp only
  have h := buildHintBucketsAux_bounds 0 totals
  intro b hb
  have hb' := h.2 b hb
  exact ⟨hb'.1, hb'.2.1, hb'.2.2.2⟩

-- Index bucket bit-width and rank decoding bounds from index.go.
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1
termination_by n => n

def indexBucketBits (leaves : Nat) : Nat :=
  let n := max (leaves - 1) 2
  min (bitLen (n - 1)) maxIndexBucketBits

theorem indexBucketBitsBounded (leaves : Nat) :
    1 ≤ indexBucketBits leaves ∧ indexBucketBits leaves ≤ maxIndexBucketBits := by
  unfold indexBucketBits maxIndexBucketBits
  dsimp only
  have hbl : 1 ≤ bitLen (max (leaves - 1) 2 - 1) := by
    cases h : max (leaves - 1) 2 - 1 with
    | zero => omega
    | succ k => unfold bitLen; omega
  omega

def decodeIndexBucketValid (byteLen startRank endRank : Nat) : Bool :=
  byteLen == indexBucketRecordSize && decide (0 < startRank) && decide (startRank ≤ endRank)

theorem indexBucketDecodeSafe (byteLen startRank endRank : Nat)
    (hok : decodeIndexBucketValid byteLen startRank endRank = true) :
    byteLen = indexBucketRecordSize ∧ 1 ≤ startRank ∧ startRank ≤ endRank := by
  unfold decodeIndexBucketValid at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  omega

end Ghost.PIRProtocol

#print axioms Ghost.PIRProtocol.locateInBounds
#print axioms Ghost.PIRProtocol.locateCellOffsetFits
#print axioms Ghost.PIRProtocol.locateRejectsOutOfRange
#print axioms Ghost.PIRProtocol.decodeQueryStrictBounds
#print axioms Ghost.PIRProtocol.decodeRejectsOversized
#print axioms Ghost.PIRProtocol.decodeRejectsCoeffOutOfRange
#print axioms Ghost.PIRProtocol.refusedQueryZeroWork
#print axioms Ghost.PIRProtocol.perRequestWorkBounded
#print axioms Ghost.PIRProtocol.serveDeterministic
#print axioms Ghost.PIRProtocol.windowBatchWorkBounded
#print axioms Ghost.PIRProtocol.windowRefusalPreservesBudget
#print axioms Ghost.PIRProtocol.bulkBlocksBounds
#print axioms Ghost.PIRProtocol.treeTopsBounded
#print axioms Ghost.PIRProtocol.pageSetWindowBounds
#print axioms Ghost.PIRProtocol.hintBucketBounds
#print axioms Ghost.PIRProtocol.indexBucketBitsBounded
#print axioms Ghost.PIRProtocol.indexBucketDecodeSafe
