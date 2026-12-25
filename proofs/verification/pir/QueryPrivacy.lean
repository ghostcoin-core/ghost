import PirLayout
import SnapshotRing
import ServeBounds

namespace Ghost.PIRProtocol

-- Query-shape, wire-metadata, and server-execution non-interference (client.go, wire.go, server.go, bulk.go).
--
-- Scope note: The theorems below prove zero structural, byte-length, wire-header,
-- log-metadata, or server-execution-step leakage of the target record index
-- across distinct row/column positions in the same snapshot grid, and key
-- independence of bulk fallback reads. Cryptographic indistinguishability of the
-- ciphertext coefficient values b_j = a_j * s + e_j + Delta * [j == col] from
-- uniform elements of R_q is a separate Ring-LWE hardness assumption outside
-- this proof.

def mulMod (a b : Nat) : Nat := (a * b) % modulusQ

theorem mulModRange (a b : Nat) : mulMod a b < modulusQ :=
  Nat.mod_lt (a * b) (by decide)

-- Client query builder modeling Client.Query + Client.encrypt + encodeQuery (client.go, wire.go).
-- The target column enters only inside the NTT-domain error/message polynomial eNTT col j k.
def buildClientQuery (s : Shape) (idx : Nat)
    (pubA : Nat → Nat → Nat) (sHat : Nat → Nat)
    (eNTT : Nat → Nat → Nat → Nat) : Option QueryPacket :=
  match locateOpt s idx with
  | none => none
  | some (col, _) =>
      let colsData := (List.range s.cols).map (fun j =>
        (List.range ringN).map (fun k => addMod (mulMod (pubA j k) (sHat k)) (eNTT col j k)))
      some ⟨queryMagic, s.seed, s.cols, expectedQueryBytes s.cols, colsData⟩

structure QueryEnvelope where
  magic : List Nat
  seed : Nat
  count : Nat
  byteLen : Nat
  colCount : Nat
  polyDegree : Nat
  deriving DecidableEq

def queryEnvelope (q : QueryPacket) : QueryEnvelope :=
  ⟨q.magic, q.seed, q.count, q.byteLen, q.colsData.length, ringN⟩

structure ClientWork where
  binomialSamples : Nat
  forwardNttCalls : Nat
  deriving DecidableEq

def clientWork (s : Shape) (idx : Nat) : Option ClientWork :=
  match locateOpt s idx with
  | none => none
  | some _ => some ⟨s.cols * ringN, 1 + s.cols⟩

structure ServerView where
  accepted : Bool
  queryBytes : Nat
  answerHeader : Option AnswerPacket
  decodeChecks : Nat
  macSteps : Nat
  invNttSteps : Nat
  modSwitchSteps : Nat
  logSnapshot : Nat
  logQueryLen : Nat
  logAnswerLen : Nat
  deriving DecidableEq

def serverView (s : Shape) (q : QueryPacket) : ServerView :=
  let out := serveRequest s true q
  match out.answer with
  | none => ⟨false, q.byteLen, none, 0, 0, 0, 0, s.seed, q.byteLen, 0⟩
  | some ans =>
      ⟨true, q.byteLen, some ans, s.cols * ringN,
       out.macWork, out.invNttWork, out.modSwitchWork,
       s.seed, q.byteLen, ans.byteLen⟩

theorem clientQueryAlwaysAccepted (s : Shape) (idx : Nat)
    (pubA : Nat → Nat → Nat) (sHat : Nat → Nat) (eNTT : Nat → Nat → Nat → Nat)
    (hv : s.valid) (hi : idx < s.records)
    (he : ∀ col j k, eNTT col j k < modulusQ) :
    ∃ q, buildClientQuery s idx pubA sHat eNTT = some q ∧
      decodeQueryGate s q = .ok q.colsData ∧
      q.byteLen = expectedQueryBytes s.cols ∧
      queryEnvelope q = ⟨queryMagic, s.seed, s.cols, expectedQueryBytes s.cols, s.cols, ringN⟩ := by
  obtain ⟨col, row, hloc, _, _⟩ := locateInBounds s idx hv hi
  refine ⟨⟨queryMagic, s.seed, s.cols, expectedQueryBytes s.cols,
    (List.range s.cols).map (fun j =>
      (List.range ringN).map (fun k => addMod (mulMod (pubA j k) (sHat k)) (eNTT col j k)))⟩, ?_, ?_, rfl, ?_⟩
  · simp [buildClientQuery, hloc]
  · have hall : allCoeffsBelowQ
        ((List.range s.cols).map (fun j =>
          (List.range ringN).map (fun k => addMod (mulMod (pubA j k) (sHat k)) (eNTT col j k)))) = true := by
      unfold allCoeffsBelowQ
      rw [List.all_eq_true]
      intro v hvMem
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hvMem
      simp only [Bool.and_eq_true, beq_iff_eq, List.length_map, List.length_range, true_and]
      rw [List.all_eq_true]
      intro c hcMem
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hcMem
      exact decide_eq_true (addModRange _ _ (mulModRange _ _) (he col j k))
    simp [decodeQueryGate, hall]
  · simp [queryEnvelope]

theorem queryWireLengthIndependent (s : Shape) (i j : Nat)
    (pubA : Nat → Nat → Nat) (sHat1 sHat2 : Nat → Nat)
    (e1 e2 : Nat → Nat → Nat → Nat)
    (hv : s.valid) (hi : i < s.records) (hj : j < s.records)
    (he1 : ∀ col c k, e1 col c k < modulusQ) (he2 : ∀ col c k, e2 col c k < modulusQ) :
    ∃ q1 q2,
      buildClientQuery s i pubA sHat1 e1 = some q1 ∧
      buildClientQuery s j pubA sHat2 e2 = some q2 ∧
      q1.byteLen = q2.byteLen ∧
      q1.byteLen = expectedQueryBytes s.cols := by
  obtain ⟨q1, hq1, _, hlen1, _⟩ := clientQueryAlwaysAccepted s i pubA sHat1 e1 hv hi he1
  obtain ⟨q2, hq2, _, hlen2, _⟩ := clientQueryAlwaysAccepted s j pubA sHat2 e2 hv hj he2
  exact ⟨q1, q2, hq1, hq2, hlen1.trans hlen2.symm, hlen1⟩

theorem queryEnvelopeIndependent (s : Shape) (i j : Nat)
    (pubA : Nat → Nat → Nat) (sHat1 sHat2 : Nat → Nat)
    (e1 e2 : Nat → Nat → Nat → Nat)
    (hv : s.valid) (hi : i < s.records) (hj : j < s.records)
    (he1 : ∀ col c k, e1 col c k < modulusQ) (he2 : ∀ col c k, e2 col c k < modulusQ) :
    ∃ q1 q2,
      buildClientQuery s i pubA sHat1 e1 = some q1 ∧
      buildClientQuery s j pubA sHat2 e2 = some q2 ∧
      queryEnvelope q1 = queryEnvelope q2 := by
  obtain ⟨q1, hq1, _, _, henv1⟩ := clientQueryAlwaysAccepted s i pubA sHat1 e1 hv hi he1
  obtain ⟨q2, hq2, _, _, henv2⟩ := clientQueryAlwaysAccepted s j pubA sHat2 e2 hv hj he2
  exact ⟨q1, q2, hq1, hq2, henv1.trans henv2.symm⟩

theorem serverExecutionIndependent (s : Shape) (i j : Nat)
    (pubA : Nat → Nat → Nat) (sHat1 sHat2 : Nat → Nat)
    (e1 e2 : Nat → Nat → Nat → Nat)
    (hv : s.valid) (hi : i < s.records) (hj : j < s.records)
    (he1 : ∀ col c k, e1 col c k < modulusQ) (he2 : ∀ col c k, e2 col c k < modulusQ) :
    ∃ q1 q2,
      buildClientQuery s i pubA sHat1 e1 = some q1 ∧
      buildClientQuery s j pubA sHat2 e2 = some q2 ∧
      serverView s q1 = serverView s q2 ∧
      (serverView s q1).accepted = true ∧
      (serverView s q1).macSteps = macOps s := by
  obtain ⟨q1, hq1, hdec1, hlen1, _⟩ := clientQueryAlwaysAccepted s i pubA sHat1 e1 hv hi he1
  obtain ⟨q2, hq2, hdec2, hlen2, _⟩ := clientQueryAlwaysAccepted s j pubA sHat2 e2 hv hj he2
  refine ⟨q1, q2, hq1, hq2, ?_, ?_, ?_⟩
  · simp [serverView, serveRequest, hdec1, hdec2, hlen1, hlen2]
  · simp [serverView, serveRequest, hdec1]
  · simp [serverView, serveRequest, hdec1]

theorem distinctTargetSameObservation (s : Shape) (i j col1 row1 col2 row2 : Nat)
    (pubA : Nat → Nat → Nat) (sHat1 sHat2 : Nat → Nat)
    (e1 e2 : Nat → Nat → Nat → Nat)
    (hv : s.valid) (hi : i < s.records) (hj : j < s.records)
    (_hdistinct : i ≠ j)
    (_hloc1 : locateOpt s i = some (col1, row1))
    (_hloc2 : locateOpt s j = some (col2, row2))
    (_hcellDiff : col1 ≠ col2 ∨ row1 ≠ row2)
    (he1 : ∀ col c k, e1 col c k < modulusQ) (he2 : ∀ col c k, e2 col c k < modulusQ) :
    ∃ q1 q2,
      buildClientQuery s i pubA sHat1 e1 = some q1 ∧
      buildClientQuery s j pubA sHat2 e2 = some q2 ∧
      q1.byteLen = q2.byteLen ∧
      queryEnvelope q1 = queryEnvelope q2 ∧
      serverView s q1 = serverView s q2 := by
  obtain ⟨q1, hq1, hdec1, hlen1, henv1⟩ := clientQueryAlwaysAccepted s i pubA sHat1 e1 hv hi he1
  obtain ⟨q2, hq2, hdec2, hlen2, henv2⟩ := clientQueryAlwaysAccepted s j pubA sHat2 e2 hv hj he2
  refine ⟨q1, q2, hq1, hq2, hlen1.trans hlen2.symm, henv1.trans henv2.symm, ?_⟩
  simp [serverView, serveRequest, hdec1, hdec2, hlen1, hlen2]

theorem clientWorkIndependent (s : Shape) (i j : Nat)
    (hv : s.valid) (hi : i < s.records) (hj : j < s.records) :
    clientWork s i = clientWork s j ∧
    clientWork s i = some ⟨s.cols * ringN, 1 + s.cols⟩ := by
  obtain ⟨_, _, hloc1, _, _⟩ := locateInBounds s i hv hi
  obtain ⟨_, _, hloc2, _, _⟩ := locateInBounds s j hv hj
  simp [clientWork, hloc1, hloc2]

-- Bulk fallback key independence (bulk.go Header/Tops/Blocks, databases.go PageSet).
structure BulkPublicState where
  headerId : Nat
  anchorHeight : Nat
  headHeight : Nat
  topNodes : Nat
  deriving DecidableEq

def bulkHeaderForWallet (st : BulkPublicState) (_walletKey : Nat) : Nat := st.headerId
def bulkTopsForWallet (st : BulkPublicState) (_walletKey : Nat) : Nat := st.topNodes
def bulkBlocksForWallet (st : BulkPublicState) (after : Nat) (_walletKey : Nat) : List Nat :=
  serveBlocks st.headHeight after

theorem bulkEndpointsWalletIndependent (st : BulkPublicState) (after k1 k2 : Nat) :
    bulkHeaderForWallet st k1 = bulkHeaderForWallet st k2 ∧
    bulkTopsForWallet st k1 = bulkTopsForWallet st k2 ∧
    bulkBlocksForWallet st after k1 = bulkBlocksForWallet st after k2 :=
  ⟨rfl, rfl, rfl⟩

-- Fixed-shape PageSet fetch independent of which page/wallet key triggered the read.
def bulkPageSetLen (totalPages targetPage : Nat) : Nat :=
  pageSetHi totalPages targetPage - pageSetLo totalPages targetPage

theorem bulkPageSetShapeIndependent (totalPages p1 p2 : Nat)
    (htot : 0 < totalPages) (hp1 : p1 < totalPages) (hp2 : p2 < totalPages) :
    bulkPageSetLen totalPages p1 = bulkPageSetLen totalPages p2 ∧
    bulkPageSetLen totalPages p1 = min pageSetPages totalPages := by
  have h1 := (pageSetWindowBounds totalPages p1 htot hp1).2.2.2
  have h2 := (pageSetWindowBounds totalPages p2 htot hp2).2.2.2
  unfold bulkPageSetLen
  exact ⟨h1.trans h2.symm, h1⟩

theorem bulkSmallTreeIdenticalRange (totalPages p1 p2 : Nat)
    (hsmall : totalPages ≤ pageSetPages) :
    pageSetLo totalPages p1 = pageSetLo totalPages p2 ∧
    pageSetHi totalPages p1 = pageSetHi totalPages p2 ∧
    pageSetLo totalPages p1 = 0 ∧
    pageSetHi totalPages p1 = totalPages := by
  unfold pageSetHi pageSetLo pageSetPages at *
  have hnot : ¬ (totalPages > 8) := by omega
  simp [hnot, Nat.min_eq_right hsmall]

end Ghost.PIRProtocol

#print axioms Ghost.PIRProtocol.mulModRange
#print axioms Ghost.PIRProtocol.clientQueryAlwaysAccepted
#print axioms Ghost.PIRProtocol.queryWireLengthIndependent
#print axioms Ghost.PIRProtocol.queryEnvelopeIndependent
#print axioms Ghost.PIRProtocol.serverExecutionIndependent
#print axioms Ghost.PIRProtocol.distinctTargetSameObservation
#print axioms Ghost.PIRProtocol.clientWorkIndependent
#print axioms Ghost.PIRProtocol.bulkEndpointsWalletIndependent
#print axioms Ghost.PIRProtocol.bulkPageSetShapeIndependent
#print axioms Ghost.PIRProtocol.bulkSmallTreeIdenticalRange
