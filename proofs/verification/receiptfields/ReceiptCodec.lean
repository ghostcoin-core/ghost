import ReceiptLayout
import TypeGate

namespace Ghost.ReceiptFields

open Ghost.TxGate (admittedTxType admittedRange)

def validTag (b : Bytes) := b = [] ∨ b = [1] ∨ b.length = 32
def normalized (s : Status) :=
  (s = ⟨0,[]⟩ ∨ s = ⟨1,[]⟩) ∨ (s.code = 0 ∧ s.root.length = 32)

theorem statusIff (b : Bytes) : (nodeStatus b).isSome = true ↔ validTag b := by
  unfold nodeStatus validTag
  split <;> simp_all
  split <;> simp_all

-- The decoder allocates fresh objects. A legacy root sets the root only,
-- leaving the fresh status code at zero.
theorem statusBack {b : Bytes} {s : Status} (seen : nodeStatus b = some s) :
    nodeTag s = b ∧ normalized s := by
  unfold nodeStatus at seen
  split at seen
  · cases seen
    simp_all [nodeTag, normalized]
  split at seen
  · cases seen
    simp_all [nodeTag, normalized]
  split at seen
  · cases seen
    simp_all [nodeTag, normalized]
  contradiction

theorem tagBack {s : Status} (ok : normalized s) : nodeStatus (nodeTag s) = some s := by
  rcases ok with (rfl | rfl) | ⟨zero, full⟩
  · decide
  · decide
  obtain ⟨k, b⟩ := s
  change k = 0 at zero
  change b.length = 32 at full
  have notOne : b ≠ [1] := by intro h; simp [h] at full
  have notZero : b ≠ [] := by intro h; simp [h] at full
  simp [nodeStatus, nodeTag, full, notOne, notZero, zero]

-- statusEncoding treats a nonzero code and no root as success.
theorem statusNormalizes (k : Nat) (positive : k ≠ 0) :
    nodeStatus (nodeTag ⟨k,[]⟩) = some ⟨1,[]⟩ := by
  simp [nodeStatus, nodeTag, positive]

def persist (r : Raw) : Stored := ⟨nodeTag r.status, r.total, r.logs⟩
def fresh (x : Stored) : Option Raw :=
  (nodeStatus x.tag).map fun s => ⟨s,x.total,x.logs⟩

def parse : List Field → Option Stored
  | [.tag t, .cumulative g, .logs logs] => some ⟨t,g,logs⟩
  | _ => none

theorem storageOrder (x : Stored) : parse (nodeStored x) = some x := rfl

theorem storageBack (r : Raw) (ok : normalized r.status) :
    (parse (nodeStored (persist r))).bind fresh = some r := by
  rw [storageOrder]
  simp [fresh, persist, tagBack ok]

theorem freshBack {x : Stored} {r : Raw} (seen : fresh x = some r) :
    persist r = x ∧ normalized r.status ∧ r.logs = x.logs ∧ r.total = x.total := by
  unfold fresh at seen
  cases h : nodeStatus x.tag with
  | none => simp [h] at seen
  | some s =>
    simp [h] at seen
    subst r
    simp [persist, (statusBack h).1, (statusBack h).2]

theorem payloadOrder (p : Payload) :
    nodePayload p = [.address p.emitter, .topics p.topics, .data p.data] := rfl

theorem payloadUnique {a b : Payload} (same : nodePayload a = nodePayload b) : a = b := by
  cases a; cases b
  simp [nodePayload] at same
  simp [same]

-- The bloom is recomputed from logs on a storage read. It is an opaque
-- operation in this model and occupies only the consensus layout.
theorem canonicalBack (bloom : List Payload → Nat) {x : Stored} {r : Raw}
    (seen : fresh x = some r) :
    nodeCanonical (persist r) (bloom r.logs) =
      [.tag x.tag, .cumulative x.total, .bloom (bloom x.logs), .logs x.logs] ∧
    parse (nodeCanonical (persist r) (bloom r.logs)) = none := by
  obtain ⟨eq, _, body, _⟩ := freshBack seen
  rw [eq, body]
  exact ⟨rfl, rfl⟩

theorem receiptKinds (t : Nat) :
    nodeTypes.contains t = true ↔
      (1 ≤ t ∧ t ≤ 3) ∨ (0x50 ≤ t ∧ t ≤ 0x58) := by
  simp [nodeTypes]
  omega

theorem indexKinds (t : Nat) : nodeIndices.contains t = nodeTypes.contains t := by
  apply Bool.eq_iff_iff.mpr
  simp [nodeIndices, nodeTypes]
  omega

theorem ghostKinds {t : Nat} (ghost : 0x50 ≤ t) :
    nodeTypes.contains t = true ↔ admittedTxType t = true ∨ t = 0x58 := by
  rw [receiptKinds, admittedRange]
  omega

theorem typedIff (n t : Nat) (payload : Option Bytes) :
    nodeTyped n t payload = .accepted ↔
    1 < n ∧ nodeTypes.contains t = true ∧ ∃ b, payload = some b ∧ validTag b := by
  cases payload with
  | none => simp [nodeTyped]; repeat' (split <;> simp_all)
  | some b =>
    by_cases short : n ≤ 1
    · simp [nodeTyped, short, Nat.not_lt.mpr short]
    by_cases ok : t ∈ nodeTypes <;>
      simp [nodeTyped, short, ok, statusIff, Nat.lt_of_not_ge short]

theorem typedErrors (n t : Nat) (payload : Option Bytes) :
    (nodeTyped n t payload = .short ↔ n ≤ 1) ∧
    (nodeTyped n t payload = .unsupported ↔ 1 < n ∧ nodeTypes.contains t = false) ∧
    (nodeTyped n t payload = .malformed ↔
      1 < n ∧ nodeTypes.contains t = true ∧ payload = none) ∧
    (nodeTyped n t payload = .invalidStatus ↔
      1 < n ∧ nodeTypes.contains t = true ∧ ∃ b, payload = some b ∧ ¬validTag b) := by
  by_cases short : n ≤ 1
  · simp [nodeTyped, short, Nat.not_lt.mpr short]
  have long := Nat.lt_of_not_ge short
  by_cases ok : t ∈ nodeTypes
  · cases payload with
    | none => simp [nodeTyped, long, short, ok]
    | some b =>
      cases e : nodeStatus b <;> simp [nodeTyped, long, short, ok, ← statusIff, e]
  simp [nodeTyped, long, short, ok]

end Ghost.ReceiptFields

#print axioms Ghost.ReceiptFields.statusIff
#print axioms Ghost.ReceiptFields.statusBack
#print axioms Ghost.ReceiptFields.tagBack
#print axioms Ghost.ReceiptFields.statusNormalizes
#print axioms Ghost.ReceiptFields.storageOrder
#print axioms Ghost.ReceiptFields.storageBack
#print axioms Ghost.ReceiptFields.freshBack
#print axioms Ghost.ReceiptFields.payloadOrder
#print axioms Ghost.ReceiptFields.payloadUnique
#print axioms Ghost.ReceiptFields.canonicalBack
#print axioms Ghost.ReceiptFields.receiptKinds
#print axioms Ghost.ReceiptFields.indexKinds
#print axioms Ghost.ReceiptFields.ghostKinds
#print axioms Ghost.ReceiptFields.typedIff
#print axioms Ghost.ReceiptFields.typedErrors
