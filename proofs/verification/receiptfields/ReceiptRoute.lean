import ReceiptCodec

namespace Ghost.ReceiptFields

theorem priced (t : Tx) (account : t.kind = 0x52 ∨ t.kind = 0x57) (base : Nat) :
    nodePrice t (some base) = min t.cap (t.tip + base) ∧ nodePrice t none = t.cap := by
  have active : nodePriced.contains t.kind = true := by simpa [nodePriced] using account
  simp only [nodePrice, active, if_true, and_true]
  split <;> omega

theorem nativeFree (t : Tx) (other : t.kind ≠ 0x52 ∧ t.kind ≠ 0x57)
    (base : Option Nat) : nodePrice t base = 0 := by
  simp [nodePrice, nodePriced, other.1, other.2]

-- A missing header supplies an explicit zero. A present header whose fee
-- field is nil keeps nil, so these two reads need not have the same price.
theorem absentHeader (t : Tx) (account : t.kind = 0x52 ∨ t.kind = 0x57) :
    nodePrice t (nodeBase none) = min t.cap t.tip ∧
    nodePrice t (nodeBase (some none)) = t.cap := by
  simpa [nodeBase] using priced t account 0

theorem creation (t : Tx) (lo : 0x50 ≤ t.kind) (hi : t.kind ≤ 0x58) :
    nodeCreation t = if t.toNil = true ∧ (t.kind = 0x52 ∨ t.kind = 0x57)
      then some (t.sender,t.nonce) else none := by
  cases nilTo : t.toNil <;> simp [nodeCreation, nilTo, nodeReveals]
  repeat' (split <;> try rfl)
  all_goals omega

def stamp (h : Context) (tx : Tx) (i j : Nat) : List Payload → List Event
  | [] => []
  | p :: ps => nodeLog h tx i j p :: stamp h tx i (nodeNextLog j) ps

variable (h : Context) (t : Tx) (i j : Nat)

theorem stampValues (ps : List Payload) :
    (stamp h t i j ps).map Event.body = ps ∧
    (stamp h t i j ps).length = ps.length := by
  induction ps generalizing j with
  | nil => simp [stamp]
  | cons p ps ih =>
    obtain ⟨bodies, count⟩ := ih (nodeNextLog j)
    simp [stamp, nodeLog, bodies, count]

theorem stampAt (before after : List Payload) (p : Payload) :
    (stamp h t i j (before ++ p :: after))[before.length]? =
      some ⟨p,h.number,h.hash,t.hash,i,(j + before.length) % width,false⟩ := by
  induction before generalizing j with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, stamp, List.length_cons, List.getElem?_cons_succ]
    rw [ih]
    congr 3
    unfold nodeNextLog
    omega

theorem stampOrder (ps : List Payload) :
    (stamp h t i j ps).map Event.index = (List.range' j ps.length).map (· % width) := by
  induction ps generalizing j with
  | nil => simp [stamp]
  | cons p ps ih => simp [stamp, nodeLog, nodeNextLog, ih, List.range'_succ]

theorem stampContext (ps : List Payload) {ev : Event} (mem : ev ∈ stamp h t i j ps) :
    ev.height = h.number ∧ ev.block = h.hash ∧ ev.hash = t.hash ∧
    ev.txIndex = i ∧ ev.removed = false := by
  induction ps generalizing j with
  | nil => simp [stamp] at mem
  | cons p ps ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [nodeLog]
    exact ih _ tail

end Ghost.ReceiptFields

#print axioms Ghost.ReceiptFields.priced
#print axioms Ghost.ReceiptFields.nativeFree
#print axioms Ghost.ReceiptFields.absentHeader
#print axioms Ghost.ReceiptFields.creation
#print axioms Ghost.ReceiptFields.stampValues
#print axioms Ghost.ReceiptFields.stampAt
#print axioms Ghost.ReceiptFields.stampOrder
#print axioms Ghost.ReceiptFields.stampContext
