import TotalCharge

namespace Ghost.TotalWords

/-- This sequence starts after the amount decoder and represents only
    the counter guards and postings. All non-counter checks are separate. -/
inductive Reveal where
  | coin (out fee : Counter)
  | policy (out fee : Counter)
  | data

def Reveal.width : Reveal → Prop
  | .coin o f | .policy o f => value o < 2^96 ∧ value f < 2^96
  | .data => True

def Reveal.amount : Reveal → Nat
  | .coin o f | .policy o f => value o + value f
  | .data => Opening.nodeReserve

def Reveal.escrow : Reveal → Nat
  | .policy o _ => value o
  | _ => 0

def Reveal.charge : Reveal → Nat
  | .policy _ f => value f
  | .coin o f => value o + value f
  | .data => Opening.nodeReserve

def Reveal.gate (s : Store) : Reveal → Prop
  | .coin o f => acceptsCoin s o f
  | .policy o f => acceptsPolicy s o f
  | .data => acceptsData s

def Reveal.program : Reveal → List Posting
  | .coin o f => revealCoin o f
  | .policy o f => revealPolicy o f
  | .data => revealData

theorem revealSplit (r : Reveal) : r.amount = r.escrow + r.charge := by
  cases r <;> simp [Reveal.amount, Reveal.escrow, Reveal.charge]

theorem revealGate (s : Store) (r : Reveal) (h : r.width) :
    r.gate s ↔ (book s).outgoing + r.amount ≤ (book s).incoming := by
  cases r with
  | coin o f => exact coinGate s o f h.1 h.2
  | policy o f => exact policyGate s o f h.1 h.2
  | data => exact dataGate s

def charged (b : Escrow.Book) (r : Reveal) : Escrow.Book :=
  ⟨b.incoming, b.outgoing + r.amount, b.held + r.escrow⟩

theorem revealOK (s : Store) (r : Reveal) (h : r.width) (guard : r.gate s)
    (room : (book s).held + r.escrow < limit) :
    ∃ t, execute s r.program = some t ∧ book t = charged (book s) r := by
  cases r with
  | policy o f => exact storedPolicy s o f h.1 h.2 guard room
  | coin o f =>
    simpa only [charged, Reveal.amount, Reveal.escrow, Nat.add_zero, Reveal.program] using
      storedCoin s o f h.1 h.2 guard
  | data =>
    simpa only [charged, Reveal.amount, Reveal.escrow, Nat.add_zero, Reveal.program] using
      storedData s guard

theorem revealRoom (r : Reveal) :
    r.escrow ≤ r.amount := by rw [revealSplit]; omega

theorem fromSupply (s : Store) (r : Reveal) (h : r.width) (guard : r.gate s)
    (cap : Escrow.value (book s) < limit) :
    ∃ t, execute s r.program = some t ∧ book t = charged (book s) r ∧
      (book t).outgoing ≤ (book t).incoming ∧
      Escrow.value (book t) + r.charge = Escrow.value (book s) := by
  have enough := (revealGate s r h).mp guard
  have split := revealSplit r
  unfold Escrow.value at cap
  obtain ⟨t,done,eq⟩ := revealOK s r h guard (by omega)
  refine ⟨t,done,eq,?_,?_⟩
  · rw [eq]
    exact enough
  · simp only [eq, charged, Escrow.value]
    omega

#print axioms revealSplit
#print axioms revealGate
#print axioms revealOK
#print axioms revealRoom
#print axioms fromSupply

end Ghost.TotalWords
