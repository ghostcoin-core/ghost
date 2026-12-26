import EraLayout

namespace Ghost.EraArchive
open Ghost.ReceiptImport

def Decoded (rs : List Row) := ∀ r ∈ rs, r.entry.pair.1.present = true ∧ clear r.entry.pair.1

def ending : Cursor → List Row → Cursor
  | c, [] => c
  | c, r :: rs => ending (advance c r) rs

def work (xs : Batch) := ((payload xs).map fun p => p.1.difficulty).sum

theorem genesisGate (f j : Nat) (c : Cursor) (r : Row)
    (ok : eligible f j c r) (gen : r.entry.pair.1.key.number = 0) :
    f = 0 ∧ j = 0 ∧ r.entry.pair.1.key.hash = c.last.hash ∧ r.total = c.total := by
  have := ok.2.2.1
  simpa only [gen, if_true] using this

theorem laterGate (f j : Nat) (c : Cursor) (r : Row)
    (ok : eligible f j c r) (pos : r.entry.pair.1.key.number ≠ 0) :
    c.last.number ≠ maxHeight ∧ r.entry.pair.1.key.number = c.last.number + 1 ∧
    r.entry.pair.1.parent = c.last.hash ∧ r.total = c.total + r.entry.pair.1.difficulty := by
  have := ok.2.2.1
  simpa only [if_neg pos] using this

theorem rowCounts (f j : Nat) (c : Cursor) (r : Row) (ok : eligible f j c r) :
    r.entry.pair.1.key.number = r.index ∧ r.body = true ∧ r.uncles = true ∧
    r.entry.pair.2.length = r.entry.pair.1.transactions.length ∧ r.receipts = true :=
  ⟨ok.2.1, ok.2.2.2⟩

theorem reportedTotal (f j : Nat) (c : Cursor) (r : Row) (ok : eligible f j c r) :
    (advance c r).total = r.total := by
  by_cases zero : r.entry.pair.1.key.number = 0
  · simpa [advance, zero] using (genesisGate _ _ _ _ ok zero).2.2.2.symm
  · simpa [advance, zero] using (laterGate _ _ _ _ ok zero).2.2.2.symm

theorem rowShape (f j : Nat) (c : Cursor) (rs : List Row) (ok : checked f j c rs) :
    (ending c rs).last.number = c.last.number + (records rs).length ∧
    (ending c rs).total = c.total + work (records rs) := by
  induction rs generalizing j c with
  | nil => simp [ending, records, work, payload]
  | cons r rs ih =>
    obtain ⟨h, rest⟩ := ok
    have step := ih _ _ rest
    by_cases zero : r.entry.pair.1.key.number = 0
    · simpa [ending, records, advance, zero] using step
    · have height := (laterGate _ _ _ _ h zero).2.1
      simp [ending, advance, records, work, payload, height] at step ⊢
      omega

theorem rowsFit (f j : Nat) (c : Cursor) (rs : List Row) (ok : checked f j c rs) :
    ∀ p ∈ payload (records rs), p.1.key.number ≤ maxHeight := by
  induction rs generalizing j c with
  | nil => simp [payload, records]
  | cons r rs ih =>
    obtain ⟨h, rest⟩ := ok
    have step := ih _ _ rest
    by_cases zero : r.entry.pair.1.key.number = 0
    · simpa [payload, records, zero] using step
    · simpa [payload, records, zero] using And.intro h.1 step

theorem checkedRows (f j : Nat) (c : Cursor) (rs : List Row) (ok : checked f j c rs)
    (dec : Decoded rs) (prev : Option Block) (i : Nat)
    (known : ∀ a, prev = some a → a.key = c.last) :
    validate prev i (payload (records rs)) = none := by
  induction rs generalizing j c prev i with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨h, rest⟩ := ok
    obtain ⟨⟨here, tx⟩, tail⟩ := List.forall_mem_cons.mp dec
    by_cases zero : r.entry.pair.1.key.number = 0
    · have e : advance c r = c := if_pos zero
      rw [e] at rest
      simpa [payload, records, zero] using ih _ _ rest tail prev i known
    · have eq : payload (records (r :: rs)) = r.entry.pair :: payload (records rs) := by
        simp [payload, records, zero]
      rw [eq, checkedStep]
      refine ⟨⟨here, ?_⟩, tx, ih _ _ rest tail _ _ ?_⟩
      · intro a ha
        obtain ⟨_, num, par, _⟩ := laterGate _ _ _ _ h zero
        have cap := h.1
        have fit : c.last.number + 1 < 2^64 := by rw [← num]; unfold maxHeight at cap; omega
        rw [known a ha, successor, Nat.mod_eq_of_lt fit]
        exact ⟨fit, num, par⟩
      · intro a ha
        cases ha
        simp [advance, zero]

#print axioms genesisGate
#print axioms laterGate
#print axioms rowCounts
#print axioms reportedTotal
#print axioms rowShape
#print axioms rowsFit
#print axioms checkedRows

end Ghost.EraArchive
