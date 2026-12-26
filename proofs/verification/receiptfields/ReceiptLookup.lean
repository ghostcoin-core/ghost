import ReceiptReaders

namespace Ghost.ReceiptFields

def first (key i : Nat) : List Receipt → Option (Nat × Receipt)
  | [] => none
  | r :: rs =>
    if r.hash = key then some (i,r) else first key (i+1) rs

-- ReadReceipt uses a transaction lookup number, the canonical hash
-- at that number and a present header before examining full receipts.
def lookup (indexed canonical header : Bool) (key : Nat) (read : Option (List Receipt)) :=
  if indexed && canonical && header then read.bind (first key 0) else none

theorem firstHit (key i : Nat) (before after : List Receipt) (r : Receipt)
    (earlier : ∀ p ∈ before, p.hash ≠ key) (hit : r.hash = key) :
    first key i (before ++ r :: after) = some (i + before.length,r) := by
  induction before generalizing i with
  | nil => simp [first,hit]
  | cons p ps ih =>
    have miss := earlier p (by simp)
    have rest := ih (i+1) (fun _ h => earlier _ (List.mem_cons_of_mem _ h))
    simp only [List.cons_append, first, if_neg miss, List.length_cons, rest]
    congr 2
    omega

theorem firstOnly {key i j : Nat} {rs : List Receipt} {r : Receipt}
    (ok : first key i rs = some (j,r)) :
    ∃ before after, rs = before ++ r :: after ∧
      j = i + before.length ∧ r.hash = key ∧ ∀ p ∈ before, p.hash ≠ key := by
  induction rs generalizing i with
  | nil => simp [first] at ok
  | cons p ps ih =>
    by_cases matchKey : p.hash = key
    · simp [first, matchKey] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨[],ps,rfl,rfl,matchKey, by simp⟩
    simp [first,matchKey] at ok
    obtain ⟨before,after,rfl,pos,hit,miss⟩ := ih ok
    refine ⟨p :: before,after,rfl,?_,hit,?_⟩
    · simp only [List.length_cons]
      omega
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact matchKey
      exact miss _ rest

theorem lookupIff (indexed canonical header : Bool) (key : Nat)
    (read : Option (List Receipt)) (j : Nat) (r : Receipt) :
    lookup indexed canonical header key read = some (j,r) ↔
      indexed = true ∧ canonical = true ∧ header = true ∧
      ∃ before after, read = some (before ++ r :: after) ∧
        j = before.length ∧ r.hash = key ∧ ∀ p ∈ before, p.hash ≠ key := by
  constructor
  · intro ok
    unfold lookup at ok
    split at ok
    · rename_i gates
      simp only [Bool.and_eq_true] at gates
      cases read with
      | none => contradiction
      | some rs =>
        obtain ⟨before,after,rfl,pos,hit,miss⟩ := firstOnly (rs := rs) ok
        exact ⟨gates.1.1,gates.1.2,gates.2,before,after,rfl,by omega,hit,miss⟩
    contradiction
  · rintro ⟨rfl,rfl,rfl,before,after,rfl,rfl,hit,miss⟩
    simpa [lookup] using firstHit key 0 before after r miss hit

end Ghost.ReceiptFields

#print axioms Ghost.ReceiptFields.firstHit
#print axioms Ghost.ReceiptFields.firstOnly
#print axioms Ghost.ReceiptFields.lookupIff
