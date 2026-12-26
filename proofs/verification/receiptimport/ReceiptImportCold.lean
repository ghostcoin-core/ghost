import ReceiptImportLayout

namespace Ghost.ReceiptImport

theorem freezerColumns : columns = [.hash, .header, .body, .receipts, .difficulty] := by
  rfl

theorem remainingPairs (td : Nat) (ps : List Pair) :
    (remaining td ps).map Frozen.pair = ps := by
  induction ps generalizing td with
  | nil => rfl
  | cons p ps ih => simp [remaining, ih]

theorem frozenPairs (p : Pair) (ps : List Pair) (td : Nat) :
    (rows p ps td).map Frozen.pair = p :: ps := by
  simp [rows, remainingPairs]

theorem initialTD (p : Pair) (ps : List Pair) (td : Nat) :
    (rows p ps td).head? = some ⟨p, td⟩ := rfl

def weight (xs : List Pair) := (xs.map fun p => p.1.difficulty).sum

theorem runningTD (td : Nat) (prior : List Pair) (q : Pair) (ps : List Pair) :
    (remaining td (prior ++ q :: ps))[prior.length]? =
      some ⟨q, td + weight prior + q.1.difficulty⟩ := by
  induction prior generalizing td with
  | nil => rfl
  | cons p prior ih =>
    simp [remaining, ih, weight, Nat.add_assoc]

theorem laterTD (td : Nat) (first : Pair) (prior : List Pair) (q : Pair) (ps : List Pair) :
    (rows first (prior ++ q :: ps) td)[prior.length+1]? =
      some ⟨q, td + weight prior + q.1.difficulty⟩ := by
  simpa only [rows, List.getElem?_cons_succ] using runningTD td prior q ps

theorem keepGenesis (p : Pair) (h : p.1.key.number = 0) : removeBlock p = [] := by
  simp [removeBlock, h]

theorem dropContents (p : Pair) (h : p.1.key.number ≠ 0) :
    let k := p.1.key
    removeBlock p = [.canonical k.number, .receipts k, .header k, .body k, .td k] := by
  simp [removeBlock, h]

theorem keepHash (hashes : List Nat) (k : Key) (known : k.hash ∈ hashes) :
    removeOther hashes k = [] := by
  simp [removeOther, known]

theorem otherHeader (hashes : List Nat) (k : Key) (other : k.hash ∉ hashes) :
    removeOther hashes k = [.header k, .number k.hash] := by
  simp [removeOther, other]

theorem retainedNumbers (ps : List Pair) (h : Nat) :
    Delete.number h ∉ ps.flatMap removeBlock := by
  rw [List.mem_flatMap]
  rintro ⟨p, _, hp⟩
  by_cases zero : p.1.key.number = 0 <;> simp [removeBlock, zero] at hp

theorem deletedNumbers (ps : List Pair) (found : List Key) (h : Nat) :
    Delete.number h ∈ cleanup ps found ↔
      h ∈ found.map Key.hash ∧ h ∉ ps.map (fun p => p.1.key.hash) := by
  simp only [cleanup, List.mem_append, retainedNumbers, false_or]
  rw [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨k, member, removed⟩
    unfold removeOther at removed
    split at removed
    · contradiction
    · rename_i missing
      simp at removed
      subst h
      exact ⟨⟨k, member, rfl⟩, missing⟩
  · rintro ⟨⟨k, member, rfl⟩, absent⟩
    exact ⟨k, member, by rw [removeOther, if_neg absent]; simp⟩

-- This theorem concerns the freezer count after successful truncation.
-- A failed attempt carries no guarantee about the resulting tables.
theorem truncateBound (old requested : Nat) :
    truncated old requested = min old requested := by
  unfold truncated
  split
  · exact (Nat.min_eq_left ‹_›).symm
  · exact (Nat.min_eq_right (by omega)).symm

theorem retainedThrough (old snap : Nat) (bound : snap+1 < 2^64) (enough : snap < old) :
    truncated old (successor snap) = snap + 1 := by
  rw [successor, Nat.mod_eq_of_lt bound, truncateBound, Nat.min_eq_right enough]

#print axioms freezerColumns
#print axioms remainingPairs
#print axioms frozenPairs
#print axioms initialTD
#print axioms runningTD
#print axioms laterTD
#print axioms keepGenesis
#print axioms dropContents
#print axioms keepHash
#print axioms otherHeader
#print axioms retainedNumbers
#print axioms deletedNumbers
#print axioms truncateBound
#print axioms retainedThrough

end Ghost.ReceiptImport
