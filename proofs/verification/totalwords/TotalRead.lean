import TotalAccess

namespace Ghost.TotalWords

theorem totalsExact (s : Store) :
    value (totals s).1 = (book s).incoming ∧
    value (totals s).2 = (book s).outgoing ∧
    value (held s) = (book s).held := ⟨rfl, rfl, rfl⟩

theorem hiddenResult (s : Store) :
    (hidden s).map value =
    if (book s).incoming < (book s).outgoing then none
    else some ((book s).incoming - (book s).outgoing) := by
  simp only [hidden, compareGt]
  rw [(totalsExact s).1, (totalsExact s).2.1]
  split
  · rfl
  · rename_i h
    simp only [Option.map_some, Option.some.injEq]
    exact difference (totals s).1 (totals s).2 (Nat.le_of_not_lt h)

theorem hiddenRefused (s : Store) :
    hidden s = none ↔ (book s).incoming < (book s).outgoing := by
  simp only [hidden, compareGt, (totalsExact s).1, (totalsExact s).2.1]
  split <;> simp_all

theorem hiddenCovered (s : Store) (h : (book s).outgoing ≤ (book s).incoming) :
    ∃ v, hidden s = some v ∧ value v + (book s).outgoing = (book s).incoming := by
  have a := hiddenResult s
  rw [if_neg (Nat.not_lt.mpr h)] at a
  cases e : hidden s with
  | none => simp [e] at a
  | some v =>
    simp only [e, Option.map_some, Option.some.injEq] at a
    exact ⟨v, rfl, by omega⟩

theorem hiddenBound (s : Store) (v : Counter) (h : hidden s = some v) :
    value v + (book s).outgoing = (book s).incoming ∧
    value v < limit := by
  have a := hiddenResult s
  rw [h, Option.map_some] at a
  split at a
  · cases a
  · have eq := Option.some.inj a
    rename_i ok
    exact ⟨eq ▸ Nat.sub_add_cancel (Nat.le_of_not_lt ok), valueLt v⟩

theorem createEmpty (s : Store) : atAccount (created s) = atAccount s := by
  cases s <;> rfl

theorem activateCells (s : Store) : (activated s).cells = (atAccount s).cells := by
  simp only [activated, createEmpty]
  split <;> rfl

theorem activateNonce (s : Store) :
    (activated s).nonce = max 1 (atAccount s).nonce := by
  simp only [activated, createEmpty]
  split
  · change 1 = _
    omega
  · omega

theorem missingNonce : (activated none).nonce = 1 := rfl

#print axioms totalsExact
#print axioms hiddenResult
#print axioms hiddenRefused
#print axioms hiddenCovered
#print axioms hiddenBound
#print axioms createEmpty
#print axioms activateCells
#print axioms activateNonce
#print axioms missingNonce

end Ghost.TotalWords
