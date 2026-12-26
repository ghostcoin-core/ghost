import TotalRoutes

namespace Ghost.TotalWords

theorem readExact (x : StorageWord) (v : Counter) :
    readAmount x = some v ↔ value v < 2^96 ∧ x = bytes32 v := by
  simp only [readAmount, highExact]
  split
  · rename_i small
    constructor
    · intro eq
      cases eq
      exact ⟨by rw [readValue]; exact small, (bytesSet _).symm⟩
    · rintro ⟨_,rfl⟩
      rw [setBytes]
  · rename_i large
    constructor
    · intro h
      cases h
    · rintro ⟨width,rfl⟩
      rw [writeValue] at large
      exact False.elim (large width)

theorem readLimit (x : StorageWord) :
    readAmount x = none ↔ 2^96 ≤ bigValue x := by
  simp only [readAmount, highExact]
  split <;> simp_all

theorem needExact (out fee : Counter) (ow : value out < 2^96) (fw : value fee < 2^96) :
    value (need out fee) = value out + value fee := (sumFits out fee (amountRoom _ _ ow fw)).2

theorem readNeed (a f : StorageWord) (out fee : Counter)
    (ox : readAmount a = some out) (fx : readAmount f = some fee) :
    value (need out fee) = bigValue a + bigValue f ∧ value (need out fee) < 2^97 := by
  obtain ⟨ow,rfl⟩ := (readExact a out).mp ox
  obtain ⟨fw,rfl⟩ := (readExact f fee).mp fx
  rw [needExact out fee ow fw, writeValue, writeValue]
  omega

theorem reserveExact : value reserveAmount = Opening.nodeReserve := rfl

theorem debitFits (s : Store) (v : Counter) :
    (∃ available, hidden s = some available ∧ (gtFlag v available).val = 0) ↔
    (book s).outgoing + value v ≤ (book s).incoming := by
  constructor
  · rintro ⟨a, found, zero⟩
    have within : value v ≤ value a := Nat.le_of_not_lt (fun h =>
      (compareGt v a).mpr h zero)
    have eq := (hiddenBound s a found).1
    omega
  · intro fits
    obtain ⟨a, found, eq⟩ := hiddenCovered s (by omega)
    refine ⟨a, found, ?_⟩
    apply Classical.byContradiction
    intro nonzero
    have above := (compareGt v a).mp nonzero
    omega

theorem coinGate (s : Store) (out fee : Counter)
    (ow : value out < 2^96) (fw : value fee < 2^96) :
    acceptsCoin s out fee ↔
      (book s).outgoing + (value out + value fee) ≤ (book s).incoming := by
  unfold acceptsCoin coinCompare
  rw [debitFits, needExact _ _ ow fw]

theorem policyGate (s : Store) (out fee : Counter)
    (ow : value out < 2^96) (fw : value fee < 2^96) :
    acceptsPolicy s out fee ↔
      (book s).outgoing + (value out + value fee) ≤ (book s).incoming := by
  unfold acceptsPolicy policyCompare
  rw [debitFits, needExact _ _ ow fw]

theorem dataGate (s : Store) :
    acceptsData s ↔ (book s).outgoing + Opening.nodeReserve ≤ (book s).incoming := by
  unfold acceptsData dataCompare
  rw [debitFits, reserveExact]

#print axioms readExact
#print axioms readLimit
#print axioms needExact
#print axioms readNeed
#print axioms reserveExact
#print axioms debitFits
#print axioms coinGate
#print axioms policyGate
#print axioms dataGate

end Ghost.TotalWords
