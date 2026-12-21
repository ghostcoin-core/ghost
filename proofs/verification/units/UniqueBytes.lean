import PaymentWord

namespace Ghost.Units

-- Every well-formed word is reconstructed by reading it. No second
-- byte representation can pass as the same amount.
theorem splitLast {base : Nat} (xs : List Nat) (d : Nat) (digit : d < base) :
    value base (xs ++ [d]) / base = value base xs ∧ value base (xs ++ [d]) % base = d := by
  have pos : 0 < base := by omega
  have h := concatenate base xs [d]
  simp only [List.length_singleton,Nat.pow_one,value,List.length_nil,Nat.pow_zero,
    Nat.mul_one,Nat.add_zero] at h
  rw [h,Nat.mul_comm,Nat.add_comm]
  simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt digit,Nat.mod_eq_of_lt digit]

theorem reconstruct {base : Nat} (ds : List Nat) (valid : Valid base ds) :
    encode base ds.length (value base ds) = ds := by
  suffices reversed : ∀ zs : List Nat, Valid base zs.reverse →
      encode base zs.reverse.length (value base zs.reverse) = zs.reverse from by
    simpa using reversed ds.reverse (by simpa using valid)
  intro zs
  induction zs with
  | nil => intro; rfl
  | cons d ys ih =>
    rw [List.reverse_cons]
    intro complete
    let xs := ys.reverse
    have whole := ih (fun n mem => complete n (List.mem_append_left _ mem))
    have last := splitLast xs d (complete d (by simp))
    rw [List.length_append,List.length_singleton,encode,last.1,last.2,whole]

theorem canonicalBytes (ds : List Nat) (isByte : Valid 256 ds) (n : Nat)
    (ok : readAmount ds = some n) : word n = ds := by
  obtain ⟨size,same,_⟩ := noTruncation ok
  have := reconstruct ds isByte
  rwa [size,same] at this

theorem exactReader (ds : List Nat) (isByte : Valid 256 ds) (n : Nat) :
    readAmount ds = some n ↔ n ≤ maximum ∧ ds = word n := by
  constructor
  · intro read
    exact ⟨(noTruncation read).2.2,(canonicalBytes ds isByte n read).symm⟩
  · intro h
    rw [h.2]
    exact noChange h.1

theorem encodedDisplay (ds : List Nat) (isByte : Valid 256 ds) (n : Nat)
    (read : readAmount ds = some n) :
    parse (formatUnits n) = some n ∧ word (units (formatUnits n)) = ds := by
  obtain ⟨ok,same⟩ := (exactReader _ isByte _).mp read
  rw [formattedValue ok]
  exact ⟨roundTrip ok,same.symm⟩

end Ghost.Units

#print axioms Ghost.Units.splitLast
#print axioms Ghost.Units.reconstruct
#print axioms Ghost.Units.canonicalBytes
#print axioms Ghost.Units.exactReader
#print axioms Ghost.Units.encodedDisplay
