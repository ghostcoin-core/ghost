import ReceiptImportLayout

namespace Ghost.ReceiptImport

theorem callShape (c : Calls) (bs : List Block) (rs : List Group) :
    (call c bs rs).isSome ↔ bs ≠ [] ∧ bs.length ≤ rs.length := by
  simp [call]

theorem pairedAt (bs : List Block) (rs : List Group) (enough : bs.length ≤ rs.length)
    (i : Nat) (hi : i < bs.length) :
    (bs.zip rs)[i]'(by simpa [Nat.min_eq_left enough] using hi) =
      (bs[i], rs[i]'(Nat.lt_of_lt_of_le hi enough)) := List.getElem_zip

theorem fetchedExactly (xs : List Pair) : (fetched xs).1.zip (fetched xs).2 = xs :=
  (List.zip_of_prod rfl rfl).symm

theorem downloaderCall (c : Calls) (xs : List Pair) (someItems : xs ≠ []) :
    call c (fetched xs).1 (fetched xs).2 = some (guarded (run c xs)) := by
  have shape : (fetched xs).1 ≠ [] ∧ (fetched xs).1.length ≤ (fetched xs).2.length := by
    simp [fetched, someItems]
  rw [call, if_pos shape, fetchedExactly]

def connects (prev : Option Block) (b : Block) : Prop :=
  ∀ a, prev = some a → b.key.number = successor a.key.number ∧ b.parent = a.key.hash

def clear (b : Block) := ∀ t ∈ b.transactions, t.kind = 3 → t.sidecar = false

theorem badLinkFirst (prev : Block) (i : Nat) (p : Pair) (ps : List Pair)
    (bad : p.1.key.number ≠ successor prev.key.number ∨ p.1.parent ≠ prev.key.hash) :
    validate (some prev) i (p :: ps) = some (.discontinuity i) := by
  rcases bad with h | h <;> simp [validate, linked, h]

theorem sidecarFirst (prev : Option Block) (i j : Nat) (p : Pair) (ps : List Pair)
    (link : connects prev p.1) (bad : p.1.transactions.findIdx? unexpected = some j) :
    validate prev i (p :: ps) = some (.sidecar p.1.key j) := by
  cases prev with
  | none => simp [validate, bad]
  | some a =>
    have h := link a rfl
    simp [validate, bad, linked, h]

theorem checkedStep (prev : Option Block) (i : Nat) (p : Pair) (ps : List Pair) :
    validate prev i (p :: ps) = none ↔ connects prev p.1 ∧ clear p.1 ∧
      validate (some p.1) (i+1) ps = none := by
  have gate : (prev.map (fun b => !linked b p.1)).getD false = false ↔ connects prev p.1 := by
    cases prev <;> simp [connects, linked]
  have free : p.1.transactions.findIdx? unexpected = none ↔ clear p.1 := by
    simp [List.findIdx?_eq_none_iff, unexpected, clear]
  rw [← gate, ← free, validate]
  cases (prev.map (fun b => !linked b p.1)).getD false <;>
    cases p.1.transactions.findIdx? unexpected <;> simp

theorem noSidecars (prev : Option Block) (i : Nat) (xs : List Pair)
    (checked : validate prev i xs = none) : ∀ p ∈ xs, clear p.1 := by
  induction xs generalizing prev i with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨_, free, rest⟩ := (checkedStep _ _ _ _).mp checked
    exact List.forall_mem_cons.mpr ⟨free, ih _ _ rest⟩

-- The Go increment wraps at 2^64. A strictly increasing height sequence
-- additionally requires that no link crosses that boundary.
def noWrap : List Pair → Prop
  | p :: q :: ps => p.1.key.number + 1 < 2^64 ∧ noWrap (q :: ps)
  | _ => True

def earlier (p q : Pair) := p.1.key.number < q.1.key.number

theorem later (prev : Option Block) (i : Nat) (p : Pair) (ps : List Pair)
    (checked : validate prev i (p :: ps) = none) (linear : noWrap (p :: ps)) :
    ∀ q ∈ ps, earlier p q := by
  induction ps generalizing p prev i with
  | nil => simp
  | cons q qs ih =>
    have rest := ((checkedStep _ _ _ _).mp checked).2.2
    have height := (((checkedStep _ _ _ _).mp rest).1 p.1 rfl).1
    rw [noWrap] at linear
    rw [successor, Nat.mod_eq_of_lt linear.1] at height
    have forward : earlier p q := by simp [earlier, height]
    intro x member
    rcases List.mem_cons.mp member with rfl | other
    · exact forward
    · exact Nat.lt_trans forward (ih _ _ _ rest linear.2 x other)

theorem increasing (prev : Option Block) (i : Nat) (xs : List Pair)
    (checked : validate prev i xs = none) (linear : noWrap xs) : xs.Pairwise earlier := by
  induction xs generalizing prev i with
  | nil => exact .nil
  | cons p ps ih =>
    have tail : noWrap ps := by cases ps <;> simp [noWrap] at linear ⊢ <;> exact linear.2
    exact .cons (later prev i p ps checked linear)
      (ih _ _ ((checkedStep _ _ _ _).mp checked).2.2 tail)

theorem ancientIff (p : Pair) (xs : List Pair) (n : Nat) :
    p ∈ ancientPart n xs ↔ p ∈ xs ∧ p.1.key.number ≤ n := by
  simp [ancientPart, cold]

theorem liveIff (p : Pair) (xs : List Pair) (n : Nat) :
    p ∈ livePart n xs ↔ p ∈ xs ∧ n < p.1.key.number := by
  simp [livePart, cold]

theorem allPairs (xs : List Pair) (n : Nat) : (ancientPart n xs ++ livePart n xs).Perm xs :=
  List.filter_append_perm (cold n) xs

theorem splitOrdered (xs : List Pair) (n : Nat) (ordered : xs.Pairwise earlier) :
    ancientPart n xs ++ livePart n xs = xs := by
  unfold ancientPart livePart
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨beforeAll, rest⟩ := List.pairwise_cons.mp ordered
    specialize ih rest
    by_cases early : p.1.key.number ≤ n
    · simp [cold, early] at ih ⊢
      exact ih
    · have none : List.filter (cold n) ps = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q member
        have h := beforeAll q member
        simp only [earlier] at h
        simp only [cold, decide_eq_true_eq]
        omega
      rw [none, List.nil_append] at ih
      have late : cold n p = false := by simp [cold, early]
      simp [late, none, ih]

theorem cutover (xs : List Pair) (n : Nat)
    (checked : validate none 0 xs = none) (linear : noWrap xs) :
    ancientPart n xs ++ livePart n xs = xs :=
  splitOrdered xs n (increasing none 0 xs checked linear)

#print axioms callShape
#print axioms pairedAt
#print axioms fetchedExactly
#print axioms downloaderCall
#print axioms badLinkFirst
#print axioms sidecarFirst
#print axioms checkedStep
#print axioms noSidecars
#print axioms later
#print axioms increasing
#print axioms ancientIff
#print axioms liveIff
#print axioms allPairs
#print axioms splitOrdered
#print axioms cutover

end Ghost.ReceiptImport
