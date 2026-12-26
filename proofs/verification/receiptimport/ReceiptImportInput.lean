import ReceiptImportLayout

namespace Ghost.ReceiptImport

theorem callShape (c : Calls) (bs : List Block) (rs : List Group)
    (enough : bs.length ≤ rs.length) :
    call c bs rs = guarded (run c (bs.zip rs)) := by
  cases bs with
  | nil => rfl
  | cons b bs => rw [call, if_neg (List.cons_ne_nil _ _), if_neg (Nat.not_lt.mpr enough)]

theorem emptyCall (c : Calls) (rs : List Group) :
    call c [] rs = ⟨0, none, [.enter, .leave]⟩ := by rfl

theorem shortCall (c : Calls) (bs : List Block) (rs : List Group)
    (short : rs.length < bs.length) :
    call c bs rs = ⟨rs.length, some .short, [.enter, .leave]⟩ := by
  have ne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [call, if_neg ne, if_pos short]
  rfl

theorem pairedAt (bs : List Block) (rs : List Group) (enough : bs.length ≤ rs.length)
    (i : Nat) (hi : i < bs.length) :
    (bs.zip rs)[i]'(by simpa [Nat.min_eq_left enough] using hi) =
      (bs[i], rs[i]'(Nat.lt_of_lt_of_le hi enough)) := List.getElem_zip

theorem fetchedExactly (xs : List Pair) : (fetched xs).1.zip (fetched xs).2 = xs :=
  (List.zip_of_prod rfl rfl).symm

theorem downloaderCall (c : Calls) (xs : List Pair) :
    call c (fetched xs).1 (fetched xs).2 = guarded (run c xs) := by
  rw [callShape _ _ _ (by simp [fetched]), fetchedExactly]

def connects (prev : Option Block) (b : Block) : Prop :=
  b.present = true ∧ ∀ a, prev = some a →
    a.key.number + 1 < 2^64 ∧ b.key.number = successor a.key.number ∧ b.parent = a.key.hash

def clear (b : Block) :=
  ∀ t ∈ b.transactions, t.present = true ∧ (t.kind = 3 → t.sidecar = false)

theorem absentFirst (prev : Option Block) (i : Nat) (p : Pair) (ps : List Pair)
    (missing : p.1.present = false) :
    validate prev i (p :: ps) = some (i, .absentBlock) := by simp [validate, missing]

theorem badLinkFirst (prev : Block) (i : Nat) (p : Pair) (ps : List Pair)
    (present : p.1.present = true)
    (bad : 2^64 ≤ prev.key.number + 1 ∨
      p.1.key.number ≠ successor prev.key.number ∨ p.1.parent ≠ prev.key.hash) :
    validate (some prev) i (p :: ps) = some (i, .discontinuity i) := by
  rcases bad with h | h | h
  · simp [validate, present, linked, Nat.not_lt.mpr h]
  · simp [validate, present, linked, h]
  · simp [validate, present, linked, h]

theorem linkedIff (prev : Option Block) (b : Block) :
    connects prev b ↔ b.present = true ∧ (prev.map (fun a => !linked a b)).getD false = false := by
  cases prev <;> simp [connects, linked, and_assoc]

theorem transactionFirst (prev : Option Block) (i j : Nat) (p : Pair) (ps : List Pair)
    (link : connects prev p.1) (bad : p.1.transactions.findIdx? invalid = some j) :
    validate prev i (p :: ps) = some (i,
      if (p.1.transactions[j]?.map Tx.present).getD false then .sidecar p.1.key j else .absentTx j) := by
  obtain ⟨ok,gate⟩ := (linkedIff _ _).mp link
  simp [validate, bad, ok, gate]

theorem checkedStep (prev : Option Block) (i : Nat) (p : Pair) (ps : List Pair) :
    validate prev i (p :: ps) = none ↔ connects prev p.1 ∧ clear p.1 ∧
      validate (some p.1) (i+1) ps = none := by
  have free : p.1.transactions.findIdx? invalid = none ↔ clear p.1 := by
    simp [List.findIdx?_eq_none_iff, invalid, unexpected, clear]
  rw [linkedIff, ← free, validate]
  cases p.1.present <;> cases (prev.map (fun b => !linked b p.1)).getD false <;>
    cases p.1.transactions.findIdx? invalid <;> simp

theorem noSidecars (prev : Option Block) (i : Nat) (xs : List Pair)
    (checked : validate prev i xs = none) : ∀ p ∈ xs, clear p.1 := by
  induction xs generalizing prev i with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨_, free, rest⟩ := (checkedStep _ _ _ _).mp checked
    exact List.forall_mem_cons.mpr ⟨free, ih _ _ rest⟩

def earlier (p q : Pair) := p.1.key.number < q.1.key.number

theorem later (prev : Option Block) (i : Nat) (p : Pair) (ps : List Pair)
    (checked : validate prev i (p :: ps) = none) :
    ∀ q ∈ ps, earlier p q := by
  induction ps generalizing p prev i with
  | nil => simp
  | cons q qs ih =>
    have rest := ((checkedStep _ _ _ _).mp checked).2.2
    obtain ⟨bound,height,_⟩ := ((checkedStep _ _ _ _).mp rest).1.2 p.1 rfl
    rw [successor, Nat.mod_eq_of_lt bound] at height
    have forward : earlier p q := by simp [earlier, height]
    intro x member
    rcases List.mem_cons.mp member with rfl | other
    · exact forward
    · exact Nat.lt_trans forward (ih _ _ _ rest x other)

theorem increasing (prev : Option Block) (i : Nat) (xs : List Pair)
    (checked : validate prev i xs = none) : xs.Pairwise earlier := by
  induction xs generalizing prev i with
  | nil => exact .nil
  | cons p ps ih =>
    exact .cons (later prev i p ps checked)
      (ih _ _ ((checkedStep _ _ _ _).mp checked).2.2)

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
    (checked : validate none 0 xs = none) :
    ancientPart n xs ++ livePart n xs = xs :=
  splitOrdered xs n (increasing none 0 xs checked)

#print axioms callShape
#print axioms pairedAt
#print axioms fetchedExactly
#print axioms downloaderCall
#print axioms badLinkFirst
#print axioms transactionFirst
#print axioms checkedStep
#print axioms noSidecars
#print axioms later
#print axioms increasing
#print axioms ancientIff
#print axioms liveIff
#print axioms allPairs
#print axioms splitOrdered
#print axioms cutover

#print axioms emptyCall
#print axioms shortCall
#print axioms absentFirst
#print axioms linkedIff

end Ghost.ReceiptImport
