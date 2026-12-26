import ReceiptImportInput

namespace Ghost.ReceiptImport

-- The split point is updated on a successful cold test and left
-- unchanged thereafter. This models the Go counter also on empty slices.
theorem scanAppend (n i j : Nat) (xs ys : List Pair) :
    scan n (xs ++ ys) i j = scan n ys (i + xs.length) (scan n xs i j) := by
  induction xs generalizing i j with
  | nil => simp [scan]
  | cons p ps ih =>
    rw [List.cons_append, scan, ih, scan, List.length_cons]
    congr 1
    omega

theorem scanPrefix (n : Nat) (xs : List Pair) (all : ∀ p ∈ xs, p.1.key.number ≤ n)
    (i : Nat) : scan n xs i i = i + xs.length := by
  induction xs generalizing i with
  | nil => simp [scan]
  | cons p ps ih =>
    obtain ⟨early,rest⟩ := List.forall_mem_cons.mp all
    have hit : cold n p = true := by simp [cold,early]
    rw [scan, if_pos hit, ih rest, List.length_cons]
    omega

theorem scanSuffix (n : Nat) (xs : List Pair) (all : ∀ p ∈ xs, n < p.1.key.number)
    (i j : Nat) : scan n xs i j = j := by
  induction xs generalizing i with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨late,rest⟩ := List.forall_mem_cons.mp all
    have miss : cold n p = false := by simp [cold,Nat.not_le.mpr late]
    rw [scan, miss, if_neg (by decide), ih rest]

theorem splitCount (n : Nat) (xs : List Pair) (valid : validate none 0 xs = none) :
    splitAtLimit n xs = (ancientPart n xs).length := by
  have first : ∀ p ∈ ancientPart n xs, p.1.key.number ≤ n :=
    fun p h => ((ancientIff p xs n).mp h).2
  have later : ∀ p ∈ livePart n xs, n < p.1.key.number :=
    fun p h => ((liveIff p xs n).mp h).2
  calc
    _ = scan n (ancientPart n xs ++ livePart n xs) 0 0 := by rw [cutover _ _ valid]; rfl
    _ = _ := by rw [scanAppend, scanPrefix _ _ first, scanSuffix _ _ later, Nat.zero_add]

theorem splitSlices (n : Nat) (xs : List Pair) (valid : validate none 0 xs = none) :
    xs.take (splitAtLimit n xs) = ancientPart n xs ∧
    xs.drop (splitAtLimit n xs) = livePart n xs := by
  have h := cutover xs n valid
  rw [splitCount _ _ valid]
  have both (a b body : List Pair) (same : a ++ b = body) :
      body.take a.length = a ∧ body.drop a.length = b := by
    subst body
    exact ⟨List.take_left, List.drop_left⟩
  exact both _ _ _ h

theorem slicePairs (bs : List Block) (rs : List Group) (k : Nat) :
    (bs.take k).zip (rs.take k) = (bs.zip rs).take k ∧
      (bs.drop k).zip ((rs.take bs.length).drop k) = (bs.zip rs).drop k := by
  induction bs generalizing rs k with
  | nil => simp
  | cons b bs ih =>
    cases rs with
    | nil => simp
    | cons r rs =>
      cases k with
      | zero => simpa using (ih rs 0).2
      | succ n => simpa using ih rs n

-- The two Go lists are cut at the same index. Extra receipt groups
-- after the last block never become part of either batch.
theorem pairedSlices (n : Nat) (bs : List Block) (rs : List Group)
    (valid : validate none 0 (bs.zip rs) = none) :
    let xs := bs.zip rs
    let k := splitAtLimit n xs
    (bs.take k).zip (rs.take k) = ancientPart n xs ∧
      (bs.drop k).zip ((rs.take bs.length).drop k) = livePart n xs := by
  obtain ⟨a,b⟩ := splitSlices n (bs.zip rs) valid
  obtain ⟨first,rest⟩ := slicePairs bs rs (splitAtLimit n (bs.zip rs))
  exact ⟨first.trans a,rest.trans b⟩

theorem validationIndex (xs : List Pair) (prev : Option Block) (i pos : Nat)
    (e : Fault) (h : validate prev i xs = some (pos, e)) :
    i ≤ pos ∧ pos < i + xs.length := by
  induction xs generalizing prev i with
  | nil => simp [validate] at h
  | cons p ps ih =>
    rw [validate] at h
    rw [List.length_cons]
    split at h
    · simp at h; omega
    split at h
    · simp at h; omega
    split at h
    · simp at h; omega
    have := ih _ _ h
    omega

theorem rejectWrap (p q : Pair) (ps : List Pair)
    (height : p.1.key.number = 2^64-1) (next : q.1.present = true) (i : Nat) :
    validate (some p.1) i (q :: ps) = some (i,.discontinuity i) :=
  badLinkFirst _ _ _ _ next (.inl (by omega))

#print axioms scanAppend
#print axioms scanPrefix
#print axioms scanSuffix
#print axioms splitCount
#print axioms splitSlices
#print axioms slicePairs
#print axioms pairedSlices
#print axioms validationIndex
#print axioms rejectWrap

end Ghost.ReceiptImport
