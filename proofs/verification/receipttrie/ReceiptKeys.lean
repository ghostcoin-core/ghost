import ReceiptSource

/- A strict order by the first different digit. Unlike a lexicographic
   comparison that also orders prefixes, this requires both differing
   digits to exist. It works for both bytes and paths. -/
namespace Ghost.ReceiptTrie

inductive Before : List Nat → List Nat → Prop where
  | head {a b xs ys} (lt : a < b) : Before (a :: xs) (b :: ys)
  | next {x xs ys} (rest : Before xs ys) : Before (x :: xs) (x :: ys)

theorem Before.append {xs ys} (h : Before xs ys) (us vs : List Nat) :
    Before (xs ++ us) (ys ++ vs) := by
  induction h with
  | head step => exact .head step
  | next _ ih => exact .next ih

theorem Before.push {xs ys} (h : Before xs ys) (start : List Nat) :
    Before (start ++ xs) (start ++ ys) := by
  induction start with
  | nil => exact h
  | cons _ _ ih => exact .next ih

theorem Before.noPrefix {xs ys} (h : Before xs ys) (tail : List Nat) :
    xs ++ tail ≠ ys ∧ ys ++ tail ≠ xs := by
  induction h with
  | head lt =>
    have a := Nat.ne_of_lt lt
    simp [a, Ne.symm a]
  | next _ ih => simpa using ih

theorem widthBounds {n} (h : n < 2^64) :
    0 < positionWidth n ∧ positionWidth n ≤ 8 ∧ n < 256 ^ positionWidth n ∧
    (1 < positionWidth n → 256 ^ (positionWidth n - 1) ≤ n) := by
  unfold positionWidth
  repeat' first | split | omega

theorem widthMono {i j} (le : i ≤ j) (bound : j < 2^64) :
    positionWidth i ≤ positionWidth j := by
  have a := widthBounds (Nat.lt_of_le_of_lt le bound)
  have b := widthBounds bound
  by_cases wide : positionWidth j < positionWidth i
  · have lo := a.2.2.2 (by omega)
    have pow : 256 ^ positionWidth j ≤ 256 ^ (positionWidth i - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · omega

theorem fixedNext (n v : Nat) :
    fixed (n+1) v = fixed n (v/256) ++ [v%256] := by
  unfold fixed
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.length_ofFn] at hi
  by_cases h : i < n
  · rw [List.getElem_append_left (by simpa using h)]
    rw [List.getElem_ofFn, List.getElem_ofFn]
    dsimp [digit]
    rw [show n - i = (n - 1 - i) + 1 by omega, Nat.pow_succ, Nat.div_div_eq_div_mul,
      Nat.mul_comm 256]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    have e : i = n := by omega
    subst i
    simp [digit]

theorem fixedBefore {w i j} (lt : i < j) (bound : j < 256 ^ w) :
    Before (fixed w i) (fixed w j) := by
  induction w generalizing i j with
  | zero => simp only [Nat.pow_zero] at bound; omega
  | succ w ih =>
    rw [fixedNext, fixedNext]
    by_cases h : i / 256 = j / 256
    · rw [h]
      exact (Before.head (xs := []) (ys := []) (show i % 256 < j % 256 by omega)).push _
    · have m : j / 256 < 256 ^ w := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa only [Nat.pow_succ] using bound
      exact (ih (by omega) m).append _ _

def digits : List Nat → List Nat
  | [] => []
  | b :: bs => b / 16 :: b % 16 :: digits bs

def key (i : Nat) := digits (encodePosition i)

theorem openingPath (i : Nat) : pathKey (encodePosition i) = key i ++ [16] := by
  unfold key
  induction encodePosition i with
  | nil => rfl
  | cons b bs ih => simp only [pathKey, digits, List.cons_append, ih]

theorem digitOrder {xs ys} (h : Before xs ys) : Before (digits xs) (digits ys) := by
  induction h with
  | @head a b _ _ lt =>
    rw [digits, digits]
    by_cases same : a / 16 = b / 16
    · rw [same]
      exact .next (.head (by omega))
    · exact .head (by omega)
  | next _ ih => exact .next (.next ih)

theorem digitCount (xs : List Nat) : (digits xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [digits, List.length_cons, List.length_cons, List.length_cons, ih]
    omega

theorem digitLimit {xs : List Nat} (h : ∀ x ∈ xs, x < 256) : ∀ x ∈ digits xs, x < 16 := by
  induction xs with
  | nil => simp [digits]
  | cons b bs ih =>
    have limit := h b (by simp)
    rw [digits]
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact ih (by intro z hz; exact h z (by simp [hz])) x hx

theorem keyBounds {i} (h : i < 2^64) :
    0 < (key i).length ∧ (key i).length ≤ 18 ∧ (∀ x ∈ key i, x < 16) := by
  have width := widthBounds h
  unfold key
  rw [digitCount]
  unfold encodePosition
  split
  · exact ⟨by decide, by decide, digitLimit (by simp)⟩
  split
  · exact ⟨by simp, by simp, digitLimit (by simp; omega)⟩
  simp only [List.length_cons, fixed, List.length_ofFn]
  refine ⟨by omega, by omega, digitLimit ?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · omega
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact Nat.mod_lt _ (by decide)

end Ghost.ReceiptTrie

#print axioms Ghost.ReceiptTrie.Before.append
#print axioms Ghost.ReceiptTrie.Before.push
#print axioms Ghost.ReceiptTrie.Before.noPrefix
#print axioms Ghost.ReceiptTrie.widthBounds
#print axioms Ghost.ReceiptTrie.widthMono
#print axioms Ghost.ReceiptTrie.fixedNext
#print axioms Ghost.ReceiptTrie.fixedBefore
#print axioms Ghost.ReceiptTrie.openingPath
#print axioms Ghost.ReceiptTrie.digitOrder
#print axioms Ghost.ReceiptTrie.digitCount
#print axioms Ghost.ReceiptTrie.digitLimit
#print axioms Ghost.ReceiptTrie.keyBounds
