import Retained

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

-- Resume walks occupied subtrees from right to left. The loop's start
-- register before slot l has discarded precisely the lower l bits.
def startAt (n l : Nat) := n / 2^l * 2^l

def rescan (n p : Nat) : Nat → Nat → Nat → Offsets → Offsets
  | 0, _, _, f => f
  | k+1, l, start, f =>
    let next := if occupied n l then start - 2^l else start
    let first := if occupied n l then store f l (marked p next) else f
    rescan n p k (l+1) next first

def resumeOffsets (n p : Nat) (f : Offsets) := rescan n p steps 0 n f

theorem widthTest (n j : Nat) : n &&& (1 <<< j) ≠ 0 ↔ n.testBit j := by
  rw [Nat.one_shiftLeft]
  constructor
  · intro nz
    by_cases bit : n.testBit j
    · exact bit
    exfalso
    apply nz
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases eq : j = i
    · subst i
      simpa [Nat.testBit_and] using bit
    · simp [Nat.testBit_and, eq]
  · intro bit z
    have := congrArg (fun t : Nat => t.testBit j) z
    simp [Nat.testBit_and, bit] at this

theorem sourceBit (n l : Nat) : occupied n l = n.testBit l := by
  simp [occupied,widthTest]

theorem nextStart (n l : Nat) : (if n.testBit l then startAt n l - 2^l else startAt n l) =
    startAt n (l+1) := by
  unfold startAt
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2^l) 2, ← Nat.mul_assoc]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split
  next odd =>
    simp at odd
    have e : n/2^l/2 * 2 = n/2^l - 1 := by omega
    rw [e,Nat.sub_mul,Nat.one_mul]
  next even =>
    simp at even
    rw [show n/2^l/2 * 2 = n/2^l by omega]

theorem widthSafe {n l : Nat} (within : n ≤ capacity) (slot : l < steps)
    (occupied : n.testBit l) :
    l < 64 ∧ (1 <<< l) ≤ startAt n l ∧ startAt n l ≤ n ∧ n < 2^64 := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at occupied
  simp only [decide_eq_true_eq] at occupied
  have enough : 1 ≤ n/2^l := Nat.pos_of_ne_zero (by intro e; simp [e] at occupied)
  rw [Nat.one_shiftLeft]
  exact ⟨Nat.lt_of_lt_of_le slot (by decide),by simpa using Nat.mul_le_mul_right (2^l) enough,
    Nat.div_mul_le_self _ _,Nat.lt_of_le_of_lt within (by decide)⟩

theorem scanExact (n p k l : Nat) (f : Offsets) (j : Nat) :
    rescan n p k l (startAt n l) f j =
    if l ≤ j ∧ j < l+k ∧ n.testBit j then marked p (startAt n (j+1)) else f j := by
  induction k generalizing l f with
  | zero =>
    rw [rescan,if_neg (by omega)]
  | succ k ih =>
    rw [rescan]
    simp only [sourceBit,nextStart,ih,Nat.add_right_comm l 1 k]
    by_cases curr : j = l
    · subst j
      by_cases bit : n.testBit l <;> simp [bit,store]
    · by_cases early : j < l
      · simp [show ¬(l+1 ≤ j) by omega,show ¬(l ≤ j) by omega]
        split <;> simp [store,curr]
      · simp [show l+1 ≤ j by omega,show l ≤ j by omega,Nat.add_assoc]
        split
        · rfl
        · split <;> simp [store,curr]

theorem offsetExact (n p : Nat) (f : Offsets) (j : Nat) :
    resumeOffsets n p f j =
      if j < steps ∧ n.testBit j then marked p ((n/2^j-1)*2^j) else f j := by
  have eq := scanExact n p steps 0 f j
  simp only [Nat.zero_le, true_and, Nat.zero_add, show startAt n 0 = n by simp [startAt]] at eq
  rw [resumeOffsets,eq]
  split
  next occ =>
    rw [← nextStart,if_pos occ.2,startAt,Nat.sub_mul,Nat.one_mul]
  · rfl

theorem offsetBound {n p : Nat} {f : Offsets} (e : Bounded f 0) :
    Bounded (resumeOffsets n p f) 1 := by
  intro j
  rw [offsetExact]
  split
  · unfold marked
    split <;> decide
  · exact Nat.le_trans (e _) (by decide)

theorem marksOfOccupied {h l n p i : Nat} {f : Offsets} (occ : ∀ j ≤ h,
    n/2^j%2 = 1 → (f (l+j) ≤ i ↔ n/2^j-1 ≤ p/2^j)) : Marks f i h l n p := by
  induction h generalizing l n p with
  | zero =>
    intro full
    subst n
    simpa using occ 0 (Nat.zero_le _) (by decide)
  | succ h ih =>
    constructor
    · simpa using occ 0 (Nat.zero_le _)
    · apply ih
      intro j hj
      simpa only [Nat.pow_succ',Nat.div_div_eq_div_mul,Nat.add_right_comm l 1 j,
        Nat.add_assoc] using occ (j+1) (Nat.succ_le_succ hj)

theorem resumeMarks (n p : Nat) (f : Offsets) :
    Marks (resumeOffsets n p f) 0 depth 0 n p := by
  apply marksOfOccupied
  intro j hj bit
  have occupied : n.testBit j := by simp [Nat.testBit_eq_decide_div_mod_eq,bit]
  have slot : j < steps := Nat.lt_succ_of_le hj
  rw [Nat.zero_add, offsetExact,if_pos ⟨slot,occupied⟩,
    Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  unfold marked
  split <;> omega

end Ghost.StreamPaths

#print axioms Ghost.StreamPaths.widthTest
#print axioms Ghost.StreamPaths.sourceBit
#print axioms Ghost.StreamPaths.nextStart
#print axioms Ghost.StreamPaths.widthSafe
#print axioms Ghost.StreamPaths.scanExact
#print axioms Ghost.StreamPaths.offsetExact
#print axioms Ghost.StreamPaths.offsetBound
#print axioms Ghost.StreamPaths.marksOfOccupied
#print axioms Ghost.StreamPaths.resumeMarks
