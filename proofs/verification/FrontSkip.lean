import FrontMachine

namespace Ghost.Opening.Frontier

-- The only fact needed about a skipped level is its low bit. No
-- injectivity or other property of the digest operation is required.
theorem runBound (n i w : Nat) : clearRun n i w ≤ w := by
  induction w generalizing i with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    rw [clearRun]
    split
    · exact Nat.succ_le_succ (ih (i+1))
    · exact Nat.zero_le _

theorem skippedBit (n i w j : Nat) (beginAt : i ≤ j)
    (inside : j < i + clearRun n i w) : ((n >>> j) &&& 1) = 0 := by
  induction w generalizing i with
  | zero => simp [clearRun] at inside; omega
  | succ w ih =>
    rw [clearRun] at inside
    split at inside
    · rename_i clear
      by_cases start : j = i
      · exact start.symm ▸ clear
      · exact ih (i+1) (by omega) (by omega)
    · omega

theorem firstSet (n i w : Nat) (found : clearRun n i w < w) :
    ((n >>> (i + clearRun n i w)) &&& 1) = 1 := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    rw [clearRun] at found ⊢
    split
    · rename_i clear
      rw [if_pos clear] at found
      rw [show i + (clearRun n (i+1) w + 1) = i+1 + clearRun n (i+1) w by omega]
      exact ih (i+1) (by omega)
    · rename_i nonzero
      rw [Nat.add_zero, Nat.and_one_is_mod]
      rw [Nat.and_one_is_mod] at nonzero
      omega

theorem tableBound (h n : Nat) : firstLevel h n ≤ h := Nat.min_le_left _ _

theorem liveAtStart (h n : Nat) (live : firstLevel h n < h) :
    ((n >>> firstLevel h n) &&& 1) = 1 ∨ 64 ≤ firstLevel h n := by
  unfold firstLevel at *
  have e : min h (clearRun n 0 64) = clearRun n 0 64 := by omega
  rw [e]
  by_cases unfilled : clearRun n 0 64 < 64
  · left
    simpa using firstSet n 0 64 unfilled
  · omega

theorem dropEmpty (K tag f n d i m) (room : m ≤ d)
    (clear : ∀ j : Nat, i ≤ j → j < i+m → ((n >>> j) &&& 1) = 0) :
    rootLoop K tag f n d i (zero K tag i) =
      rootLoop K tag f n (d-m) (i+m) (zero K tag (i+m)) := by
  induction m generalizing d i with
  | zero => simp
  | succ m ih =>
    cases d with
    | zero => omega
    | succ d =>
      have b := clear i (Nat.le_refl _) (by omega)
      rw [rootLoop]
      simp only [b, Nat.zero_ne_one, if_false, Nat.succ_sub_succ_eq_sub]
      rw [show i + (m+1) = i+1+m by omega]
      exact ih d (i+1) (by omega) (fun j lo hi => clear j (by omega) (by omega))

def frontierRoot (K : Hash) (tag : List Nat) (f : Front) (h n : Nat) :=
  if n = 2^h then f.finalRoot
  else
    let start := firstLevel h n
    rootLoop K tag f n (h-start) start (zero K tag start)

theorem sharedFold (K tag f h n) :
    frontierRoot K tag f h n = root K tag f h n := by
  unfold frontierRoot root
  split
  · rfl
  · have same := dropEmpty K tag f n h 0 (firstLevel h n) (tableBound h n)
      (fun j lo hi => skippedBit n 0 64 j lo (by unfold firstLevel at hi; omega))
    simpa only [Nat.zero_add, rootLoopMatches, Nat.pow_zero, Nat.div_one] using same.symm

theorem sharedReadback {K tag f h n a} (ok : Correct K tag h n f a) :
    frontierRoot K tag f h n = levels K tag 0 a h 0 :=
  (sharedFold K tag f h n).trans (readRoot ok)

-- Count parent operations in the fold only. The release table is
-- already available and a completed tree returns its stored root.
def foldSteps (h n : Nat) : Nat :=
  if n = 2^h then 0 else h - firstLevel h n

theorem emptyRun (w i : Nat) : clearRun 0 i w = w := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih => simp [clearRun, ih]

theorem emptyCost {h : Nat} (width : h ≤ 64) : foldSteps h 0 = 0 := by
  simp [foldSteps, firstLevel, emptyRun, Nat.min_eq_left width]

theorem completedCost (h : Nat) : foldSteps h (2^h) = 0 := by simp [foldSteps]

theorem exactSavings {h n : Nat} (openTree : n ≠ 2^h) :
    foldSteps h n + firstLevel h n = h := by
  simp only [foldSteps, if_neg openTree]
  exact Nat.sub_add_cancel (tableBound h n)

theorem releaseExamples :
    foldSteps 32 0 = 0 ∧ foldSteps 32 4096 = 20 ∧
    foldSteps 32 4097 = 32 ∧ foldSteps 32 (2^31) = 1 ∧
    foldSteps 32 (2^32) = 0 := by decide

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.runBound
#print axioms Ghost.Opening.Frontier.skippedBit
#print axioms Ghost.Opening.Frontier.firstSet
#print axioms Ghost.Opening.Frontier.tableBound
#print axioms Ghost.Opening.Frontier.liveAtStart
#print axioms Ghost.Opening.Frontier.dropEmpty
#print axioms Ghost.Opening.Frontier.sharedFold
#print axioms Ghost.Opening.Frontier.sharedReadback
#print axioms Ghost.Opening.Frontier.emptyRun
#print axioms Ghost.Opening.Frontier.emptyCost
#print axioms Ghost.Opening.Frontier.completedCost
#print axioms Ghost.Opening.Frontier.exactSavings
#print axioms Ghost.Opening.Frontier.releaseExamples
