import FrontHistory
import FrontSelect

namespace Ghost.Opening.Frontier

-- Extract the low bit after a logical right shift. The load path has
-- already checked n ≤ 2^32 before performing the addition on a uint64.
theorem fitsWord {n : Nat} (bounded : n ≤ capacity) : n+1 < 2^64 := by
  have limit : capacity + 1 < 2^64 := by decide
  omega

theorem selects (h n i : Nat) : selected h n i = true ↔
    n = 2^h ∨ n.testBit i = true ∨ (n+1).testBit i = true := by
  unfold selected
  rw [decide_eq_true_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have bit (a : Nat) : a / 2^i % 2 = 1 ↔ a.testBit i = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [bit, Nat.testBit_or, Bool.or_eq_true]

def sparse (f : Front) (h n : Nat) : Front :=
  ⟨fun i => if selected h n i then f.slots i else (fun _ => 0), f.finalRoot⟩

theorem readFull (f h) : sparse f h (2^h) = f := by
  have all (i) : selected h (2^h) i = true := (selects ..).mpr (Or.inl rfl)
  simp only [sparse, all, ite_true]

-- Agreement is required at live subtrees and the prospective write only.
def Reads (g f : Front) (l n : Nat) : Prop :=
  ∀ i, (n.testBit i = true ∨ (n+1).testBit i = true) → g.slots (l+i) = f.slots (l+i)

theorem readLive (f h n) : Reads (sparse f h n) f 0 n := by
  intro i hit
  rw [Nat.zero_add]
  exact if_pos ((selects ..).mpr (Or.inr hit))

variable {g f : Front} {l n : Nat}

theorem Reads.here (ok : Reads g f l n) : g.slots l = f.slots l := by
  apply ok 0
  simp only [Nat.testBit_zero, decide_eq_true_eq]
  omega

theorem Reads.carry (ok : Reads g f l n) (odd : n % 2 ≠ 0) :
    Reads g f (l+1) (n/2) := by
  intro i hit
  rw [show l+1+i = l+(i+1) by omega]
  apply ok
  rw [Nat.testBit_add_one, Nat.testBit_add_one, show (n+1)/2 = n/2 + 1 by omega]
  exact hit

def Live (g f : Front) (l n : Nat) : Prop :=
  ∀ i, n.testBit i = true → g.slots (l+i) = f.slots (l+i)

theorem Reads.active (ok : Reads g f l n) : Live g f l n :=
  fun i hit => ok i (.inl hit)

theorem Live.carry (ok : Live g f l n) : Live g f (l+1) (n/2) := by
  intro i hit
  rw [show l+1+i = l+(i+1) by omega]
  apply ok
  rwa [Nat.testBit_add_one]

theorem Live.climbs (K tag h cur) (ok : Live g f l n) :
    climb K tag g h l n cur = climb K tag f h l n cur := by
  induction h generalizing l n cur with
  | zero => rfl
  | succ h ih =>
    rw [climb,climb]
    by_cases odd : n % 2 = 1
    · have atHead : g.slots l = f.slots l := ok 0 (by rw [Nat.testBit_zero,decide_eq_true_eq]; exact odd)
      simp only [odd, ite_true, atHead]
      exact ih _ ok.carry
    · simp only [odd, ite_false]
      exact ih _ ok.carry

theorem sameRoot (K tag f h n) :
    root K tag (sparse f h n) h n = root K tag f h n := by
  unfold root
  split
  · rfl
  · exact Live.climbs _ _ _ _ (readLive f h n).active

-- The nonzero check is over set bits only. The final root and scalar
-- fields are never filtered.
def occupied (f : Front) (h n : Nat) :=
  ∀ i < h, n.testBit i = true → f.slots i ≠ (fun _ => 0)

theorem sameCheck (f h n) : occupied (sparse f h n) h n ↔ occupied f h n := by
  have eq (i) (hit : n.testBit i = true) : (sparse f h n).slots i = f.slots i := by
    simpa only [Nat.zero_add] using (readLive f h n).active i hit
  constructor
  · intro ok i lt hit
    rw [← eq i hit]
    exact ok i lt hit
  · intro ok i lt hit
    rw [eq i hit]
    exact ok i lt hit

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.fitsWord
#print axioms Ghost.Opening.Frontier.selects
#print axioms Ghost.Opening.Frontier.readFull
#print axioms Ghost.Opening.Frontier.readLive
#print axioms Ghost.Opening.Frontier.Reads.here
#print axioms Ghost.Opening.Frontier.Reads.carry
#print axioms Ghost.Opening.Frontier.Live.climbs
#print axioms Ghost.Opening.Frontier.sameRoot
#print axioms Ghost.Opening.Frontier.sameCheck
