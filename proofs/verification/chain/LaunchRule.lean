import Std

/- A branch lists the headers with a known median time past, oldest
   first. Work, linkage, block identity and medians are inputs obtained
   from validated Bitcoin headers. This file models only the selection. -/
namespace Ghost.Supply

structure Anchor where
  height : Nat
  median : Nat
  block : Nat
  deriving DecidableEq, Repr

def scanCrossing (time : Nat) : List Anchor → Option Anchor
  | [] => none
  | b :: bs =>
    if b.median < time then scanCrossing time bs
    else if 5 ≤ bs.length then some b else none

-- The first header with a known median cannot itself be selected.
-- Its predecessor's median is unknown.
def selectAnchor (time : Nat) : List Anchor → Option Anchor
  | [] => none
  | b :: bs => if b.median < time then scanCrossing time bs else none

variable {time : Nat} {block : Anchor} {xs : List Anchor}

theorem scanSound (h : scanCrossing time xs = some block) :
    ∃ before after, xs = before ++ block :: after ∧
      (∀ b ∈ before, b.median < time) ∧ time ≤ block.median ∧ 5 ≤ after.length := by
  induction xs with
  | nil => simp [scanCrossing] at h
  | cons b rest ih =>
    simp only [scanCrossing] at h
    split at h
    · next lt =>
      obtain ⟨p, q, eq, low, reached, deep⟩ := ih h
      exact ⟨b :: p, q, by simp [eq], by simpa [lt] using low, reached, deep⟩
    · next ge =>
      split at h
      · next deep =>
        have eq := Option.some.inj h
        subst b
        exact ⟨[], rest, rfl, by simp, Nat.le_of_not_lt ge, deep⟩
      · contradiction

theorem scanComplete (before after : List Anchor)
    (low : ∀ b ∈ before, b.median < time) (reached : time ≤ block.median)
    (deep : 5 ≤ after.length) :
    scanCrossing time (before ++ block :: after) = some block := by
  induction before with
  | nil => simp [scanCrossing, Nat.not_lt.mpr reached, deep]
  | cons b rest ih =>
    have hb := low b (by simp)
    simp [scanCrossing, hb, ih (fun x hx => low x (by simp [hx]))]

/-- The crossing is the first known qualifying median, with a known
    earlier median and six confirmations counting the crossing itself. -/
theorem firstConfirmed (h : selectAnchor time xs = some block) :
    ∃ before after, xs = before ++ block :: after ∧ before ≠ [] ∧
      (∀ b ∈ before, b.median < time) ∧ time ≤ block.median ∧ 6 ≤ after.length + 1 := by
  cases xs with
  | nil => simp [selectAnchor] at h
  | cons b rest =>
    simp only [selectAnchor] at h
    split at h
    · next lt =>
      obtain ⟨p, q, eq, low, reached, deep⟩ := scanSound h
      exact ⟨b :: p, q, by simp [eq], by simp, by simpa [lt] using low, reached, by omega⟩
    · contradiction

theorem confirmedSelected (before after : List Anchor) (known : before ≠ [])
    (low : ∀ b ∈ before, b.median < time) (reached : time ≤ block.median)
    (deep : 6 ≤ after.length + 1) :
    selectAnchor time (before ++ block :: after) = some block := by
  cases before with
  | nil => contradiction
  | cons b rest =>
    have hb := low b (by simp)
    simp only [List.cons_append, selectAnchor, if_pos hb]
    exact scanComplete rest after (fun x hx => low x (by simp [hx])) reached (by omega)

/-- Replacing *all* successors above the selected block leaves the
    selection unchanged whenever confirmation depth is restored. -/
theorem shallowStable (h : selectAnchor time xs = some block) :
    ∃ before after, xs = before ++ block :: after ∧
      ∀ replacement : List Anchor, 5 ≤ replacement.length →
        selectAnchor time (before ++ block :: replacement) = some block := by
  obtain ⟨p, q, eq, known, low, reached, _⟩ := firstConfirmed h
  exact ⟨p, q, eq, fun r deep => confirmedSelected p r known low reached (by omega)⟩

theorem cannotSkip (before after : List Anchor)
    (low : ∀ b ∈ before, b.median < time) (reached : time ≤ block.median)
    (short : after.length < 5) :
    selectAnchor time (before ++ block :: after) = none := by
  have unconfirmed : ∀ p : List Anchor, (∀ b ∈ p, b.median < time) →
      scanCrossing time (p ++ block :: after) = none := by
    intro p
    induction p with
    | nil => simp [scanCrossing, Nat.not_lt.mpr reached, Nat.not_le.mpr short]
    | cons b bs ih =>
      intro prior
      simp [scanCrossing, prior b (by simp), ih (fun x hx => prior x (by simp [hx]))]
  cases before with
  | nil => simp [selectAnchor, Nat.not_lt.mpr reached]
  | cons b bs =>
    simp [selectAnchor, low b (by simp), unconfirmed bs (fun x hx => low x (by simp [hx]))]

structure BitcoinTip where
  work : Nat
  branch : List Anchor

def leaders (tips : List BitcoinTip) : List BitcoinTip :=
  tips.filter fun t => tips.all fun other => decide (other.work ≤ t.work)

def chooseAnchor (time : Nat) (tips : List BitcoinTip) : Option Anchor :=
  match leaders tips with
  | [] => none
  | t :: ts =>
    let selected := selectAnchor time t.branch
    if ts.all (fun u => decide (selectAnchor time u.branch = selected)) then selected else none

variable {tips : List BitcoinTip} {tip : BitcoinTip}

theorem leaderExactly :
    tip ∈ leaders tips ↔ tip ∈ tips ∧ ∀ other ∈ tips, other.work ≤ tip.work := by
  simp [leaders, List.all_eq_true]

/-- A result exists only if every tip of greatest work selects it. -/
theorem heaviestAgree (ok : chooseAnchor time tips = some block) :
    leaders tips ≠ [] ∧ ∀ t ∈ leaders tips, selectAnchor time t.branch = some block := by
  unfold chooseAnchor at ok
  cases h : leaders tips with
  | nil => simp [h] at ok
  | cons t ts =>
    simp only [h] at ok
    split at ok
    · next same =>
      refine ⟨by simp, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ok
      · exact (of_decide_eq_true (List.all_eq_true.mp same u hu)).trans ok
    · contradiction

theorem tieRefused {x y : BitcoinTip} (hx : x ∈ leaders tips) (hy : y ∈ leaders tips)
    (different : selectAnchor time x.branch ≠ selectAnchor time y.branch) :
    chooseAnchor time tips = none := by
  cases h : chooseAnchor time tips with
  | none => rfl
  | some b =>
    have same := (heaviestAgree h).2
    exact False.elim (different ((same x hx).trans (same y hy).symm))

theorem genesisClock (h : selectAnchor time xs = some block) (width : block.median < 2^32) :
    time + 6000 ≤ block.median + 6000 ∧ block.median + 6000 < 2^64 := by
  obtain ⟨_, _, _, _, _, reached, _⟩ := firstConfirmed h
  omega

end Ghost.Supply

#print axioms Ghost.Supply.scanSound
#print axioms Ghost.Supply.scanComplete
#print axioms Ghost.Supply.firstConfirmed
#print axioms Ghost.Supply.confirmedSelected
#print axioms Ghost.Supply.shallowStable
#print axioms Ghost.Supply.cannotSkip
#print axioms Ghost.Supply.leaderExactly
#print axioms Ghost.Supply.heaviestAgree
#print axioms Ghost.Supply.tieRefused
#print axioms Ghost.Supply.genesisClock
