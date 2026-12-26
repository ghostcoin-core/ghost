import SearchWalk

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

-- Strictly increasing critical bits. At a split, both subtrees share
-- the earlier bits and occupy opposite sides of the indicated key bit.
inductive Sound : Nat → Tree → Prop
  | leaf {floor : Nat} {p : Point} (space : floor ≤ 256)
      (key : p.key < 2^256) (pos : p.pos < 2^40) : Sound floor (.leaf p)
  | branch {floor id i : Nat} {l r : Tree}
      (after : floor ≤ i) (small : i < 256)
      (left : Sound (i+1) l) (right : Sound (i+1) r)
      (shared : ∀ a b, contains a l → contains b r → high a.key i = high b.key i)
      (lower : ∀ a, contains a l → turn a.key i = false)
      (upper : ∀ b, contains b r → turn b.key i = true) :
      Sound floor (.branch id i l r)

variable {floor id i d q : Nat} {t l r : Tree} {e a b : Point}

theorem maximumIn (t : Tree) : contains (maximum t) t := by
  induction t with
  | leaf => rfl
  | branch _ _ _ _ _ ih => exact Or.inr ih

theorem resultIn (t : Tree) (q : Nat) (here : Coordinate) :
    contains (visit q here t).found t := by
  induction t generalizing here with
  | leaf => rfl
  | branch id i l r ihl ihr =>
    cases dir : turn q i
    · simp only [visit, dir, Bool.false_eq_true, if_false, push, contains]
      exact .inl (ihl _)
    · simp only [visit, dir, if_true, push, contains]
      exact .inr (ihr _)

theorem limits (s : Sound floor t) (mem : contains e t) :
    e.key < 2^256 ∧ e.pos < 2^40 := by
  induction s with
  | leaf _ key pos => cases mem; exact ⟨key, pos⟩
  | branch _ _ _ _ _ _ _ ihl ihr => exact Or.elim mem ihl ihr

theorem maxBound (s : Sound floor t) (mem : contains e t) :
    e.key ≤ (maximum t).key := by
  induction s with
  | leaf => cases mem; exact Nat.le_refl _
  | @branch _ _ _ _ r _ small _ _ shared lower upper _ ihr =>
    rcases mem with left | right
    · have h := maximumIn r
      exact Nat.le_of_lt (keyOrder (shared _ _ left h) small (lower _ left) (upper _ h))
    · exact ihr right

theorem matching (s : Sound floor t) (mem : contains e t) (here : Coordinate) :
    (visit e.key here t).found = e := by
  induction s generalizing here with
  | leaf => exact mem
  | branch _ _ _ _ _ lower upper ihl ihr =>
    rcases mem with left | right
    · simp [visit, push, lower _ left, ihl left]
    · simp [visit, push, upper _ right, ihr right]

theorem branchesAgree (s : Sound floor (.branch id i l r))
    (ma : contains a (.branch id i l r)) (mb : contains b (.branch id i l r)) :
    high a.key i = high b.key i := by
  cases s with
  | branch _ _ _ _ shared =>
    rcases ma with ha | ha <;> rcases mb with hb | hb
    · have m := maximumIn r
      exact (shared _ _ ha m).trans (shared _ _ hb m).symm
    · exact shared _ _ ha hb
    · exact (shared _ _ hb ha).symm
    · have m := maximumIn l
      exact (shared _ _ m ha).symm.trans (shared _ _ m hb)

theorem chosenTurn (s : Sound floor (.branch id i l r)) (key : Nat) (here : Coordinate) :
    turn (visit key here (.branch id i l r)).found.key i = turn key i := by
  cases s with
  | branch _ _ _ _ _ lower upper =>
    cases dir : turn key i
    · simp only [visit, dir, Bool.false_eq_true, if_false, push]
      exact lower _ (resultIn _ _ _)
    · simp only [visit, dir, if_true, push]
      exact upper _ (resultIn _ _ _)

theorem walkBound (s : Sound floor t) (key : Nat) (here : Coordinate) :
    let path := (visit key here t).path
    path.length + floor ≤ 256 ∧ ∀ step ∈ path, floor ≤ step.level ∧ step.level < 256 := by
  induction s generalizing here with
  | leaf space _ _ => simp [visit, space]
  | @branch _ id i _ _ le small _ _ _ _ _ ihl ihr =>
    cases dir : turn key i
    · obtain ⟨len, steps⟩ := ihl (child id false)
      simp only [visit, dir, Bool.false_eq_true, if_false, push, List.length_cons, List.mem_cons]
      refine ⟨by omega, ?_⟩
      rintro step (rfl | mem)
      · exact ⟨le,small⟩
      · have := steps step mem
        omega
    · obtain ⟨len, steps⟩ := ihr (child id true)
      simp only [visit, dir, if_true, push, List.length_cons, List.mem_cons]
      refine ⟨by omega, ?_⟩
      rintro step (rfl | mem)
      · exact ⟨le,small⟩
      · have := steps step mem
        omega

structure Apart (q d key : Nat) : Prop where
  bound : d < 256
  shared : high q d = high key d
  different : turn q d ≠ turn key d

theorem splitValid (s : Sound floor t) (range : q < 2^256) (here : Coordinate)
    (different : (visit q here t).found.key ≠ q) :
    let w := visit q here t
    Apart q (splitAt q w) w.found.key := by
  have h := (limits s (resultIn t q here)).1
  have short := diffLength q (visit q here t).found.key
  have ne := mt equalBits.mp (Ne.symm different)
  have lt : differing q (visit q here t).found.key < 256 := by omega
  simp only [splitAt, firstDifference range h]
  exact ⟨lt, common range h, differentBit lt range h⟩

theorem goesLeft {key : Nat} (apart : Apart q d key) (dir : turn q d = false) :
    q < key := by
  have ne := apart.different
  exact keyOrder apart.shared apart.bound dir (by cases h : turn key d <;> simp_all)

theorem goesRight {key : Nat} (apart : Apart q d key) (dir : turn q d = true) :
    key < q := by
  have ne := apart.different
  exact keyOrder apart.shared.symm apart.bound (by cases h : turn key d <;> simp_all) dir

-- The first differing bit cannot equal a critical bit at which we
-- already chose the query's own side.
theorem stoppedAbove (s : Sound floor (.branch id i l r)) {here : Coordinate}
    (apart : Apart q d (visit q here (.branch id i l r)).found.key) (off : d ≤ i) :
    d < i ∧ ∀ p, contains p (.branch id i l r) → Apart q d p.key := by
  have ne : d ≠ i := by
    rintro rfl
    exact apart.different (chosenTurn s _ _).symm
  have lt : d < i := by omega
  have bound : i < 256 := by cases s; assumption
  refine ⟨lt, ?_⟩
  intro p mem
  have eq := branchesAgree s (resultIn _ q here) mem
  exact ⟨apart.bound, apart.shared.trans (shorter eq off),
    fun h => apart.different (h.trans (sameTurn eq lt (Nat.le_of_lt bound)).symm)⟩

theorem continued (s : Sound floor (.branch id i l r)) {here : Coordinate}
    (eq : high q d = high (visit q here (.branch id i l r)).found.key d) (more : i < d)
    (mem : contains e (.branch id i l r)) : high q i = high e.key i :=
  (shorter eq (Nat.le_of_lt more)).trans (branchesAgree s (resultIn _ _ _) mem)

#print axioms maximumIn
#print axioms resultIn
#print axioms limits
#print axioms maxBound
#print axioms matching
#print axioms branchesAgree
#print axioms chosenTurn
#print axioms walkBound
#print axioms splitValid
#print axioms goesLeft
#print axioms goesRight
#print axioms stoppedAbove
#print axioms continued

end Ghost.Writes.Search
