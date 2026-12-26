import SearchTree

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

-- Absence of a predecessor is meaningful in a subtree. The sentinel
-- rules it out at the root of any strictly positive query.
def Before (t : Tree) (q : Nat) : Option Point → Prop
  | none => ∀ p, contains p t → q ≤ p.key
  | some low => contains low t ∧ low.key < q ∧
      ∀ p, contains p t → p.key < q → p.key ≤ low.key

variable {floor id i d q : Nat} {t l r : Tree} {best : Option Point}

theorem leftCase (res : Before l q best) (off : ∀ p, contains p r → q < p.key) :
    Before (.branch id i l r) q best := by
  cases best with
  | none =>
    rintro p (a|b)
    · exact res p a
    · exact Nat.le_of_lt (off p b)
  | some p =>
    obtain ⟨mem, lt, max⟩ := res
    refine ⟨.inl mem, lt, ?_⟩
    rintro e (a|b) less
    · exact max e a less
    · exact False.elim ((Nat.not_lt.mpr (Nat.le_of_lt (off e b))) less)

theorem rightCase (s : Sound floor (.branch id i l r))
    (res : Before r q best) (off : ∀ p, contains p l → p.key < q) :
    Before (.branch id i l r) q (best.or (some (maximum l))) := by
  cases s with
  | branch _ small sl _ shared lo hi =>
    cases best with
    | none =>
      have last := maximumIn l
      refine ⟨.inl last, off _ last, ?_⟩
      rintro p (a|b) lt
      · exact maxBound sl a
      · exact False.elim ((Nat.not_lt.mpr (res p b)) lt)
    | some p =>
      obtain ⟨mem, lt, max⟩ := res
      refine ⟨.inr mem, lt, ?_⟩
      rintro e (a|b) less
      · exact Nat.le_of_lt (keyOrder (shared _ _ a mem) small (lo _ a) (hi _ mem))
      · exact max e b less

theorem allApart (s : Sound floor t) (sep : ∀ p, contains p t → Apart q d p.key) :
    Before t q (if turn q d then some (maximum t) else none) := by
  cases dir : turn q d
  · intro p mem
    exact Nat.le_of_lt (goesLeft (sep p mem) dir)
  · have last := maximumIn t
    exact ⟨last, goesRight (sep _ last) dir, fun _ e _ => maxBound s e⟩

def Mode (q d : Nat) (endPoint : Point) (take : Bool) : Prop :=
  (d = 256 ∧ endPoint.key = q ∧ take = false) ∨
  (Apart q d endPoint.key ∧ take = turn q d)

theorem modeHigh {p : Point} {take : Bool} (h : Mode q d p take) :
    high q d = high p.key d := by
  rcases h with ⟨_,rfl,_⟩ | ⟨apart,_⟩
  · rfl
  · exact apart.shared

-- Follow the chosen prefix. A right turn supplies a lower candidate
-- only when no later turn on this prefix supplies a better one.
theorem predecessor (s : Sound floor t) (here : Coordinate) {take : Bool}
    (ok : Mode q d (visit q here t).found take) :
    Before t q (candidate (visit q here t) d take) := by
  induction s generalizing here with
  | @leaf n p space key pos =>
    rcases ok with ⟨_,eq,rfl⟩ | ⟨apart,rfl⟩
    · change p.key = q at eq
      intro e mem
      cases mem
      exact Nat.le_of_eq eq.symm
    · apply allApart (Sound.leaf space key pos)
      intro e mem
      cases mem
      exact apart
  | @branch n j b a z le small sa sz shared lo hi ihl ihr =>
    have root : Sound n (.branch j b a z) := .branch le small sa sz shared lo hi
    by_cases more : b < d
    · have sharedHigh := modeHigh ok
      cases dir : turn q b
      · simp only [visit, dir, Bool.false_eq_true, if_false, push] at ok
        simp only [visit, dir, Bool.false_eq_true, if_false]
        rw [descend _ _ _ _ more]
        simp only [Bool.false_eq_true, if_false, Option.or_none]
        refine leftCase (ihl _ ok) ?_
        intro p mem
        exact keyOrder (continued root sharedHigh more (.inr mem)) small dir (hi p mem)
      · simp only [visit, dir, if_true, push] at ok
        simp only [visit, dir, if_true]
        rw [descend _ _ _ _ more]
        refine rightCase root (ihr _ ok) ?_
        intro p mem
        exact keyOrder (continued root sharedHigh more (.inl mem)).symm small (lo p mem) dir
    · have off := Nat.le_of_not_lt more
      rcases ok with ⟨eq,_,_⟩ | ⟨apart,rfl⟩
      · omega
      · have all := (stoppedAbove root apart off).2
        rw [visit, stop _ _ _ _ off]
        exact allApart root all

theorem duplicate (s : Sound floor t) (here : Coordinate) :
    lowLeaf q (visit q here t) = none ↔ ∃ p, contains p t ∧ p.key = q := by
  simp only [lowLeaf]
  split
  next h =>
    have eq : (visit q here t).found.key = q := by simpa [spent] using h
    exact iff_of_true rfl ⟨_, resultIn _ _ _, eq⟩
  next h =>
    refine ⟨by simp, ?_⟩
    rintro ⟨p,mem,rfl⟩
    exfalso
    exact h (by simp [spent, matching s mem])

theorem everyQuery (s : Sound floor t) (here : Coordinate) (range : q < 2^256) :
    Before t q (below q (visit q here t)) := by
  by_cases eq : (visit q here t).found.key = q
  · have depth := (walkBound s q here).2
    have mode : Mode q 256 (visit q here t).found false := .inl ⟨rfl, eq, rfl⟩
    have h := predecessor s here mode
    rw [fullPath _ (fun e mem => (depth e mem).2)] at h
    simpa [below, repeatWalk, spent, eq] using h
  · have apart := splitValid s range here eq
    simpa [below, repeatWalk, spent, eq, lowLeaf, fromSubtree] using
      predecessor s here (.inr ⟨apart, rfl⟩)

theorem positiveQuery (s : Sound floor t) (here : Coordinate)
    (zero : contains ⟨0,0⟩ t) (positive : 0 < q) (range : q < 2^256) :
    ∃ p, below q (visit q here t) = some p ∧ Before t q (some p) := by
  have h := everyQuery s here range
  cases found : below q (visit q here t) with
  | none =>
    rw [found] at h
    exact False.elim ((Nat.not_le.mpr positive) (h _ zero))
  | some low => exact ⟨low,rfl,found ▸ h⟩

theorem selected (s : Sound floor t) (here : Coordinate)
    (zero : contains ⟨0,0⟩ t) (positive : 0 < q) (range : q < 2^256)
    (missing : ∀ p, contains p t → p.key ≠ q) :
    let w := visit q here t
    let d := splitAt q w
    Apart q d w.found.key ∧
    ∃ p, lowLeaf q w = some (some p, focus w d) ∧
      below q w = some p ∧ Before t q (some p) := by
  have ne := missing _ (resultIn _ q here)
  obtain ⟨low, h, best⟩ := positiveQuery s here zero positive range
  refine ⟨splitValid s range here ne, low, ?_, h, best⟩
  simp [below, repeatWalk, spent, ne, lowLeaf] at h ⊢
  exact h

#print axioms leftCase
#print axioms rightCase
#print axioms allApart
#print axioms modeHigh
#print axioms predecessor
#print axioms duplicate
#print axioms everyQuery
#print axioms positiveQuery
#print axioms selected

end Ghost.Writes.Search
