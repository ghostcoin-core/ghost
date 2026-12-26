import SiblingJoin

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

structure Plan where
  front : Front
  first : Offsets
  work : List Write

def existing (f : Front) (first : Offsets) (l : Nat) : Node := ⟨f.slots l, first l⟩

-- Shifting the remaining count consumes exactly the trailing occupied
-- slots. Preserve the high slot separately as in the shared front model.
def carry (K : Hash) (tag : List Nat) (f : Front) (first : Offsets) :
    Nat → Nat → Nat → Node → Plan
  | 0, l, _, cur => ⟨{f with finalRoot := cur.hash}, store first l cur.first, []⟩
  | h+1, l, n, cur =>
    if n % 2 = 0 then ⟨{f with slots := patch f.slots l cur.hash}, store first l cur.first, []⟩
    else
      let left := existing f first l
      let next := carry K tag f first h (l+1) (n/2) (combine K tag l left cur)
      { next with work := ⟨l,left,cur⟩ :: next.work }

variable {K : Hash} {tag : List Nat} {a path : Layer} {l h n p i q : Nat}
  {first : Offsets} {cur : Node} {f : Front}

theorem carryHash (K tag f first h l n cur) :
    (carry K tag f first h l n cur).front = Frontier.append K tag f h l n cur.hash := by
  induction h generalizing l n cur with
  | zero => rfl
  | succ h ih =>
    rw [carry,Frontier.append]
    split
    · rfl
    · exact ih _ _ _

theorem carryLength (K tag f first h l n cur) :
    (carry K tag f first h l n cur).work.length = carries h n := by
  induction h generalizing l n cur with
  | zero => rfl
  | succ h ih =>
    rw [carry,carries]
    split <;> simp [ih]

theorem carryRange (K tag f first h l n cur) :
    ∀ w ∈ (carry K tag f first h l n cur).work, l ≤ w.level ∧ w.level < l+h := by
  induction h generalizing l n cur with
  | zero => simp [carry]
  | succ h ih =>
    rw [carry]
    split
    · simp
    · intro w m
      rcases List.mem_cons.mp m with rfl | later
      · simp
      · have := ih _ _ _ _ later
        omega

theorem storeBound (ok : Bounded first q) (l) {x} (endAt : x ≤ q) :
    Bounded (store first l x) q := by
  intro j
  rw [store]
  split
  · exact endAt
  · exact ok _

-- Each retained rank corresponds to a leaf position in the low-to-high
-- walk. For the right child, that position is at or beyond the boundary.
def Ranks (first : Offsets) (q h l n start : Nat) :=
  ∀ i < q, ∃ p, p ≤ n ∧ Marks first i h l n p ∧ (start ≤ i ↔ n ≤ p)

theorem cutsOrdered (bits : Ranks first q (h+1) l n cur.first)
    (ok : Bounded first q) (odd : n % 2 = 1) : first l ≤ cur.first := by
  by_cases atEnd : q ≤ cur.first
  · exact Nat.le_trans (ok _) atEnd
  obtain ⟨p,_,marks,loc⟩ := bits cur.first (by omega)
  exact (marks.1 odd).mpr (by omega)

theorem shiftOdd {p} (odd : n % 2 = 1) (axis : first l ≤ i ↔ n-1 ≤ p) :
    first l ≤ i ↔ n/2 ≤ p/2 := by omega

theorem carrySafe (ok : Bounded first q) (limit : cur.first ≤ q)
    (bits : Ranks first q h l n cur.first) :
    Ordered q (carry K tag f first h l n cur).work ∧
    Bounded (carry K tag f first h l n cur).first q := by
  induction h generalizing l n cur with
  | zero => exact ⟨by simp [carry,Ordered],storeBound ok _ limit⟩
  | succ h ih =>
    rw [carry]
    split
    · exact ⟨by simp [Ordered],storeBound ok _ limit⟩
    next bit =>
      have odd : n % 2 = 1 := by omega
      have next := ih (l:=l+1) (n:=n/2) (cur:=combine K tag l (existing f first l) cur) (ok l) (by
        intro j hj
        obtain ⟨p,pn,mark,_⟩ := bits j hj
        exact ⟨p/2,by omega,mark.2,shiftOdd odd (mark.1 odd)⟩)
      refine ⟨?_,next.2⟩
      intro w inside
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨cutsOrdered bits ok odd,limit⟩
      · exact next.1 w later

theorem carryMarks (mark : Marks first i h l n p) (whereAt : cur.first ≤ i ↔ n ≤ p) :
    Marks (carry K tag f first h l n cur).first i h l (n+1) p := by
  induction h generalizing l n p cur with
  | zero =>
    intro endAt
    simp only [carry,store,ite_true,whereAt]
    omega
  | succ h ih =>
    rw [Marks] at mark
    rw [carry]
    split
    next even =>
      rw [Marks]
      constructor
      · intro _
        simp only [store,ite_true,Nat.add_sub_cancel,whereAt]
      · rw [show (n+1)/2 = n/2 by omega]
        exact oldMarks mark.2 (by intro j hj; simp [store,show j ≠ l by omega])
    next bit =>
      rw [Marks,show (n+1)/2 = n/2+1 by omega]
      exact ⟨fun e => by omega, ih mark.2 (shiftOdd (by omega) (mark.1 (by omega)))⟩

theorem carryPartial (model : Represents K tag f h l n a) (inside : p ≤ n)
    (mark : Marks first i h l n p) (whereAt : cur.first ≤ i ↔ n ≤ p)
    (known : Partial K tag path h l n p a) :
    Partial K tag (update i path (carry K tag f first h l n cur).work)
      h l (n+1) p (patch a n cur.hash) := by
  induction h generalizing l n p a path cur with
  | zero => trivial
  | succ h ih =>
    rw [Partial] at known
    rw [Marks] at mark
    rw [Represents] at model
    rw [carry]
    split
    next even =>
      rw [Partial,show (n+1)/2 = n/2 by omega]
      constructor
      · intro past
        have near := adjacentBefore past
        simp only [update,patch,if_neg (show adjacent p ≠ n by omega)]
        exact known.1 past
      · refine oldPartial known.2 (fun _ _ => rfl) ?_
        intro j hj
        simp only [pairs,patch,if_neg (show 2*j ≠ n by omega),if_neg (show 2*j+1 ≠ n by omega)]
    next bit =>
      have odd : n % 2 = 1 := by omega
      let left := existing f first l
      let w : Write := ⟨l,left,cur⟩
      let up := combine K tag l left cur
      change Partial K tag (update i (w.put i path) (carry K tag f first h (l+1) (n/2) up).work)
        (h+1) l (n+1) p (patch a n cur.hash)
      rw [Partial]
      constructor
      · intro _
        rw [updateBelow _ _ _ _ (fun e m => (carryRange _ _ _ _ _ _ _ _ e m).1)]
        refine writeOdd odd inside ?_ ?_ (mark.1 odd) whereAt ?_
        · simp [left,existing,patch,model.1 odd,show n-1 ≠ n by omega]
        · simp [patch]
        · intro past
          rw [known.1 past,patch,if_neg (Nat.ne_of_lt (adjacentBefore past))]
      · rw [mergePatch _ _ _ _ _ _ odd,show (n+1)/2 = n/2+1 by omega,← model.1 odd]
        apply ih model.2 (show p/2 ≤ n/2 by omega) mark.2 (shiftOdd odd (mark.1 odd))
        apply oldPartial known.2
        · intro j hj
          exact (writeElsewhere w _ _ (show j ≠ l by omega)).symm
        · intro _ _
          rfl

end Ghost.StreamPaths

#print axioms Ghost.StreamPaths.carryHash
#print axioms Ghost.StreamPaths.carryLength
#print axioms Ghost.StreamPaths.carryRange
#print axioms Ghost.StreamPaths.storeBound
#print axioms Ghost.StreamPaths.cutsOrdered
#print axioms Ghost.StreamPaths.shiftOdd
#print axioms Ghost.StreamPaths.carrySafe
#print axioms Ghost.StreamPaths.carryMarks
#print axioms Ghost.StreamPaths.carryPartial
