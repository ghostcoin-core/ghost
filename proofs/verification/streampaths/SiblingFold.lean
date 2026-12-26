import SiblingPush

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

structure Readout where
  root : Digest
  work : List Write

def climbPlan (K : Hash) (tag : List Nat) (f : Front) (first : Offsets) (q : Nat) :
    Nat → Nat → Nat → Node → Readout
  | 0, _, _, cur => ⟨cur.hash,[]⟩
  | h+1, l, n, cur =>
    let w : Write := if n % 2 = 1 then ⟨l,existing f first l,cur⟩
      else ⟨l,cur,⟨zero K tag l,q⟩⟩
    let next := climbPlan K tag f first q h (l+1) (n/2) (combine K tag l w.left w.right)
    {next with work := w :: next.work}

def finish (K : Hash) (tag : List Nat) (f : Front) (first : Offsets) (q h n : Nat) :=
  if n = 2^h then (⟨f.finalRoot,[]⟩ : Readout)
  else climbPlan K tag f first q h 0 n ⟨zero K tag 0,q⟩

variable {K : Hash} {tag : List Nat} {a path : Layer} {l h n p i q : Nat}
  {first : Offsets} {cur : Node} {f : Front}

theorem climbHash (K tag f first q h l n cur) :
    (climbPlan K tag f first q h l n cur).root = climb K tag f h l n cur.hash := by
  induction h generalizing l n cur with
  | zero => rfl
  | succ h ih =>
    simp only [climbPlan,climb,ih]
    split <;> rfl

theorem finishHash (K tag f first q h n) :
    (finish K tag f first q h n).root = root K tag f h n := by
  rw [finish,root]
  split
  · rfl
  · exact climbHash ..

theorem finishSpec (correct : Correct K tag h n f a) (first q) :
    (finish K tag f first q h n).root = levels K tag 0 a h 0 := by
  rw [finishHash,readRoot correct]

theorem climbRange (K tag f first q h l n cur) :
    ∀ w ∈ (climbPlan K tag f first q h l n cur).work, l ≤ w.level ∧ w.level < l+h := by
  induction h generalizing l n cur with
  | zero => simp [climbPlan]
  | succ h ih =>
    intro w m
    rw [climbPlan] at m
    rcases List.mem_cons.mp m with rfl | later
    · split <;> simp
    · have := ih _ _ _ _ later
      omega

theorem climbSafe (ok : Bounded first q) (limit : cur.first ≤ q)
    (bits : Ranks first q h l n cur.first) :
    Ordered q (climbPlan K tag f first q h l n cur).work := by
  induction h generalizing l n cur with
  | zero => simp [climbPlan,Ordered]
  | succ h ih =>
    simp only [climbPlan]
    split
    next odd =>
      intro w inside
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨cutsOrdered bits ok odd,limit⟩
      · refine ih (cur:=combine K tag l (existing f first l) cur) (ok l) ?_ w later
        intro j hj
        obtain ⟨p,pn,mark,_⟩ := bits j hj
        exact ⟨p/2,by omega,mark.2,shiftOdd odd (mark.1 odd)⟩
    next even =>
      intro w inside
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨limit,(Nat.le_refl _)⟩
      · refine ih (cur:=combine K tag l cur ⟨zero K tag l,q⟩) limit ?_ w later
        intro j hj
        obtain ⟨p,pn,mark,loc⟩ := bits j hj
        refine ⟨p/2,by omega,mark.2,?_⟩
        change cur.first ≤ j ↔ _
        omega

theorem climbPath (model : Represents K tag f h l n a) (pad : Padded K tag l (n+1) a)
    (inside : p ≤ n) (idx : i < q) (hash : cur.hash = a n)
    (mark : Marks first i h l n p) (whereAt : cur.first ≤ i ↔ n ≤ p)
    (known : Partial K tag path h l n p a) :
    Finished K tag (update i path (climbPlan K tag f first q h l n cur).work) h l p a := by
  induction h generalizing l n p a path cur with
  | zero => trivial
  | succ h ih =>
    rw [Represents] at model
    rw [Marks] at mark
    rw [Partial] at known
    have later : Padded K tag (l+1) (n/2+1) (pairs K tag l a) := by
      intro j hj
      rw [pairs,pad (2*j) (by omega),pad (2*j+1) (by omega),zero]
    let w : Write := if n % 2 = 1 then ⟨l,existing f first l,cur⟩
      else ⟨l,cur,⟨zero K tag l,q⟩⟩
    have below : w.level = l := by unfold w; split <;> rfl
    have newHash : (combine K tag l w.left w.right).hash = pairs K tag l a (n/2) := by
      unfold w
      split
      next odd =>
        simp only [combine,existing,pairs,hash,model.1 odd,
          show 2*(n/2) = n-1 by omega,show n-1+1 = n by omega]
      next even =>
        simp only [combine,pairs,hash,show 2*(n/2) = n by omega,pad (n+1) (Nat.le_refl _)]
    have loc : (combine K tag l w.left w.right).first ≤ i ↔ n/2 ≤ p/2 := by
      unfold w
      split
      next odd => exact shiftOdd odd (mark.1 odd)
      next even =>
        change cur.first ≤ i ↔ _
        omega
    change Finished K tag
      (update i (w.put i path)
        (climbPlan K tag f first q h (l+1) (n/2) (combine K tag l w.left w.right)).work)
      (h+1) l p a
    rw [Finished]
    constructor
    · rw [updateBelow _ _ _ _ (fun e m => (climbRange _ _ _ _ _ _ _ _ _ e m).1)]
      unfold w
      split
      next odd => exact writeOdd odd inside (model.1 odd) hash (mark.1 odd) whereAt known.1
      next even => exact writeEven even inside hash (pad (n+1) (Nat.le_refl _)).symm whereAt idx known.1
    · apply ih model.2 later (by omega) newHash mark.2 loc
      apply oldPartial known.2
      · intro j hj
        exact (writeElsewhere w _ _ (by omega)).symm
      · intro _ _
        rfl

theorem finishPath (correct : Correct K tag h n f a) (inside : p < n) (idx : i < q)
    (mark : Marks first i h 0 n p) (known : Partial K tag path h 0 n p a) :
    Finished K tag (update i path (finish K tag f first q h n).work) h 0 p a := by
  rw [finish]
  split
  next atEnd =>
    subst n
    exact filled known inside
  · exact climbPath correct.model (fun _ j => correct.padded _ (by omega))
      (by omega) idx (correct.padded _ (Nat.le_refl _)).symm mark (by change q ≤ i ↔ n ≤ p; omega) known

theorem siblingAt (done : Finished K tag path h l p a) {j} (bound : j < h) :
    path (l+j) = levels K tag l a j (adjacent (p/2^j)) := by
  induction h generalizing l p a j with
  | zero => omega
  | succ h ih =>
    cases j with
    | zero => simpa [levels] using done.1
    | succ j =>
      rw [compress,Nat.pow_succ',← Nat.div_div_eq_div_mul,show l+(j+1) = l+1+j by omega]
      exact ih done.2 (by omega)

-- The caller supplies the deterministic root observation for a frozen
-- path. This reference fold specifies the observation needed to reopen it.
def rebuild (K : Hash) (tag : List Nat) (path : Layer) :
    Nat → Nat → Nat → Digest → Digest
  | 0, _, _, leaf => leaf
  | h+1, l, p, leaf =>
    let up := if p % 2 = 1 then join K tag l (path l) leaf else join K tag l leaf (path l)
    rebuild K tag path h (l+1) (p/2) up

theorem finishedRoot (done : Finished K tag path h l p a) (inside : p < 2^h) :
    rebuild K tag path h l p (a p) = levels K tag l a h 0 := by
  induction h generalizing l p a with
  | zero => rw [show p = 0 by omega]; rfl
  | succ h ih =>
    rw [Nat.pow_succ] at inside
    rw [rebuild,compress,← ih done.2 (by omega)]
    simp only [pairs,done.1,adjacent]
    split
    · rw [show 2*(p/2)+1 = p by omega,show 2*(p/2) = p-1 by omega]
    · rw [show 2*(p/2) = p by omega]

end Ghost.StreamPaths

#print axioms Ghost.StreamPaths.climbHash
#print axioms Ghost.StreamPaths.finishHash
#print axioms Ghost.StreamPaths.finishSpec
#print axioms Ghost.StreamPaths.climbRange
#print axioms Ghost.StreamPaths.climbSafe
#print axioms Ghost.StreamPaths.climbPath
#print axioms Ghost.StreamPaths.finishPath
#print axioms Ghost.StreamPaths.siblingAt
#print axioms Ghost.StreamPaths.finishedRoot
