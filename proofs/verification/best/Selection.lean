import CommonBranch

namespace Ghost.Best

def score (s : Store) (a : Path) := s.work (a.getLast?.getD s.pin)

inductive Change where
  | side
  | append
  | replace (removed added : Nat)
  deriving DecidableEq

structure Outcome where
  active : Path
  change : Change
  reads : Nat

-- Only for a new, accepted child x of the route b. The direct
-- extension path does not walk through the old chain.
def admit (s : Store) (a b : Path) (x : Id) : Outcome :=
  if s.work x ≤ score s a then ⟨a,.side,0⟩
  else if a.getLast? = some (s.parent x) then ⟨a++[x],.append,0⟩
  else
    let c := replacement s a (b++[x])
    let removed := height s a - (s.start + (c.keep-1))
    ⟨a.take (a.length-removed) ++ c.newest.reverse,
      .replace removed c.newest.length,c.reads⟩

structure Child (s : Store) (b : Path) (x : Id) : Prop where
  branch : Linked s b
  parent : b.getLast? = some (s.parent x)
  number : s.number x = height s b + 1
  heavier : score s b < s.work x

variable {s : Store} {a b : Path} {x : Id}

theorem connected (next : Child s b x) : Linked s (b++[x]) :=
  linkedChild next.branch next.parent next.number

theorem scoreChild (s : Store) (b : Path) (x : Id) : score s (b++[x]) = s.work x := by
  rw [score,List.getLast?_append]
  rfl

theorem stays (h : s.work x ≤ score s a) (b : Path) :
    (admit s a b x).active = a ∧ (admit s a b x).change = .side ∧
    (admit s a b x).reads = 0 := by simp [admit,h]

theorem extendsTip (next : Child s b x) :
    (admit s b b x).active = b++[x] ∧ (admit s b b x).change = .append ∧
    (admit s b b x).reads = 0 := by
  simp [admit,Nat.not_le.mpr next.heavier,next.parent]

theorem reorganises (left : Linked s a) (next : Child s b x)
    (wins : score s a < s.work x) (side : a.getLast? ≠ some (s.parent x)) :
    let result := admit s a b x
    let cut := replacement s a (b++[x])
    result.active = b++[x] ∧
    result.change = .replace (a.length-cut.keep) ((b++[x]).length-cut.keep) ∧
    result.reads = (b++[x]).length-cut.keep+1 := by
  have right := connected next
  obtain ⟨minus,_,index⟩ := distances left right
  obtain ⟨_,_,reads,len⟩ := exactCut left right
  simp only [admit,if_neg (Nat.not_le.mpr wins),if_neg side]
  rw [index,minus]
  exact ⟨copiedWinner left right,by rw [len],reads⟩

theorem winner (left : Linked s a) (next : Child s b x) :
    (admit s a b x).active =
      if score s a < s.work x then b++[x] else a := by
  split
  · rename_i wins
    by_cases side : a.getLast? = some (s.parent x)
    · have eq := sameLast left next.branch (side.trans next.parent.symm)
      subst a
      exact (extendsTip next).1
    · exact (reorganises left next wins side).1
  · exact (stays (by omega : s.work x ≤ score s a) b).1

theorem complete (left : Linked s a) (next : Child s b x) :
    Linked s (admit s a b x).active ∧
    score s (admit s a b x).active = max (score s a) (s.work x) := by
  rw [winner left next]
  split
  · exact ⟨connected next,by rw [scoreChild]; omega⟩
  · exact ⟨left,by omega⟩

end Ghost.Best

#print axioms Ghost.Best.connected
#print axioms Ghost.Best.scoreChild
#print axioms Ghost.Best.stays
#print axioms Ghost.Best.extendsTip
#print axioms Ghost.Best.reorganises
#print axioms Ghost.Best.winner
#print axioms Ghost.Best.complete
