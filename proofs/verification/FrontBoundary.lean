import FrontStore

namespace Ghost.Opening.Frontier

variable {K : Hash} {tag : List Nat} {s out : Tree} {t after : Tape}
  {rows : List Row} {r : Row}

-- At the boundary chosen for a tree, either no appends remain or the
-- next accepted row will open a different tree, at a different height
-- from the last fill. This is about retained rows, not header availability.
def Boundary (u : Tree) (suffix : List Row) : Prop :=
  suffix = [] ∨ (u.count = capacity ∧ ∃ height v rest,
    u.accepts height v ∧ u.lastFilled ≠ height ∧
    suffix = ⟨⟨u.number+1,0⟩,v⟩ :: rest)

theorem lastInTree (h : Runs K tag s t rows out after) :
    ∃ prefixRows suffix u a, rows = prefixRows ++ suffix ∧
      Runs K tag s t prefixRows u a ∧ Runs K tag u a suffix out after ∧
      s.number = u.number ∧ Boundary u suffix := by
  induction h with
  | done s t => exact ⟨[],[],s,t,rfl,.done ..,.done ..,rfl,.inl rfl⟩
  | @more s t height v rest out after accepted tail ih =>
    by_cases full : s.count = capacity
    · obtain ⟨nextTree,different,_⟩ := rolled accepted full
      exact ⟨[],_,s,t,rfl,.done ..,.more accepted tail,rfl,
        .inr ⟨full,height,v,rest,accepted,different,by rw [nextTree]⟩⟩
    · obtain ⟨pre,suf,u,a,eq,early,late,num,limit⟩ := ih
      refine ⟨_::pre,suf,u,a,?_,.more accepted early,late,?_,limit⟩
      · rw [List.cons_append,eq]
      · change s.next.tree = _ at num
        rwa [Tree.next,if_neg full] at num

theorem locate (h : Runs K tag s t rows out after) (mem : r ∈ rows) :
    ∃ prefixRows suffix u a, rows = prefixRows ++ suffix ∧ r ∈ prefixRows ∧
      Runs K tag s t prefixRows u a ∧ Runs K tag u a suffix out after ∧
      r.place.tree = u.number ∧ Boundary u suffix := by
  induction h with
  | done => contradiction
  | @more s t height v rest out after accepted tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨pre,suf,u,a,eq,early,late,num,limit⟩ := lastInTree tail
      refine ⟨_::pre,suf,u,a,?_,List.mem_cons_self,.more accepted early,late,num,limit⟩
      rw [List.cons_append,eq]
    · obtain ⟨pre,suf,u,a,eq,here,early,late,num,limit⟩ := ih later
      refine ⟨_::pre,suf,u,a,?_,List.mem_cons_of_mem _ here,.more accepted early,late,num,limit⟩
      rw [List.cons_append,eq]

-- A deposit or change row retains its exact position and leaf. Use the
-- last root of its own tree, even if later blocks rolled to another tree.
theorem historicalPath (ok : Honest K tag s t) (h : Runs K tag s t rows out after)
    (mem : r ∈ rows) :
    ∃ pre suf u a, rows = pre ++ suf ∧ r ∈ pre ∧
      Runs K tag s t pre u a ∧ Runs K tag u a suf out after ∧
      r.place.tree = u.number ∧ r.place.position < u.count ∧ Boundary u suf ∧
      recorded after r.place = r.leaf ∧
      ∃ p : Path, Sized p nodeDepth ∧ p.pos nodeDepth = r.place.position ∧
        p.fold K tag r.leaf nodeDepth = u.head K tag := by
  obtain ⟨pre,suf,u,a,eq,here,early,late,num,limit⟩ := locate h mem
  have bound := (replayAdds early here).2.2.1
  rw [Location.global,Tree.size,capacity,num] at bound
  refine ⟨pre,suf,u,a,eq,here,early,late,num,by omega,limit,
    (replayAdds h mem).2.2.2,proof K tag (a u.number) r.place.position,
    shortProof _ _ _ _ _,finalLeaf ok early here num⟩

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.lastInTree
#print axioms Ghost.Opening.Frontier.locate
#print axioms Ghost.Opening.Frontier.historicalPath
