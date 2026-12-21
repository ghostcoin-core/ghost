import BatchPlan

namespace Ghost.RootBatch
open Ghost.Opening

def records (key : Query) : Option (Option Nat) → List Edit
  | none => []
  | some n => [⟨key,n⟩]

def materialize (g : Query → Option (Option Nat)) (keys : List Query) :=
  keys.flatMap fun k => records k (g k)

theorem onList (q : Query) (g : Query → Option (Option Nat)) (keys : List Query) :
    lastFor q (materialize g keys) = if keys.any (matchesKey q) then g q else none := by
  induction keys with
  | nil => rfl
  | cons k tail ih =>
    rw [List.any_cons]
    change lastFor q (records k (g k) ++ materialize g tail) = _
    by_cases same : q = k
    · subst k
      cases val : g q <;> cases found : tail.any (matchesKey q) <;>
        simp [records,lastFor,ih,matches_iff,val,found]
    · cases g k <;> cases found : tail.any (matchesKey q) <;>
        simp [records,lastFor,ih,matches_iff,found,same]
      all_goals cases g q <;> rfl

def Finite (m : Positions) := ∃ keys : List Query, ∀ q, (m q).isSome = true → q ∈ keys

theorem enumerate {g : Query → Option (Option Nat)} {keys : List Query}
    (covers : ∀ q, (g q).isSome = true → q ∈ keys) :
    ∀ q, lastFor q (materialize g keys) = g q := by
  intro q
  rw [onList]
  cases val : g q with
  | none => simp
  | some v =>
    have mem : q ∈ keys := covers q (by simp [val])
    have hit : keys.any (matchesKey q) = true := List.any_eq_true.mpr ⟨q,mem,(matches_iff ..).mpr rfl⟩
    simp [hit]

def keysOf (bs : List Block) := bs.flatMap fun b =>
  (b.coinRoot.toList.map fun h => Query.mk .coinV2 h) ++
  (b.dataRoot.toList.map fun h => Query.mk .dataV2 h)

theorem finiteChain (bs : List Block) :
    ∀ q, (rebuild bs q).isSome = true → q ∈ keysOf bs := by
  intro q h
  obtain ⟨b,inBs,matchRoot⟩ := (inHistory q bs).mp h
  refine List.mem_flatMap.mpr ⟨b,inBs,?_⟩
  rcases q with ⟨k,r⟩
  cases k <;> simp only [Block.header] at matchRoot <;> simp [matchRoot]

theorem canClear {m : Positions} (fin : Finite m) : ∃ edits, Clears m edits := by
  obtain ⟨keys,all⟩ := fin
  let g : Query → Option (Option Nat) := fun q => if (m q).isSome then some none else none
  refine ⟨materialize g keys,enumerate ?_⟩
  intro q h
  apply all
  simpa [g] using h

theorem canRestore (bs : List Block) : ∃ edits, Replaces bs edits := by
  let g : Query → Option (Option Nat) := fun q => (Root.collect 0 (q.path bs)).map some
  refine ⟨materialize g (keysOf bs),enumerate ?_⟩
  intro q h
  apply finiteChain
  simpa [g,Root.lowest,rebuild] using h

theorem remainsFinite {m : Positions} (fin : Finite m) (xs : List Edit) :
    Finite (run m xs) := by
  obtain ⟨keys,old⟩ := fin
  refine ⟨keys ++ xs.map Edit.key,?_⟩
  intro q h
  apply List.mem_append.mpr
  by_cases present : q ∈ xs.map Edit.key
  · exact Or.inr present
  left
  apply old
  rwa [ignored m xs q (by
    intro e mem eq
    exact present (List.mem_map.mpr ⟨e,mem,eq.symm⟩))] at h

theorem noDelete (n : Nat) (bits : List Bool) : Root.removed none n bits = false := by
  induction bits generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [Root.removed,Root.removeAt,ih]

theorem canStage (f : Fork) : ∃ xs, Planned f (rebuild f.before) xs := by
  let keys := keysOf f.before ++ keysOf f.after
  refine ⟨materialize (plan f (rebuild f.before)) keys,enumerate ?_⟩
  intro q h
  apply List.mem_append.mpr
  cases before : rebuild f.before q with
  | some n => exact .inl (finiteChain _ q (by simp [before]))
  | none =>
    right
    apply finiteChain
    rw [← cellCorrect,before]
    simp only [plan,before,noDelete,command] at h ⊢
    cases added : Root.collect f.stem.length (q.path f.fresh) <;> simp_all

end Ghost.RootBatch

#print axioms Ghost.RootBatch.onList
#print axioms Ghost.RootBatch.enumerate
#print axioms Ghost.RootBatch.finiteChain
#print axioms Ghost.RootBatch.canClear
#print axioms Ghost.RootBatch.canRestore
#print axioms Ghost.RootBatch.remainsFinite
#print axioms Ghost.RootBatch.noDelete
#print axioms Ghost.RootBatch.canStage
