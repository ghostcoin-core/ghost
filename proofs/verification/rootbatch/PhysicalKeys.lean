import Branch

namespace Ghost.RootBatch
open Ghost.Opening

/-- A query is a tree kind and all 32 bytes of the root. Equal
    bytes in two different kinds retain independent first heights. -/
def matchesKey (q k : Query) : Bool :=
  decide (q.kind = k.kind ∧ ∀ i, q.root i = k.root i)

theorem matches_iff (q k : Query) : matchesKey q k = true ↔ q = k := by
  cases q
  cases k
  simp [matchesKey,funext_iff]

structure Edit where
  key : Query
  height : Option Nat

def put (before : Positions) (e : Edit) : Positions :=
  fun q => if matchesKey q e.key then e.height else before q

def run (before : Positions) (writes : List Edit) : Positions := writes.foldl put before

/-- No edit, a deletion, or a write. The last edit for a key
    determines the value independently of edits on other keys. -/
def lastFor (q : Query) : List Edit → Option (Option Nat)
  | [] => none
  | e :: tail =>
    match lastFor q tail with
    | some v => some v
    | none => if matchesKey q e.key then some e.height else none

theorem changeAt (m : Positions) (e : Edit) : put m e e.key = e.height := by
  simp [put,matches_iff]

theorem otherKey (m : Positions) (e : Edit) (q : Query) (diff : q ≠ e.key) :
    put m e q = m q := by
  simp [put,matches_iff,diff]

theorem otherKind (m : Positions) (e : Edit) (q : Query) (diff : q.kind ≠ e.key.kind) :
    put m e q = m q := otherKey m e q (by intro eq; exact diff (congrArg Query.kind eq))

theorem runAppend (m : Positions) (xs ys : List Edit) :
    run m (xs ++ ys) = run (run m xs) ys := by
  simp [run,List.foldl_append]

theorem endValue (m : Positions) (writes : List Edit) (q : Query) :
    run m writes q = (lastFor q writes).getD (m q) := by
  induction writes generalizing m with
  | nil => rfl
  | cons e tail ih =>
    change run (put m e) tail q = _
    rw [ih,lastFor]
    cases lastFor q tail <;> cases same : matchesKey q e.key <;>
      simp [put,same]

theorem disjoint (m : Positions) (a b : Edit) (diff : a.key ≠ b.key) :
    put (put m a) b = put (put m b) a := by
  funext q
  by_cases eq : q = a.key
  · subst q
    rw [otherKey _ _ _ diff,changeAt,changeAt]
  · rw [otherKey _ _ _ eq]
    by_cases next : q = b.key
    · subst q
      rw [changeAt,changeAt]
    · rw [otherKey _ _ _ next,otherKey _ _ _ next,otherKey _ _ _ eq]

theorem overwrite (m : Positions) (k : Query) (a b : Option Nat) :
    put (put m ⟨k,a⟩) ⟨k,b⟩ = put m ⟨k,b⟩ := by
  funext q
  simp [put]
  split <;> rfl

theorem ignored (m : Positions) (writes : List Edit) (q : Query)
    (missing : ∀ e ∈ writes, q ≠ e.key) : run m writes q = m q := by
  induction writes generalizing m with
  | nil => rfl
  | cons e tail ih =>
    change run (put m e) tail q = _
    rw [ih (put m e) (fun w hw => missing w (List.mem_cons_of_mem _ hw)),
      otherKey _ _ _ (missing e List.mem_cons_self)]

end Ghost.RootBatch

#print axioms Ghost.RootBatch.matches_iff
#print axioms Ghost.RootBatch.changeAt
#print axioms Ghost.RootBatch.otherKey
#print axioms Ghost.RootBatch.otherKind
#print axioms Ghost.RootBatch.runAppend
#print axioms Ghost.RootBatch.endValue
#print axioms Ghost.RootBatch.disjoint
#print axioms Ghost.RootBatch.overwrite
#print axioms Ghost.RootBatch.ignored
