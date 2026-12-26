import HeadMarkers

namespace Ghost.HeadPublication

-- The view maps an absent key to the empty slice. A present empty
-- transaction height and a missing transaction height both read as nil.
abbrev Disk := Bytes → Bytes

inductive Edit where
  | marker (e : Entry)
  | rootRow (kind hash : Nat) (value : Bytes)

def editKey : Edit → Bytes
  | .marker e => wire e.key
  | .rootRow kind h _ => rootPrefix ++ [kind] ++ fixed 32 h

def editValue : Edit → Bytes
  | .marker e => e.value
  | .rootRow _ _ value => value

def alter (s : Disk) (edit : Edit) : Disk := fun k =>
  if k = editKey edit then editValue edit else s k

def view (s : Disk) : Store := fun k => s (wire k)

def markers (ops : List Edit) : List Entry :=
  ops.filterMap fun edit => match edit with
    | .marker e => some e
    | .rootRow .. => none

theorem physicalPut (s : Disk) (e : Entry) (k : Key)
    (valid : inRange e.key) (bound : inRange k) :
    view (alter s (.marker e)) k = put (view s) e k := by
  by_cases h : k = e.key
  · simp [view, alter, editKey, editValue, put, h]
  · have diff : wire k ≠ wire e.key := fun eq => h (wireUnique k e.key bound valid eq)
    simp [view, alter, editKey, put, diff, h]

theorem rootFrame (s : Disk) (k : Key) (kind h : Nat) (v : Bytes) :
    view (alter s (.rootRow kind h v)) k = view s k := by
  unfold view alter
  exact if_neg (show wire k ≠ editKey (.rootRow kind h v) from distinctRootRows k kind h)

-- The physical writes may include any number of root-height modifications,
-- in any order, even a partial root update followed by invalidation.
theorem physicalFold (s : Disk) (d : Store) (k : Key) (ops : List Edit)
    (same : view s k = d k) (bound : inRange k)
    (valid : ∀ e ∈ markers ops, inRange e.key) :
    view (ops.foldl alter s) k = install d (markers ops) k := by
  induction ops generalizing s d with
  | nil => exact same
  | cons op ops ih =>
    cases op with
    | marker e =>
      have next : view (alter s (.marker e)) k = put d e k := by
        rw [physicalPut s e k (valid e (by simp [markers])) bound]
        simp [put, same]
      exact ih _ _ next (fun f h => valid f (List.mem_cons_of_mem _ h))
    | rootRow kind h v =>
      exact ih _ _ ((rootFrame s k kind h v).trans same) valid

-- The backend must expose the sequential result on the relevant addresses.
-- The condition concerns reads after acknowledgement. Crash recovery is separate.
def VisibleBytes (s next : Disk) (ops : List Edit) : Prop :=
  ∀ op ∈ ops, next (editKey op) = ops.foldl alter s (editKey op)

theorem physicalVisibility (s next : Disk) (ops : List Edit) (b : Block) (i : Index)
    (valid : Valid b) (order : markers ops = pending b i) (seen : VisibleBytes s next ops) :
    Visible (view s) (view next) b i := by
  intro k hk
  obtain ⟨e, member, rfl⟩ := List.mem_map.mp hk
  have op : Edit.marker e ∈ ops := by
    rw [← order] at member
    obtain ⟨action, inOps, matchOp⟩ := List.mem_filterMap.mp member
    cases action with
    | marker a =>
      change some a = some e at matchOp
      exact Option.some.inj matchOp ▸ inOps
    | rootRow => contradiction
  have proof := physicalFold s (view s) e.key ops rfl (keysBounded b valid i e member)
    (fun a ha => keysBounded b valid i a (order ▸ ha))
  rw [order] at proof
  exact (seen _ op).trans proof

#print axioms physicalPut
#print axioms rootFrame
#print axioms physicalFold
#print axioms physicalVisibility

end Ghost.HeadPublication
