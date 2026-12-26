import TailGroup

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

-- Only the four known kinds can pass prepare. Function update models
-- the Go array entry for that kind and leaves every other kind intact.
abbrev Working := Nat → View

def update (w : Working) (k : Nat) (v : View) : Working :=
  fun i => if i = k then v else w i

theorem restoreUpdate (w : Working) (k : Nat) : update w k (w k) = w := by
  funext i
  by_cases h : i = k <;> simp [update,h]

theorem lastUpdate (w : Working) (k : Nat) (a b : View) :
    update (update w k a) k b = update w k b := by
  funext i
  by_cases h : i = k <;> simp [update,h]

theorem unchangedKind (w : Working) (k j : Nat) (v : View) (other : j ≠ k) :
    update w k v j = w j := by simp [update,other]

theorem splitSingle (c : Context) (v : View) (s : Slot) (ss : List Slot) :
    singleKind c v (s::ss) =
      match singleKind c v [s] with
      | .error err => .error err
      | .ok next => singleKind c next ss := by
  rw [singleKind,singleKind]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

def original (c : Context) (w : Working) : List Slot → Answer Working
  | [] => .ok w
  | s::ss =>
    match singleKind c (w s.kind) [s] with
    | .error err => .error err
    | .ok next => original c (update w s.kind next) ss

theorem uniform (c : Context) (w : Working) (k : Nat) (xs ys : List Slot)
    (same : ∀ x ∈ xs, x.kind = k) :
    original c w (xs ++ ys) =
      match singleKind c (w k) xs with
      | .error err => .error err
      | .ok next => original c (update w k next) ys := by
  induction xs generalizing w with
  | nil => simp [singleKind,restoreUpdate]
  | cons x xs ih =>
    have head := same x (by simp)
    have tail : ∀ y ∈ xs, y.kind = k := fun y h => same y (by simp [h])
    rw [List.cons_append,original,head,splitSingle c (w k) x xs]
    cases h : singleKind c (w k) [x] with
    | error e => rfl
    | ok next =>
      have step := ih (update w k next) tail
      have hit : update w k next k = next := by simp [update]
      simpa only [hit,lastUpdate] using step

theorem oneKind (s : Slot) (j n : Nat) :
    ∀ x ∈ series s j n, x.kind = s.kind := by
  induction n generalizing j with
  | zero => simp [series]
  | succ n ih =>
    intro x member
    rw [series,List.mem_cons] at member
    rcases member with head | rest
    · rw [head]; rfl
    · exact ih _ x rest

theorem splitOriginal (c : Context) (w : Working) (s : Slot) (ss : List Slot) :
    original c w (s::ss) =
      match singleKind c (w s.kind) ((s::ss).take (runSize s ss)) with
      | .error err => .error err
      | .ok next => original c (update w s.kind next) ((s::ss).drop (runSize s ss)) := by
  have split := uniform c w s.kind ((s::ss).take (runSize s ss)) ((s::ss).drop (runSize s ss))
    (by rw [runPrefix]; exact oneKind _ _ _)
  rw [List.take_append_drop] at split
  exact split

def grouped (c : Context) (w : Working) (slots : List Slot) : Answer Working :=
  match slots with
  | [] => .ok w
  | s::ss =>
    match group c (w s.kind) s ss with
    | .error err => .error err
    | .ok next => grouped c (update w s.kind next) ((s::ss).drop (runSize s ss))
termination_by slots.length
decreasing_by exact shorter s ss

def Stable (c : Context) (slots : List Slot) :=
  ∀ s ss, (s::ss).IsSuffix slots → Agrees c s ss

theorem stableDrop (c : Context) (slots : List Slot) (size : Nat) (ok : Stable c slots) :
    Stable c (slots.drop size) :=
  fun s ss h => ok s ss (h.trans (List.drop_suffix _ _))

-- Equality of the full local result, including the first failure,
-- per-kind order, tags, count, index and frontier. No sortedness or
-- well-formedness is required of the supplied list of slots.
theorem sameBlock (c : Context) (w : Working) (slots : List Slot)
    (aligned : c.capacity % pageWidth = 0) (stable : Stable c slots) :
    grouped c w slots = original c w slots := by
  cases slots with
  | nil => rw [grouped,original]
  | cons s ss =>
    rw [grouped,sameGroup c _ s ss aligned (stable _ _ (List.suffix_refl _)),splitOriginal]
    cases singleKind c (w s.kind) ((s::ss).take (runSize s ss)) with
    | error e => rfl
    | ok next =>
      exact sameBlock c (update w s.kind next) _ aligned (stableDrop c _ _ stable)
termination_by slots.length
decreasing_by subst slots; exact shorter s ss

theorem wrappedBlock (c : Context) (w : Working) (slots : List Slot)
    (aligned : c.capacity % pageWidth = 0) (other : c.disk = false) :
    grouped c w slots = original c w slots := by
  apply sameBlock c w slots aligned
  intro s ss _
  simp [Agrees,useScan,other]

#print axioms restoreUpdate
#print axioms lastUpdate
#print axioms unchangedKind
#print axioms splitSingle
#print axioms uniform
#print axioms oneKind
#print axioms splitOriginal
#print axioms stableDrop
#print axioms sameBlock
#print axioms wrappedBlock

end Ghost.TailRead
