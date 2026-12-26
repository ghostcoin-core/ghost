import SlotTables

namespace Ghost.Writes.IndexSlots

-- The path starts at length zero. Record when the initial local slice
-- must grow. The actual allocation policy after that point is immaterial.
structure Trail (α : Type) where
  steps : List α := []
  grew : Bool := false

variable {α : Type}

def push (p : Trail α) (x : α) : Trail α :=
  ⟨p.steps ++ [x], p.grew || decide (scratch ≤ p.steps.length)⟩

theorem trailSize : scratch = 16 := by decide

theorem pathAppend (p : Trail α) (xs : List α) :
    (xs.foldl push p).steps = p.steps ++ xs := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih => simp [ih, push]

theorem pathGrowth (p : Trail α) (xs : List α)
    (ok : p.grew = decide (scratch < p.steps.length)) :
    (xs.foldl push p).grew = decide (scratch < p.steps.length + xs.length) := by
  induction xs generalizing p with
  | nil => simpa using ok
  | cons x xs ih =>
    have next : (push p x).grew = decide (scratch < (push p x).steps.length) := by
      by_cases h : scratch < p.steps.length
      · have le := Nat.le_of_lt h
        simp [push, ok, h, le, Nat.lt_succ_iff]
      · simp [push, ok, h, Nat.lt_succ_iff]
    rw [List.foldl_cons, ih _ next]
    simp [push]
    omega

theorem samePath (xs : List α) :
    let p := xs.foldl push {}
    p.steps = xs ∧ (p.grew = true ↔ 16 < xs.length) := by
  have h := pathGrowth ({} : Trail α) xs rfl
  simp [pathAppend, h, trailSize]

-- The guard in both crit-bit walks checks the path length before adding
-- another step. All reads and prefix slices see the original list.
theorem walkChecks (xs : List α) (k : Nat) :
    let path := (xs.foldl push {}).steps
    (path.length = 256 ↔ xs.length = 256) ∧ path[k]? = xs[k]? ∧ path.take k = xs.take k := by
  simp [pathAppend]

abbrev Store := Nat → Nat
abbrev Write := Nat × Nat

structure Pending where
  order : List Nat := []
  words : Nat → Option Nat := fun _ => none

def place (p : Pending) (e : Write) : Pending :=
  let order := if (p.words e.1).isSome then p.order else p.order ++ [e.1]
  ⟨order, fun k => if k = e.1 then some e.2 else p.words k⟩

-- A nil map has no entries. On the first write the implementation
-- reserves space for the full path and starts with an empty order.
def pending (p : Option Pending) : Pending := p.getD {}

def stage (p : Option Pending) (e : Write) : Option Pending := some (place (pending p) e)

def lookup (db : Store) (p : Option Pending) (k : Nat) : Nat :=
  ((pending p).words k).getD (db k)

def flush (p : Pending) : List Write :=
  p.order.map fun k => (k, (p.words k).getD 0)

theorem nilReads (db : Store) (k : Nat) : lookup db none k = db k := rfl

theorem sameRead (db : Store) (p : Pending) (e : Write) (k : Nat) :
    lookup db (stage (some p) e) k = if k = e.1 then e.2 else lookup db (some p) k := by
  by_cases equal : k = e.1 <;> simp [stage, pending, lookup, place, equal]

theorem firstStage (e : Write) :
    (pending (stage none e)).order = [e.1] ∧
      (pending (stage none e)).words e.1 = some e.2 := by
  simp [stage, pending, place]

theorem overwrite (p : Pending) (k old value : Nat) (known : p.words k = some old) :
    (place p (k, value)).order = p.order ∧ (place p (k, value)).words k = some value := by
  simp [place, known]

theorem samePending (p : Option Pending) (edits : List Write) :
    pending (edits.foldl stage p) = edits.foldl place (pending p) := by
  induction edits generalizing p with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rfl

theorem fits (p : Pending) (xs : List Write) :
    (xs.foldl place p).order.length ≤ p.order.length + xs.length := by
  induction xs generalizing p with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, List.length_cons]
    have bound : (place p e).order.length ≤ p.order.length + 1 := by
      simp only [place]
      split <;> simp
    have h := ih (place p e)
    omega

theorem noMissing (p : Pending) (xs : List Write)
    (defined : ∀ k ∈ p.order, ∃ w, p.words k = some w) :
    let out := xs.foldl place p
    ∀ k ∈ out.order, ∃ w, out.words k = some w := by
  induction xs generalizing p with
  | nil => exact defined
  | cons e es ih =>
    apply ih (place p e)
    intro k mem
    by_cases same : k = e.1
    · exact ⟨e.2, by simp [place, same]⟩
    · have old : k ∈ p.order := by
        simp only [place] at mem
        split at mem
        · exact mem
        · simpa [same] using mem
      obtain ⟨w,h⟩ := defined k old
      exact ⟨w, by simp [place, same, h]⟩

theorem orderOnce (p : Pending) (xs : List Write)
    (defined : ∀ k ∈ p.order, ∃ w, p.words k = some w) (unique : p.order.Nodup) :
    (xs.foldl place p).order.Nodup := by
  induction xs generalizing p with
  | nil => exact unique
  | cons e es ih =>
    apply ih (place p e) (noMissing p [e] defined)
    simp only [place]
    split
    · exact unique
    · rename_i absent
      have fresh : e.1 ∉ p.order := by
        intro mem
        obtain ⟨w,h⟩ := defined e.1 mem
        simp [h] at absent
      simp [List.nodup_append, unique]
      rintro a mem same
      exact fresh (same ▸ mem)

-- Any finite index routine can branch on the value of a read. A terminal
-- result carries either a commit or a discard and an arbitrary return value.
inductive Routine (β : Type) where
  | stop (submit : Bool) (answer : β)
  | read (key : Coordinate) (next : Nat → Routine β)
  | write (key : Coordinate) (value : Nat) (next : Routine β)

inductive Access where
  | read (key value : Nat)
  | plan (key value : Nat)
  deriving DecidableEq

structure Observation (β : Type) where
  trace : List Access
  writes : List Write
  result : β

def prepend (a : Access) (r : Observation α) := {r with trace := a :: r.trace}

def execute (addr : Address) (db : Store) (p : Option Pending) : Routine α → Observation α
  | .stop commit result => ⟨[], if commit then flush (pending p) else [], result⟩
  | .read q f =>
    let v := lookup db p (addr q)
    prepend (.read (addr q) v) (execute addr db p (f v))
  | .write q v next =>
    prepend (.plan (addr q) v) (execute addr db (stage p (addr q, v)) next)

theorem sameRoutine (addr : Address) (db : Store) (p p' : Option Pending)
    (equal : pending p = pending p') (action : Routine α) :
    execute addr db p action = execute addr db p' action := by
  induction action generalizing p p' with
  | stop => simp [execute, equal]
  | read q f ih =>
    have read : lookup db p (addr q) = lookup db p' (addr q) := by simp [lookup, equal]
    rw [execute, execute, read, ih _ _ _ equal]
  | write q v next ih =>
    rw [execute, execute, ih _ (stage p' (addr q, v)) (by simp [stage, equal])]

theorem allAccesses (derive : Derive) (tag : List Nat) (db : Store) (action : Routine α) :
    execute (optimized derive tag) db none action =
      execute (direct derive tag) db (some {}) action := by
  rw [sameAddress]
  exact sameRoutine _ _ none (some {}) rfl _

#print axioms trailSize
#print axioms pathAppend
#print axioms pathGrowth
#print axioms samePath
#print axioms walkChecks
#print axioms nilReads
#print axioms sameRead
#print axioms firstStage
#print axioms overwrite
#print axioms samePending
#print axioms fits
#print axioms noMissing
#print axioms orderOnce
#print axioms sameRoutine
#print axioms allAccesses

end Ghost.Writes.IndexSlots
