import CommitRead

namespace Ghost.PageCommit
open Ghost.SnapshotPages

-- Read operations end before a root is computed or any batch write is
-- attempted. A point operation denotes one optional database read (Has,
-- then Get on a hit). Pending records perform neither.
theorem lookupBound (s : LeafSource) (p : Pending) (is : List Nat) :
    balanced false (lookupLoop s p is).actions ∧
    (lookupLoop s p is).actions.length ≤ is.length := by
  induction is with
  | nil => simp [lookupLoop,balanced]
  | cons i is ih =>
    rw [lookupLoop]
    cases h : atSlot s p i <;> cases hp : p i <;>
      simp [pointActions,hp,balanced,ih.1] <;> omega

def Safe (head : Loaded) (active : Bool) (capacity : Nat) : Prop :=
  balanced active head.actions ∧ head.notes.length ≤ capacity ∧
    head.actions.length ≤ head.notes.length + 2

theorem scanBound (s : LeafSource) (is : List Nat) :
    Safe (load s is) true is.length := by
  induction is with
  | nil => simp [Safe,load,balanced]
  | cons i is ih =>
    obtain ⟨ledger,size,bound⟩ := ih
    rw [load]
    split <;> simp [Safe,balanced,advance,ledger] <;> omega

def active (p : Pending) (disk : Bool) (err : Option Nat) (is : List Nat) :=
  startScan (scanCount p is) disk && err.isNone

theorem acquiredBound (s : LeafSource) (p : Pending) (disk : Bool) (err : Option Nat) (is : List Nat) :
    Safe (acquire s p disk err is) (active p disk err is) (scanCount p is) := by
  by_cases start : startScan (scanCount p is) disk = true
  · cases err with
    | some e => simp [Safe,acquire,active,start,balanced]
    | none =>
      have bound := scanBound s (is.take (scanCount p is))
      simpa [acquire,active,start,List.length_take,Nat.min_eq_left (countBound p is)] using bound
  · simp [Safe,acquire,active,start,balanced]

theorem appendReleased (owned : Bool) (a b : List LeafAction)
    (before : balanced owned a) (after : balanced false b) : balanced owned (a ++ b) := by
  induction a generalizing owned with
  | nil => simp [balanced] at before; simp [before,after]
  | cons action rest ih =>
    cases action <;> simp only [balanced] at before <;>
      simp [balanced,before.1,ih _ before.2]

theorem resumeBound (s : LeafSource) (p : Pending) (is : List Nat)
    (head : Loaded) (owned : Bool) (safe : Safe head owned (scanCount p is)) :
    balanced owned (resume s p is head).actions ∧
    (resume s p is head).actions.length ≤ is.length + 2 := by
  obtain ⟨ledger,size,bound⟩ := safe
  have cap := countBound p is
  unfold resume
  cases head.failure with
  | some e => simp [ledger]; omega
  | none =>
    obtain ⟨rest,length⟩ := lookupBound s p (is.drop head.notes.length)
    rw [List.length_drop] at length
    constructor
    · exact appendReleased _ _ _ ledger rest
    · simp [retry]
      omega

theorem releaseOrder (s : LeafSource) (p : Pending) (disk : Bool) (err : Option Nat) (is : List Nat) :
    balanced (active p disk err is) (readPage s p disk err is).actions :=
  (resumeBound _ _ _ _ _ (acquiredBound _ _ _ _ _)).1

theorem releaseExactlyOnce (s : LeafSource) (p : Pending) (disk : Bool) (err : Option Nat) (is : List Nat) :
    (readPage s p disk err is).actions.count .release =
      if 8 ≤ scanCount p is ∧ disk = true ∧ err = none then 1 else 0 := by
  rw [oneRelease _ _ (releaseOrder _ _ _ _ _)]
  simp [active,eligible,scanRoute,and_assoc]

theorem boundedOperations (s : LeafSource) (p : Pending) (disk : Bool) (err : Option Nat) (last : Nat) :
    (readPage s p disk err (pageSlots last)).actions.length ≤ 4098 := by
  have bound := (resumeBound s p (pageSlots last) _ _ (acquiredBound s p disk err _)).2
  rw [show (pageSlots last).length = 4096 by simp [pageSlots,pageSize]] at bound
  exact bound

#print axioms lookupBound
#print axioms scanBound
#print axioms acquiredBound
#print axioms appendReleased
#print axioms resumeBound
#print axioms releaseOrder
#print axioms releaseExactlyOnce
#print axioms boundedOperations

end Ghost.PageCommit
