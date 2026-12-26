import RoundEmit

namespace Ghost.RecoveryRoundtrip

open StateCopy

def label (owner : Nat) (edit : Key × Stored) : Option Nat :=
  match edit.1 with
  | .account _ => none
  | .slot a k => if a = owner then some k else none

def labels (b : Base) (p : Point) := p.edits.filterMap (label b.owner)
-- A structurally recursive representative of the writer's sorted
-- distinct slot keys. This also reduces directly in the kernel.
def insertKey (k : Nat) : List Nat → List Nat
  | [] => [k]
  | j :: js =>
    if k < j then k :: j :: js
    else if k = j then j :: js else j :: insertKey k js

def sortedKeys : List Nat → List Nat
  | [] => []
  | k :: ks => insertKey k (sortedKeys ks)

def keys (b : Base) (p : Point) := sortedKeys (labels b p)

def visits (b : Base) (p : Point) : Orders :=
  let owner := [b.owner]
  let slots := (⟨owner,fun _ => keys b p⟩ : Traversal)
  ⟨owner,slots,owner,slots⟩

def duplicate (b : Base) (p : Point) : Point :=
  {p with fields := copyFields p.fields (visits b p)}

variable {b : Base} {p : Point}

theorem labelPresent (a k : Nat) (edits : Edits) :
    k ∈ edits.filterMap (label a) ↔ (newest (.slot a k) edits).isSome = true := by
  induction edits with
  | nil => simp [newest]
  | cons pair tail ih =>
    rcases pair with ⟨key,v⟩
    cases key with
    | account who => simp [label,newest,ih]
    | slot who j =>
      by_cases owner : who = a
      · subst who
        by_cases same : k = j
        · subst j
          simp [label,newest]
        · simp [label,newest,same,ih]
      · simp [label,newest,owner,Ne.symm owner,ih]

theorem inserted (k i : Nat) (ks : List Nat) : i ∈ insertKey k ks ↔ i = k ∨ i ∈ ks := by
  induction ks with
  | nil => simp [insertKey]
  | cons j js ih =>
    by_cases lower : k < j
    · simp [insertKey,lower]
    · by_cases equal : k = j
      · subst j
        simp [insertKey]
      · simp [insertKey,lower,equal,ih,or_left_comm]

theorem sortPresent (ks : List Nat) (i : Nat) : i ∈ sortedKeys ks ↔ i ∈ ks := by
  induction ks with
  | nil => simp [sortedKeys]
  | cons k ks ih => simp [sortedKeys,inserted,ih]

theorem keyPresent (b : Base) (p : Point) (k : Nat) :
    k ∈ keys b p ↔ (newest (.slot b.owner k) p.edits).isSome = true := by
  rw [keys,sortPresent]
  exact labelPresent _ _ _

theorem copiedKeys (r : Ready b p) (k : Nat) :
    k ∈ keys b p ↔ (first p.fields (.slot b.owner k)).isSome = true := by
  rw [keyPresent,originRecorded separate r.trace]

theorem stagedKeys (r : Ready b p) (k : Nat) :
    k ∈ keys b p ↔ (staged id p.fields (.slot b.owner k)).isSome = true := by
  rw [keyPresent,latestWrite separate r.trace]

theorem allRows {α : Type} (a : Nat) (rows : Rows α)
    (only : ∀ i, i ≠ a → rows i = none) : Covers rows [a] := by
  intro i v hit
  by_cases eq : i = a
  · simp [eq]
  · rw [only i eq] at hit
    contradiction

theorem allSlots (a : Nat) (s : Nested) (ks : List Nat)
    (only : ∀ i, i ≠ a → s i = none)
    (present : ∀ k, k ∈ ks ↔ (readNested s a k).isSome = true) :
    NestedCovers s ⟨[a],fun _ => ks⟩ := by
  refine ⟨allRows a s only,?_⟩
  intro i row hit k v found
  obtain rfl := List.mem_singleton.mp (allRows a s only i row hit)
  exact (present k).mpr (by simp [readNested,hit,found])

-- The visitation requirement of CopyHistory is derived from reachable
-- map support. No externally supplied enumeration premise is needed.
theorem traversed (r : Ready b p) : Visits p.fields (visits b p) :=
  ⟨allRows _ _ r.only.accounts,
    allSlots _ _ _ r.only.storages (stagedKeys r),
    allRows _ _ r.only.accountsOrigin,
    allSlots _ _ _ r.only.storagesOrigin (copiedKeys r)⟩

theorem copiedTrace (r : Ready b p) :
    History id b.values (duplicate b p).fields (duplicate b p).edits :=
  .copy r.trace (visits b p) (traversed r)

theorem copyReady (r : Ready b p) : Ready b (duplicate b p) := by
  have eq : (duplicate b p).fields = p.fields := copyExact _ _ (traversed r)
  refine ⟨r.well,r.live,r.quiet,copiedTrace r,?_,?_,?_⟩
  · rw [eq]; exact r.only
  · rw [eq]; exact r.account
  · rw [eq]; exact r.slots

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.labelPresent
#print axioms Ghost.RecoveryRoundtrip.inserted
#print axioms Ghost.RecoveryRoundtrip.sortPresent
#print axioms Ghost.RecoveryRoundtrip.keyPresent
#print axioms Ghost.RecoveryRoundtrip.copiedKeys
#print axioms Ghost.RecoveryRoundtrip.stagedKeys
#print axioms Ghost.RecoveryRoundtrip.allRows
#print axioms Ghost.RecoveryRoundtrip.allSlots
#print axioms Ghost.RecoveryRoundtrip.traversed
#print axioms Ghost.RecoveryRoundtrip.copiedTrace
#print axioms Ghost.RecoveryRoundtrip.copyReady
