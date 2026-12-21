import StorageDomains
import StorageRows

namespace Ghost.Writes
open Spend

-- Three distinct non-marker addresses represent the call stack.
def top : Context := ⟨11,false,false⟩
def middle : Context := ⟨12,true,false⟩
def inner : Context := ⟨13,true,false⟩

theorem nested : Frame inner :=
  .call (c := middle) (.call (c := top) (.start (by decide) false false)
    (by decide) true false) (by decide) true false

def initial (key : Word) : Store :=
  fun p => if p.2 ≠ key then 0 else if reserved p.1 then 1 else
    if p.1 = inner.self then 5 else if p.1 = middle.self then 4 else
      if p.1 = top.self then 3 else 0

def written (key value : Word) :=
  Write.apply (initial key) (.storage inner.self key value)

theorem observedWrite (key value : Word) :
    Trace (marker .coin,key) (initial key) [] (written key value) := by
  exact vmSegment (edits := [.storage inner.self key value]) (by
    intro w mem
    rw [List.mem_singleton] at mem
    subst w
    exact ⟨inner,key,value,nested,rfl⟩) _ _

theorem preserved (key value : Word) :
    written key value (marker .coin,key) = 1 ∧
    written key value (inner.self,key) = value := by
  have same := exactWord (familyReserved .coin) (observedWrite key value)
  rw [same]
  simp [initial,familyReserved]
  exact own _ _ _ _

theorem scopeRestored (key value : Word) :
    Trace (marker .coin,key) (initial key) [] (initial key) :=
  .scope (observedWrite key value)

def sample (k v : Nat) :=
  let key := BitVec.ofNat 256 k
  let post := written key (BitVec.ofNat 256 v)
  (k,v,(post (inner.self,key)).toNat,(initial key (inner.self,key)).toNat,
    (initial key (top.self,key)).toNat,(initial key (middle.self,key)).toNat,
    (initial key (marker .coin,key)).toNat,(initial key (marker .data,key)).toNat)

def expected :=
  [1,2,31,127,128,254,255].flatMap fun k => [0,1,42,255].map (sample k)

set_option synthInstance.maxSize 4096 in
theorem allTrials : frames.length = 28 ∧ expected = frames := by decide +kernel

def charge : Spend := ⟨.coin,17⟩
def charged : Store := fun p => if p = charge.slot then 1 else 0

theorem retainedExample :
    Trace charge.slot (fun _ => 0) [charge] (store charged inner.self 17 0) := by
  have one : Trace charge.slot (fun _ => 0) [charge] charged := .raw charge rfl
  have call := vmSegment (edits := [.storage inner.self 17 0]) (by
    intro w mem
    rw [List.mem_singleton] at mem
    subst w
    exact ⟨inner,17,0,nested,rfl⟩) charged charge.slot
  exact .join one call

theorem chargedAfterClear : store charged inner.self 17 0 charge.slot = 1 :=
  occupiedWord (projected charge) retainedExample (by simp)

end Ghost.Writes

#print axioms Ghost.Writes.nested
#print axioms Ghost.Writes.observedWrite
#print axioms Ghost.Writes.preserved
#print axioms Ghost.Writes.scopeRestored
#print axioms Ghost.Writes.allTrials
#print axioms Ghost.Writes.retainedExample
#print axioms Ghost.Writes.chargedAfterClear
