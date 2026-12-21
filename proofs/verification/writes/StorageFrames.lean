import WriteRules

namespace Ghost.Writes
open Spend

theorem table :
    codeSSTORE ∉ blocked ∧ codeCALLCODE ∈ blocked ∧ codeDELEGATECALL ∈ blocked ∧
    codeCREATE ∈ blocked ∧ codeCREATE2 ∈ blocked ∧ codeSELFDESTRUCT ∈ blocked := by
  decide +kernel

structure Context where
  self : Address
  frozen : Bool
  readOnly : Bool

def Context.permits (c : Context) (op : Nat) :=
  c.frozen = true → op ∉ blocked

def put (c : Context) (key value : Word) : Option Write :=
  if c.readOnly then none else some (.storage c.self key value)

theorem frozenStops {c : Context} (f : c.frozen = true) :
    ¬ c.permits codeCALLCODE ∧ ¬ c.permits codeDELEGATECALL ∧
    ¬ c.permits codeCREATE ∧ ¬ c.permits codeCREATE2 ∧ ¬ c.permits codeSELFDESTRUCT := by
  obtain ⟨_,a,b,d,e,g⟩ := table
  exact ⟨fun h => h f a,fun h => h f b,fun h => h f d,fun h => h f e,fun h => h f g⟩

theorem readOnly {c : Context} (locked : c.readOnly = true) (k v) :
    put c k v = none := by simp [put,locked]

theorem localWrite {c : Context} (live : c.readOnly = false) (k v) :
    put c k v = some (.storage c.self k v) := by simp [put,live]

-- Overapproximate which calls can run. Entering another storage
-- context needs a non-marker address. Delegation keeps the caller's.
inductive Frame : Context → Prop where
  | start {self} (safe : ¬reserved self) (f r) : Frame ⟨self,f,r⟩
  | call {c self} (parent : Frame c) (safe : ¬reserved self) (f staticCall) :
      Frame ⟨self,f,c.readOnly || staticCall⟩
  | shared {c op} (parent : Frame c) (kind : op = codeCALLCODE ∨ op = codeDELEGATECALL)
      (legal : c.permits op) (f) : Frame ⟨c.self,f,c.readOnly⟩
  | create {c op self} (parent : Frame c) (kind : op = codeCREATE ∨ op = codeCREATE2)
      (legal : c.permits op) (write : c.readOnly = false) (safe : ¬reserved self) (f) :
      Frame ⟨self,f,false⟩

theorem contextSafe {c} (trace : Frame c) : ¬reserved c.self := by
  induction trace with
  | start h => exact h
  | call _ h => exact h
  | shared _ _ _ _ ih => exact ih
  | create _ _ _ _ h => exact h

theorem frameWrite {c w k v} (trace : Frame c) (wrote : put c k v = some w) (p) :
    separate p w := by
  unfold put at wrote
  split at wrote
  · contradiction
  cases wrote
  exact contextSafe trace

def Executed (w : Write) :=
  ∃ c k v, Frame c ∧ put c k v = some w

theorem isolated {p : Slot} (watch : reserved p.1) {xs : List Write}
    (calls : ∀ w ∈ xs, Executed w) (s) :
    xs.foldl Write.apply s p = s p := by
  apply manyWrites watch
  intro w mem
  obtain ⟨_,_,_,trace,putOk⟩ := calls w mem
  exact frameWrite trace putOk p

theorem cannotShare {c : Context} {op} (f : c.frozen = true)
    (kind : op = codeCALLCODE ∨ op = codeDELEGATECALL) : ¬c.permits op := by
  rcases kind with rfl | rfl
  · exact (frozenStops f).1
  · exact (frozenStops f).2.1

theorem staticCallee {c : Context} (fromParent : c.readOnly = true) (self f requested k v) :
    put ⟨self,f,c.readOnly || requested⟩ k v = none :=
  readOnly (by simp [fromParent]) k v

end Ghost.Writes

#print axioms Ghost.Writes.table
#print axioms Ghost.Writes.frozenStops
#print axioms Ghost.Writes.readOnly
#print axioms Ghost.Writes.localWrite
#print axioms Ghost.Writes.contextSafe
#print axioms Ghost.Writes.frameWrite
#print axioms Ghost.Writes.isolated
#print axioms Ghost.Writes.cannotShare
#print axioms Ghost.Writes.staticCallee
