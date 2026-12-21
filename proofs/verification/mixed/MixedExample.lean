import MixedCases

namespace Ghost.Mixed
open Spend

def busy : Store := fun p => if p = coin 17 then 1 else 0

def opened : State := ⟨busy,Escrow.initial fresh⟩

def exampleAction : Escrow.Action := ⟨0,5*10^17,17206200926122965,17206200926122965,0⟩

def spent : State := ⟨busy,Escrow.step opened.escrow exampleAction.request⟩

theorem fundedLock : Opened 17 (fun _ => 0) opened := by
  apply makeLock (wrote := busy)
  · rfl
  · exact Nat.le_refl _
  · unfold fresh Escrow.amountBound
    decide
  · unfold Escrow.Fits fresh
    decide

theorem keptDebit : History (coin 17) opened [] [exampleAction.request] spent := by
  have ok : Escrow.Checked opened.escrow exampleAction := by
    constructor
    · unfold Escrow.enabled
      refine ⟨rfl,by decide,?_⟩
      exact ⟨Nat.zero_le _,rfl,rfl,by decide⟩
    · decide
    · decide
  exact singleton (.action ok (.done _) .reverted (Nat.le_refl _))

theorem concreteReplayRefused :
    ∀ expected amount, ¬Escrow.enabled (Escrow.decode (Escrow.encode spent.escrow))
      (.debit 0 expected amount) :=
  (noReloadReplay fundedLock keptDebit).2 0 (by simp [exampleAction,Escrow.Action.request,Escrow.sequence])

theorem bundledCharge : Applied (coin 17) (fun _ => 0) [oneBody] :=
  .pay (wrote := busy) rfl (Nat.le_refl _) (.done _)

theorem concreteBundle : History (coin 17) ⟨fun _ => 0,fresh⟩ (demo 17) [] ⟨busy,fresh⟩ := by
  let s : Post := ⟨fun _ => 0,0⟩
  let xs : Attempts := [.success oneBody,.skip s]
  have valid : ∀ t, Bundle.decideBundle false 0 s xs = .keep t →
      Applied (coin 17) s.markers (Bundle.payments xs) := fun _ _ => bundledCharge
  exact singleton (.group valid)

end Ghost.Mixed

#print axioms Ghost.Mixed.fundedLock
#print axioms Ghost.Mixed.keptDebit
#print axioms Ghost.Mixed.concreteReplayRefused
#print axioms Ghost.Mixed.bundledCharge
#print axioms Ghost.Mixed.concreteBundle
