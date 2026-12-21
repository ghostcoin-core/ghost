import MixedRows
import OneLock

namespace Ghost.Mixed
open Spend

-- High byte is the transaction type. Only data decisions have a purpose byte.
def code : Route → Nat
  | .ordinary => 0x5000
  | .policy => 0x5300
  | .bundled => 0x5500
  | .release => 0x5101
  | .revoke => 0x5102

def hit (r : Route) : Hit := ⟨r,17⟩

def race (a b : Route) :=
  Spend.run (fun _ => 0) [.attempt (hit a).spend,.attempt (hit b).spend]

def comparison (a b : Route) :=
  let wins := (race a b).2.length
  (code a,code b,if wins = 1 ∧ b = .bundled then 1 else 0)

def pairs (routes : List Route) :=
  routes.flatMap fun a => routes.map (fun b => (a,b))

def trials := pairs [.ordinary,.policy,.bundled] ++ pairs [.release,.revoke]

theorem recordedPairs :
    trials.length = 13 ∧ trials.map (fun (a,b) => comparison a b) = competitions :=
  by decide +kernel

def matchesNode (a b : Route) : Bool :=
  decide ((race a b).2.length = 1 ∧ (race a b).1 (hit a).slot ≠ 0 ∧
    (race a b).1 (hit b).slot ≠ 0 ∧ (race b a).2.length = 1)

theorem originalAndReplacement :
    trials.all (fun (a,b) => matchesNode a b) = true := by decide +kernel

abbrev Sample := Nat × Nat × Bool × Nat × Nat × Nat × Nat

def fresh : Escrow.Slot := ⟨1,true,0,5*10^17,5*10^17,0,0,0,0,0,0,0,0,0,0⟩

def checkActions (s : Escrow.Slot) (returned : Bool) : List Sample → Bool
  | [] => true
  | (kind,n,ok,prior,fee,remaining,next)::rest =>
    let a : Escrow.Action := ⟨n,prior,fee,fee,0⟩
    let debited := Escrow.step s a.request
    let called := Escrow.step debited (.pay 1000)
    let t := Escrow.keep s a called (if ok then .returned else .reverted)
    decide (kind = 0x54 ∧ ok = returned ∧ s.active = true ∧ n = s.nonce ∧
      prior = s.remaining ∧ fee + 1000 ≤ prior ∧ n + 1 < 2^64 ∧
      t.remaining = remaining ∧ t.nonce = next ∧ t.nonce ≠ n) &&
      checkActions (Escrow.decode (Escrow.encode t)) returned rest

theorem returnedAndReverted :
    actionRows.length = 6 ∧
    checkActions fresh false (actionRows.take 3) = true ∧
    checkActions fresh true (actionRows.drop 3) = true := by decide +kernel

def demo (x : Word) : List Hit := [⟨.bundled,x⟩]
def oneBody : Body := ⟨⟨fun p => if p = coin 17 then 1 else 0,17⟩,0,0⟩

theorem paidBundle :
    (project false 0 ⟨fun _ => 0,0⟩ [.success oneBody,.skip oneBody.post]).2 = demo 17 :=
  by decide +kernel

theorem structuralLoss :
    (project false 0 ⟨fun _ => 0,0⟩ [.success oneBody,.fatal]).2 = [] :=
  by decide +kernel

theorem reprice :
    (project true 100 ⟨fun _ => 0,0⟩ [.success oneBody,.skip oneBody.post]).2 = [] :=
  by decide +kernel

end Ghost.Mixed

#print axioms Ghost.Mixed.recordedPairs
#print axioms Ghost.Mixed.originalAndReplacement
#print axioms Ghost.Mixed.returnedAndReverted
#print axioms Ghost.Mixed.paidBundle
#print axioms Ghost.Mixed.structuralLoss
#print axioms Ghost.Mixed.reprice
