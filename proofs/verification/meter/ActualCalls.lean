import CostTrace
import Assembly

namespace Ghost.Meter

def opSize (op : Nat) := if 96 ≤ op ∧ op ≤ 127 then op - 94 else 1

def pcNext (s : Step) (payment : Bool) :=
  if payment && s.pc == 21 then 43
  else if !payment && s.pc == 37 then 185
  else s.pc + opSize s.op

def native (s : Step) := s.op == 241 || s.op == 250

def consistent (s : Step) : Bool :=
  s.cost ≤ s.gas && s.sent ≤ s.cost && s.spent ≤ s.sent &&
    if native s then
      s.requested == s.gas &&
      s.sent == forward (s.gas - (s.cost-s.sent)) s.requested
    else s.requested == 0 && s.sent == 0

def recorded (payment : Bool) : Nat → Nat → List Step → Nat → Bool
  | _,_,[],_ => false
  | pc,gas,s::ss,left =>
    s.pc == pc && s.gas == gas && Guard.runtime[pc]? == some s.op && consistent s &&
    let next := gas - s.cost + (s.sent - s.spent)
    if s.op == 0 then ss.isEmpty && next == left
    else recorded payment (pcNext s payment) next ss left

def bill (s : Step) : Bill := ⟨s.cost - s.sent, s.spent⟩
def priced (steps : List Step) := steps.map bill

set_option maxHeartbeats 4000000 in
theorem actualCancel :
    cancel.length = 109 ∧ recorded false 0 allowance cancel 215322 = true ∧
    (cancel.filter native).map Step.spent = [marker,settle,recommit] := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem actualRelease :
    release.length = 96 ∧ recorded true 0 allowance release 174003 = true ∧
    (release.filter native).map Step.spent = [lookup,pay] := by decide +kernel

def beforeCancel := priced (cancel.take 104)
def beforePay := priced (release.take 91)
def finish : List Bill := [⟨3,0⟩,⟨3,0⟩,⟨10,0⟩,⟨0,0⟩]

def close (front : List Bill) (fee : Nat) := front ++ ⟨100,fee⟩ :: finish

theorem splitCosts :
    priced cancel = close beforeCancel recommit ∧ priced release = close beforePay pay := by
  decide +kernel

theorem totals :
    expense beforeCancel = 3562 ∧ expense beforePay = 19881 ∧
    expense finish = 16 ∧ need finish = 16 ∧ need beforeCancel = 3562 ∧ need beforePay = 19930 := by
  decide +kernel

end Ghost.Meter

#print axioms Ghost.Meter.actualCancel
#print axioms Ghost.Meter.actualRelease
#print axioms Ghost.Meter.splitCosts
#print axioms Ghost.Meter.totals
