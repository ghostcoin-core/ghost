import DisplayRows
import DisplayPayment
import HintWindow

namespace Ghost.Display

def agrees (o : Observation) : Bool :=
  recheck o.was o.step == o.now &&
    decide (o.receiptsRead ≤ ((o.step.view.map span).getD 0))

theorem allRows : observed.length = 30 ∧ observed.all agrees = true := by decide +kernel

def first := { height := 97, hash := 107 : Block }
def later : Block := ⟨99,109⟩
def reorg : View := ⟨100,60,fun n => if n = 97 then 197 else n + 10⟩
def movedHint (ok : Bool) : Round := ⟨some reorg,some later,ok⟩

theorem replacement : observe (some first) [movedHint false,movedHint true] = some later :=
  by decide +kernel

theorem declined : observe (some first) [movedHint false] = none := by decide +kernel

theorem oldBranchBack :
    observe (some first) [movedHint false,⟨some (branch 100 60),none,false⟩] = none :=
  by decide +kernel

end Ghost.Display

#print axioms Ghost.Display.allRows
#print axioms Ghost.Display.replacement
#print axioms Ghost.Display.declined
#print axioms Ghost.Display.oldBranchBack
