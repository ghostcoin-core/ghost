import ShowChecked

namespace Ghost.Witness

def agreesOnTime (row : Nat × Nat × Nat × Bool) :=
  let (time,tip,added,ok) := row
  checkTipWork ⟨sampleStart,tip,time,sampleDifficulty,priorWork,priorWork+added⟩ == ok

theorem browserTimes :
    timeCases.length = 20 ∧ timeCases.all agreesOnTime = true := by decide +kernel

-- Synthetic checked headers for the policy after validation.
def saved : Best.Store :=
  ⟨100,100,id,(· - 1),fun h => if h = 100 then 1000 else 1003⟩

def times (h : Id) := if h = 100 then 100 else 130
def route : Best.Path := [100,101]
def entry : Best.Inclusion := ⟨chainId,101,101⟩
def report : Report := ⟨some 100,100,101,101⟩
def witness (id n : Nat) : Source :=
  ⟨id,some chainId,some ⟨n,n,n-1,true⟩,none,none⟩

def direct := witness 1 101
def ahead := {witness 2 103 with middle := some ⟨102,102,101,true⟩}
def delayed := {witness 2 100 with retry := (witness 2 102).first}
def pair : Pair := ⟨direct,ahead⟩
def moved := {ahead with middle := some ⟨102,102,91,true⟩}

def presents (later : Source) (wait : Nat) (proof : Bool) :=
  showChecked saved route report entry pair ⟨direct,later⟩ times 10 160 wait 100 proof

theorem linkedExample : Best.Linked saved route := by
  refine ⟨rfl,?_,?_⟩
  · intro i h atIdx
    match i with
    | 0 | 1 => simp [route] at atIdx; subst h; rfl
    | i+2 => simp [route] at atIdx
  · intro i h atIdx
    match i with
    | 0 => simp [route] at atIdx; subst h; rfl
    | i+1 => simp [route] at atIdx

theorem acknowledged :
    presents ahead 29 true = true ∧ presents delayed 29 true = true := by decide +kernel

theorem onlyDisplayed : Best.settled saved route chainId entry = some false := by decide +kernel

theorem requireLinked :
    presents moved 1 true = false ∧ presents (witness 2 103) 1 true = false := by decide +kernel

theorem differentSources : presents direct 1 true = false := by decide +kernel
theorem laterExpiry : presents ahead 30 true = false := by decide +kernel
theorem tooFar : presents (witness 2 104) 0 true = false := by decide +kernel

theorem limitedRetry :
    observed delayed 101 = some 101 ∧
    observed {delayed with first := (witness 2 99).first} 101 = none := by decide +kernel

theorem networkRequired : presents {ahead with network := none} 0 true = false := by decide +kernel

end Ghost.Witness

#print axioms Ghost.Witness.browserTimes
#print axioms Ghost.Witness.linkedExample
#print axioms Ghost.Witness.acknowledged
#print axioms Ghost.Witness.onlyDisplayed
#print axioms Ghost.Witness.requireLinked
#print axioms Ghost.Witness.differentSources
#print axioms Ghost.Witness.laterExpiry
#print axioms Ghost.Witness.tooFar
#print axioms Ghost.Witness.limitedRetry
#print axioms Ghost.Witness.networkRequired
