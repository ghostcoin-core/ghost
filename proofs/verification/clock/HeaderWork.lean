import ScheduleLimits

namespace Ghost.Clock

def nodeExpected (p : Profile) (g h t : Nat) :=
  if h = 0 then start p
  else max minimum (maxValue / nodeTarget p (exponent (lag p g h t)))

def clientExpected (p : Profile) (g h t : Nat) :=
  if h = 0 then start p
  else max minimum (maxValue / clientTarget p (exponent (lag p g h t)))

theorem requiredNode (p : Profile) (g h t : Nat) : nodeExpected p g h t = required p g h t := by
  simp only [nodeExpected,exactNodeTarget,required,scheduled,difficulty]

theorem requiredClient (p : Profile) (g h t : Nat) : clientExpected p g h t = required p g h t := by
  simp only [clientExpected,exactClientTarget,required,scheduled,difficulty]

-- The header time and difficulty checks on a successor with known parent.
def nodeFields (p : Profile) (g h prev t n d : Nat) :=
  nodeTime prev t n = .accept ∧ d = nodeExpected p g (h+1) t

def clientFields (p : Profile) (g h prev t n d : Nat) :=
  clientTime prev t n ∧ d = clientExpected p g (h+1) t

theorem acceptedFields (p : Profile) (g h prev t n d : Nat) :
    nodeFields p g h prev t n d ↔ clientFields p g h prev t n d := by
  rw [nodeFields,clientFields,clientsAgree,requiredNode,requiredClient]

theorem fixedFields {p g h prev t n m x y} (left : nodeFields p g h prev t n x)
    (right : clientFields p g h prev t m y) : x = y ∧ minimum ≤ x ∧ x ≤ maxValue := by
  have nval := left.2.trans (requiredNode _ _ _ _)
  have cval := right.2.trans (requiredClient _ _ _ _)
  rw [nval,cval]
  exact ⟨rfl,requiredBound p _ _ _⟩

-- A client side addition is checked. A too large sum cannot wrap to
-- a value that is then used as the total work of this branch.
def checkedSum (w d : Nat) : Option Nat :=
  if w+d ≤ maxValue then some (w+d) else none

theorem rejectOverflow (w d : Nat) :
    checkedSum w d = none ↔ maxValue < w+d := by
  unfold checkedSum
  split <;> simp <;> omega

theorem sumExact {w d v : Nat} (ok : checkedSum w d = some v) : v = w+d ∧ v ≤ maxValue := by
  unfold checkedSum at ok
  split at ok
  · exact ⟨(Option.some.inj ok).symm,by rw [← Option.some.inj ok]; assumption⟩
  · contradiction

inductive Tracked (p : Profile) (g baseHeight baseTime work : Nat) : Nat → Nat → Nat → Prop
  | pin : Tracked p g baseHeight baseTime work 0 baseTime work
  | step {i prev t now d w v} : Tracked p g baseHeight baseTime work i prev w →
      clientFields p g (baseHeight+i) prev t now d → checkedSum w d = some v →
      Tracked p g baseHeight baseTime work (i+1) t v

theorem minimumWork {p g b a w n t v} (hist : Tracked p g b a w n t v) (base : w ≤ maxValue) :
    a + n ≤ t ∧ w + n*minimum ≤ v ∧ v ≤ maxValue := by
  induction hist with
  | pin => simp [base]
  | @step i prev t now d w v _ next add ih =>
    have valid := (acceptedFields _ _ _ _ _ _ _).mpr next
    have time := increasing valid.1
    have floor := (fixedFields valid next).2.1
    have added := sumExact add
    rw [Nat.succ_mul]
    omega

theorem genesisWork {p g n t v} (hist : Tracked p g 0 g (start p) n t v) :
    start p + n*minimum ≤ v ∧ v ≤ maxValue := by
  exact (minimumWork hist (constants p).2.2.1).2

end Ghost.Clock

#print axioms Ghost.Clock.requiredNode
#print axioms Ghost.Clock.requiredClient
#print axioms Ghost.Clock.acceptedFields
#print axioms Ghost.Clock.fixedFields
#print axioms Ghost.Clock.rejectOverflow
#print axioms Ghost.Clock.sumExact
#print axioms Ghost.Clock.minimumWork
#print axioms Ghost.Clock.genesisWork
