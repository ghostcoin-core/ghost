import WorkAddition
import IndexedRoutes

namespace Ghost.Best

structure Accepted (s : Store) (b : Path) (x : Id) where
  profile : Clock.Profile
  genesis : Nat
  parentTime : Nat
  time : Nat
  now : Nat
  difficulty : Nat
  chain : Linked s b
  parent : b.getLast? = some (s.parent x)
  number : s.number x = s.number (s.parent x) + 1
  prior : score s b ≤ Clock.maxValue
  fields : Clock.clientFields profile genesis (s.number (s.parent x)) parentTime time now difficulty
  addition : Clock.workAdd (s.work (s.parent x)) difficulty = some (s.work x)

variable {s : Store} {a b : Path} {x : Id}

theorem workDelta (step : Accepted s b x) :
    s.work x = score s b + step.difficulty ∧ s.work x ≤ Clock.maxValue ∧
    Clock.minimum ≤ step.difficulty := by
  have work : score s b = s.work (s.parent x) := by rw [score,step.parent]; rfl
  have clock := (Clock.acceptedFields _ _ _ _ _ _ _).mpr step.fields
  have amount := (Clock.fixedFields clock step.fields).2
  have total := step.addition
  rw [← work,Clock.noWrap step.prior amount.2] at total
  exact ⟨(Clock.sumExact total).1,(Clock.sumExact total).2,amount.1⟩

theorem positiveChild (step : Accepted s b x) : Child s b x := by
  have jump := workDelta step
  have positive : 0 < Clock.minimum := by decide
  exact ⟨step.chain,step.parent,step.number.trans
    (congrArg (·+1) (lastNumber step.chain step.parent)),by omega⟩

theorem weightedChoice (left : Linked s a) (step : Accepted s b x) :
    score s (admit s a b x).active = max (score s a)
      (score s b + Clock.required step.profile step.genesis (s.number x) step.time) := by
  have d := step.fields.2.trans (Clock.requiredClient _ _ _ _)
  rw [(complete left (positiveChild step)).2,(workDelta step).1,step.number,d]

theorem includedOnWinner (left : Linked s a) (step : Accepted s b x)
    (fresh : x ∉ a) :
    confirms s (admit s a b x).active x = some 1 ↔
      score s a < score s b + step.difficulty := by
  rw [newOnBest left (positiveChild step) fresh,(workDelta step).1]
  split <;> simp_all

theorem droppedByWork {p : Inclusion} (left : Linked s a) (step : Accepted s b x)
    (net : Nat) (wins : score s a < score s b + step.difficulty)
    (away : p.block ∉ b) (earlier : p.block ≠ x) :
    confirms s (admit s a b x).active p.block = none ∧
    settled s (admit s a b x).active net p = none := by
  have child := positiveChild step
  have outside : p.block ∉ b++[x] := by simp [away,earlier]
  have linked := connected child
  rw [winner left child,if_pos (by rw [(workDelta step).1]; exact wins)]
  exact ⟨(noConfirmation linked).mpr outside,(dropping linked outside).2⟩

end Ghost.Best

#print axioms Ghost.Best.workDelta
#print axioms Ghost.Best.positiveChild
#print axioms Ghost.Best.weightedChoice
#print axioms Ghost.Best.includedOnWinner
#print axioms Ghost.Best.droppedByWork
