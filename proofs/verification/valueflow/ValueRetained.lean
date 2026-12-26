import ValueExample

namespace Ghost.ValueFlow

def kept (xs : List Bundle) := xs.flatMap fun x => if x.1 then x.2 else []
def keptFrom (flags : List Bool) (rows : List Record) :=
  kept (flags.zip (rows.map Record.ops))

theorem retainedAgreement {α : Type} {step : α → List Op → Option α} {see : α → Counts}
    {s : α} {xs : List Bundle} {rows : List Record}
    (ok : record step see s xs = some rows) :
    keptFrom (xs.map Prod.fst) rows = kept xs := by
  unfold keptFrom
  rw [traceInputs step see s xs ok]
  congr 1
  clear ok
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem finalValue {α : Type} (op : α → Op → Option α) (see : α → Counts)
    (s : α) (xs : List Bundle) {rows : List Record}
    (ok : record (interpret op) see s xs = some rows) :
    ∃ t, interpret op s (kept xs) = some t ∧
      (rows.getLast?.map Record.retained).getD (see s) = see t := by
  induction xs generalizing s rows with
  | nil =>
    simp [record] at ok
    subst rows
    exact ⟨s,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨keep,ps⟩ := x
    rw [record] at ok
    cases h : interpret op s ps with
    | none => simp [h] at ok
    | some t =>
      cases rest : record (interpret op) see (if keep then t else s) xs with
      | none => simp [h,rest] at ok
      | some more =>
        simp [h,rest] at ok
        subst rows
        obtain ⟨u,runTail,last⟩ := ih _ rest
        refine ⟨u,?_,?_⟩
        · change interpret op s ((if keep then ps else []) ++ kept xs) = some u
          cases keep
          · exact runTail
          · rw [if_pos rfl,append,h]
            exact runTail
        · cases more with
          | nil => exact last
          | cons y ys => exact last

def compiledOps := keptFrom (casesIn.map Prod.fst) observedWrites

theorem compiledChain : Chain .fast keys Supply.testBalances 5 compiledOps five := by
  rw [compiledOps,retainedAgreement actualTrace]
  exact allPosted

theorem returned : ∃ m, run empty compiledOps = some m ∧
    observedWrites.getLast?.map Record.retained = some (sample (observe m)) ∧
    (stockRead keys m).map (· + 536) = some (Emission.issued .fast 5) := by
  obtain ⟨m,h,last⟩ := finalValue write (sample ∘ observe) empty casesIn actualTrace
  have ran : run empty compiledOps = some m := by
    rw [compiledOps,retainedAgreement actualTrace]
    exact h
  refine ⟨m,ran,?_,?_⟩
  · exact congrArg some last
  · rw [← expectedLoss]
    exact exactSupply keySet compiledChain ran

#print axioms retainedAgreement
#print axioms finalValue
#print axioms compiledChain
#print axioms returned

end Ghost.ValueFlow
