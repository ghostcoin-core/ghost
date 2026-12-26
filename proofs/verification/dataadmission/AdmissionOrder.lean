import ExtractedAdmission

namespace Ghost.DataAdmission
open RevealEncoding

def Clear (gs : List Gate) := ∀ g ∈ gs, g.reason = none
def calls (gs : List Gate) := gs.flatMap (fun g => g.call.toList)

theorem allGates {gs} : (run gs).reason = none ↔ Clear gs := by
  induction gs with
  | nil => simp [run,Clear]
  | cons g gs ih =>
    cases e : g.reason <;> simp [run,e,Clear,ih]

theorem afterPrefix {gs : List Gate} (ok : Clear gs) (more : List Gate) :
    run (gs ++ more) = ⟨(run more).reason,calls gs ++ (run more).calls⟩ := by
  induction gs with
  | nil => simp [calls]
  | cons g gs ih =>
    have valid := ok g List.mem_cons_self
    have tail := ih (fun x mem => ok x (List.mem_cons_of_mem _ mem))
    simp [run,valid,tail,calls,List.append_assoc]

theorem firstError {gs : List Gate} {e} :
    (run gs).reason = some e ↔
      ∃ before g after, gs = before ++ g::after ∧ Clear before ∧ g.reason = some e := by
  constructor
  · induction gs with
    | nil => simp [run]
    | cons g gs ih =>
      cases er : g.reason with
      | some issue =>
        intro hit
        exact ⟨[],g,gs,rfl,by simp [Clear],by simpa [run,er] using hit⟩
      | none =>
        intro hit
        obtain ⟨before,x,after,rfl,ok,result⟩ := ih (by simpa [run,er] using hit)
        exact ⟨g::before,x,after,rfl,by simpa [Clear,er] using ok,result⟩
  · rintro ⟨before,g,after,rfl,ok,stop⟩
    rw [afterPrefix ok]; simp [run,stop]

theorem callsAtFailure {gs : List Gate} {e} (bad : (run gs).reason = some e) :
    ∃ before g after, gs = before ++ g::after ∧ Clear before ∧ g.reason = some e ∧
      (run gs).calls = calls before ++ g.call.toList := by
  obtain ⟨before,g,after,rfl,ok,stop⟩ := firstError.mp bad
  refine ⟨before,g,after,rfl,ok,stop,?_⟩
  rw [afterPrefix ok]; simp [run,stop]

theorem allCalls {gs : List Gate} (ok : (run gs).reason = none) :
    (run gs).calls = calls gs := by
  simpa [run] using congrArg Verdict.calls (afterPrefix (allGates.mp ok) [])

theorem pass (bad e) : reject bad e = none ↔ bad = false := by cases bad <;> simp [reject]

theorem statusIff (s : Snapshot) : (status s).reason = none ↔ s.now.tip = s.recordTip ∧ s.spent = false := by
  by_cases eq : s.now.tip = s.recordTip <;> simp [status,pass,eq]

theorem quoteIff (result : Except QuoteFault Amount) :
    feeError result = none ↔ ∃ value, result = .ok value := by
  cases result with
  | ok => simp [feeError]
  | error err => cases err <;> simp [feeError]

#print axioms allGates
#print axioms afterPrefix
#print axioms firstError
#print axioms callsAtFailure
#print axioms allCalls
#print axioms pass
#print axioms statusIff
#print axioms quoteIff

end Ghost.DataAdmission
