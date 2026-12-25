import ValidationRows

namespace Ghost.Validation

def fieldBit : Field → Nat
  | .coinTreeRoot => 0
  | .dataTreeRoot => 1
  | .dataMarkerRoot => 2
  | .coinLookupRoot => 3
  | .dataLookupRoot => 4
  | .coinMarkerRoot => 5
  | .lookupDigest => 6

def fixturePost (present unequal flags : Nat) : Post :=
  let pair := fun i => if flags.testBit i then (1, 0) else (0, 0)
  let remote := fun f => if present.testBit (fieldBit f)
    then some (if unequal.testBit (fieldBit f) then 1 else 0) else none
  ⟨pair 0, pair 1, pair 2, flags.testBit 3, ⟨remote, fun _ => 0, flags.testBit 4⟩, pair 5⟩

theorem bodyDifferential :
    bodyRows.length = 26 ∧ bodyRows.map (fun row => validateBody row.1) = bodyRows.map Prod.snd := by
  decide +kernel

theorem stateDifferential :
    stateRows.length = 82 ∧
    stateRows.map (fun (p, u, f, _) => validateState (fixturePost p u f)) =
      stateRows.map (fun (_, _, _, e) => e) := by
  decide +kernel

theorem maskCoverage : maskRows.map Prod.fst = List.range 128 := by decide +kernel

theorem maskDifferential :
    maskRows.map (fun row => validateState (fixturePost row.1 0 0)) =
      maskRows.map (fun (_, e, _, _) => e) := by
  decide +kernel

theorem presenceDifferential :
    maskRows.map (fun row =>
      let roots := (fixturePost row.1 0 0).roots
      (first (presenceChecks false roots), first (presenceChecks true roots))) =
      maskRows.map (fun (_, _, off, on) => (off, on)) := by
  decide +kernel

#print axioms bodyDifferential
#print axioms stateDifferential
#print axioms maskCoverage
#print axioms maskDifferential
#print axioms presenceDifferential

end Ghost.Validation
