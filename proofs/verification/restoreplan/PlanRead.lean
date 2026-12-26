import PlanSend

namespace Ghost.RestorePlan

def readNote (w : Observations) (leaf note : Nat) : Option Contents :=
  match w.openNote leaf note with
  | .ok c => some c
  | .unauthentic => (w.unpad note).bind (w.openShort leaf)
  | .other => none

def candidate (w : Observations) (n p : Nat) (note leaves : Answer) : Option (Contents × Nat) :=
  match note,leaves with
  | .note size token,.leaves xs =>
    if size = noteBytes then do
      let leaf ← xs[leafIndex p]?
      let c ← (readNote w leaf token).filter (subject n)
      return (c,leaf)
    else none
  | _,_ => none

def MatchesNote (w : Observations) (n p : Nat) (note leaves : Answer) (c : Contents) (leaf : Nat) : Prop :=
  ∃ token xs, note = .note 380 token ∧ leaves = .leaves xs ∧ xs[p % 64]? = some leaf ∧
    readNote w leaf token = some c ∧ c.coin = true ∧ c.number = n

theorem readExact (w : Observations) (leaf note : Nat) (c : Contents) :
    readNote w leaf note = some c ↔ w.openNote leaf note = .ok c ∨
      w.openNote leaf note = .unauthentic ∧
      ∃ short, w.unpad note = some short ∧ w.openShort leaf short = some c := by
  unfold readNote
  cases w.openNote leaf note <;> simp [Option.bind_eq_some_iff]

theorem candidateExact (w : Observations) (n p : Nat) (note leaves : Answer) (c : Contents) (leaf : Nat) :
    candidate w n p note leaves = some (c,leaf) ↔ MatchesNote w n p note leaves c leaf := by
  cases note <;> cases leaves <;> simp [candidate,MatchesNote,noteBytes]
  simp [Option.bind_eq_some_iff, Option.filter_eq_some_iff,leafIndex,mini,subject] <;> grind

def checked (w : Observations) (n p : Nat) (note leaves : Answer) : Option Contents :=
  match candidate w n p note leaves with
  | some (c,leaf) => if w.commitment c = leaf then some c else none
  | none => none

theorem checkedExact (w : Observations) (n p : Nat) (note leaves : Answer) (c : Contents) :
    checked w n p note leaves = some c ↔ MatchesNote w n p note leaves c (w.commitment c) := by
  rw [← candidateExact]
  unfold checked
  cases h : candidate w n p note leaves with
  | none => simp
  | some data =>
    rcases data with ⟨x,leaf⟩
    simp
    grind

def position : Outcome → Option Nat
  | .found _ p => some p
  | _ => none

def markerFor (w : Observations) (o : Outcome) (note leaves : Answer) : Option Nat :=
  match o with
  | .found n p => (candidate w n p note leaves).map fun x => w.marker x.1
  | _ => none

theorem markerExactInputs (w : Observations) (n p : Nat) (note leaves : Answer) (m : Nat) :
    markerFor w (.found n p) note leaves = some m ↔
      ∃ c leaf, MatchesNote w n p note leaves c leaf ∧ w.marker c = m := by
  simp only [markerFor,Option.map_eq_some_iff,← candidateExact]
  constructor
  · rintro ⟨⟨c,leaf⟩,ok,eq⟩
    exact ⟨c,leaf,ok,eq⟩
  · rintro ⟨c,leaf,ok,eq⟩
    exact ⟨⟨c,leaf⟩,ok,eq⟩

def absentLow (w : Observations) (o : Outcome) : Option Nat :=
  match o with
  | .nothing => (predecessor (realProbe w 0 0).answer (w.tag 0)).map Hint.index
  | _ => none

def selectMarker (m : Option Nat) (answer : Answer) : Option Nat :=
  m.bind fun key => (markerChoice answer key).map Mark.position

#print axioms readExact
#print axioms candidateExact
#print axioms checkedExact
#print axioms markerExactInputs

end Ghost.RestorePlan
