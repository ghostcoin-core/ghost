import RecoveredFile

namespace Ghost.Recovery

/-- The decoder returns no match for an unrelated note. An authenticated
    note has to meet all data field checks before it enters the index. -/
structure Note where
  isData : Bool
  number : Nat
  amount : Nat
  emptyRule : Bool
  salt : Nat
  length : Nat
  deriving DecidableEq

structure Leaf where
  salt : Option Nat
  commitment : Nat
  deriving DecidableEq

structure Decoded where
  note : Note
  rebuilt : Nat
  marker : Nat
  deriving DecidableEq

abbrev Prior := Nat → Option (Nat × Nat)

inductive Decision where
  | malformed | mismatch | conflict | skip | found
  deriving DecidableEq

def fields (n : Note) := n.isData && n.number == 0 && n.amount == 0 && n.emptyRule

def scan (prior : Prior) (leaf : Leaf) (decoded : Option Decoded) : Decision :=
  if leaf.salt.isNone then .malformed
  else match decoded with
  | none => .skip
  | some d =>
    if !fields d.note then .malformed
    else if leaf.salt != some d.note.salt || d.rebuilt != leaf.commitment then .mismatch
    else match prior d.marker with
      | none => .found
      | some old => if old = (d.rebuilt,d.note.length) then .skip else .conflict

def correct (l : Leaf) (d : Decoded) :=
  d.note.isData = true ∧ d.note.number = 0 ∧ d.note.amount = 0 ∧
  d.note.emptyRule = true ∧ l.salt = some d.note.salt ∧ d.rebuilt = l.commitment

variable {prior : Prior} {l : Leaf} {d : Decoded} {decoded : Option Decoded}

theorem fieldsIff : fields d.note = true ↔ d.note.isData = true ∧ d.note.number = 0 ∧
    d.note.amount = 0 ∧ d.note.emptyRule = true := by
  simp [fields,and_assoc]

theorem acceptIff :
    scan prior l (some d) = .found ↔ correct l d ∧ prior d.marker = none := by
  cases s : l.salt with
  | none => simp [scan,s,correct]
  | some salt =>
    simp only [scan,s,Option.isNone_some,Bool.false_eq_true,if_false]
    cases e : prior d.marker with
    | none =>
      simp [correct,s,fields]
      grind
    | some old =>
      grind

theorem accepted (ok : scan prior l decoded = .found) :
    ∃ b, decoded = some b ∧ correct l b ∧ prior b.marker = none := by
  cases decoded with
  | none => simp [scan] at ok; split at ok <;> contradiction
  | some b => exact ⟨b,rfl,acceptIff.mp ok⟩

theorem repeated (ok : correct l d) {old} (seen : prior d.marker = some old) :
    scan prior l (some d) = if old = (d.rebuilt,d.note.length) then .skip else .conflict := by
  obtain ⟨tag,num,value,rule,salt,eq⟩ := ok
  have fs := (fieldsIff (d := d)).mpr ⟨tag,num,value,rule⟩
  simp [scan,fs,salt,seen,eq]

theorem conflict {old k} (ok : correct l d) (seen : prior d.marker = some (old,k))
    (changed : old ≠ d.rebuilt ∨ k ≠ d.note.length) :
    scan prior l (some d) = .conflict := by
  rw [repeated ok seen,if_neg]
  intro eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  exact changed.elim (· a) (· b)

theorem noDuplicates (ok : correct l d)
    (seen : prior d.marker = some (d.rebuilt,d.note.length)) : scan prior l (some d) = .skip := by
  rw [repeated ok seen,if_pos rfl]

end Ghost.Recovery

#print axioms Ghost.Recovery.fieldsIff
#print axioms Ghost.Recovery.acceptIff
#print axioms Ghost.Recovery.accepted
#print axioms Ghost.Recovery.repeated
#print axioms Ghost.Recovery.conflict
#print axioms Ghost.Recovery.noDuplicates
