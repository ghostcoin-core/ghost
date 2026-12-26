import HeaderInteger

namespace Ghost.HeaderParse

def Conforms : Rule → Bytes → Prop
  | .fixed n, v => v.length = n
  | .bytes n, v => v.length ≤ n
  | .int n, v => Minimal v ∧ v.length ≤ n

def Valid (vs : List Bytes) :=
  vs.length = fieldCount ∧ ∀ rv ∈ rules.zip vs, Conforms rv.1 rv.2

def slot (vs : List Bytes) (index : Nat) := vs[index]?.getD []

def widths (vs : List Bytes) := (rules.zip vs).all (fun rv => sizeOK rv.1 rv.2)
def firstError (vs : List Bytes) := (rules.zip vs).findSome? (fun rv => intError rv.1 rv.2)

def checkFields (vs : List Bytes) : Result (List Bytes) :=
  if widths vs then
    match firstError vs with
    | some why => .error why
    | none => .ok vs
  else .error .fieldSize

theorem layout :
    fieldCount = 23 ∧ rules =
      [.fixed 32,.fixed 32,.fixed 20,.fixed 32,.fixed 32,.fixed 32,.fixed 256,
       .int 32,.int 8,.int 8,.int 8,.int 8,.bytes 32,.fixed 32,.fixed 8,.int 32,
       .fixed 32,.fixed 32,.fixed 32,.fixed 32,.fixed 32,.fixed 32,.fixed 32] := by decide

theorem rule_count : rules.length = fieldCount := by decide

theorem slot_valid {vs : List Bytes} {r : Rule} {i : Nat}
    (h : Valid vs) (rule : rules[i]? = some r) :
    vs[i]? = some (slot vs i) ∧ Conforms r (slot vs i) := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp rule
  have pos : i < vs.length := h.1.symm ▸ (rule_count ▸ inside)
  have z : i < (rules.zip vs).length := by simp; omega
  have good := h.2 _ (List.getElem_mem z)
  rw [List.getElem_zip] at good
  simpa [slot,List.getElem?_eq_getElem pos] using good

theorem valid_number {vs : List Bytes} {i width : Nat}
    (h : Valid vs) (rule : rules[i]? = some (.int width)) :
    Minimal (slot vs i) ∧ integer (slot vs i) < 256 ^ width ∧
      (integer (slot vs i) = 0 ↔ slot vs i = []) := by
  obtain ⟨minimal,len⟩ := (slot_valid h rule).2
  exact ⟨minimal,integer_width len,minimal_zero minimal⟩

theorem noncanonical {v : Bytes} {n : Nat} :
    intError (.int n) v = some .nonCanonicalInteger ↔ v.head? = some 0 := by
  cases v <;> simp [intError] <;> split <;> simp_all

theorem overlong {v : Bytes} {n : Nat} :
    intError (.int n) v = some .integerRange ↔ Minimal v ∧ n < v.length := by
  cases v <;> simp [intError, Minimal] <;> split <;> simp_all

theorem conforms_iff (r : Rule) (v : Bytes) :
    Conforms r v ↔ sizeOK r v = true ∧ intError r v = none := by
  cases r <;> cases v <;> simp [Conforms,Minimal,sizeOK,intError]
  split <;> simp_all

theorem first_integer_error {vs : List Bytes} {e : Error} :
    firstError vs = some e ↔
    ∃ before rv rest, rules.zip vs = before ++ rv :: rest ∧ intError rv.1 rv.2 = some e ∧
      ∀ prev ∈ before, intError prev.1 prev.2 = none := by
  exact List.findSome?_eq_some_iff

theorem size_priority {vs : List Bytes} (bad : widths vs = false) :
    checkFields vs = .error .fieldSize := by simp [checkFields,bad]

theorem int_priority {vs : List Bytes} {e : Error} (good : widths vs = true)
    (bad : firstError vs = some e) : checkFields vs = .error e := by simp [checkFields,good,bad]

theorem checks_valid {vs : List Bytes} (len : vs.length = fieldCount) :
    Valid vs ↔ widths vs = true ∧ firstError vs = none := by
  simp only [Valid,len,true_and,conforms_iff,widths,List.all_eq_true,firstError,
    List.findSome?_eq_none_iff]
  constructor
  · intro h
    exact ⟨fun x m => (h x m).1,fun x m => (h x m).2⟩
  · rintro ⟨h,k⟩ x m
    exact ⟨h x m,k x m⟩

theorem checked_exact {vs out : List Bytes} (len : vs.length = fieldCount) :
    checkFields vs = .ok out ↔ Valid vs ∧ vs = out := by
  rw [checks_valid len]
  unfold checkFields
  cases widths vs <;> cases firstError vs <;> simp

#print axioms layout
#print axioms rule_count
#print axioms slot_valid
#print axioms valid_number
#print axioms noncanonical
#print axioms overlong
#print axioms conforms_iff
#print axioms first_integer_error
#print axioms size_priority
#print axioms int_priority
#print axioms checks_valid
#print axioms checked_exact

end Ghost.HeaderParse
