import RuleMatch

namespace Ghost.Rule

open Ghost.Opening

def clause (body : Bytes 192) : Bytes 32 := fun i => body ⟨96+i.val,by omega⟩
def policyFrame (body : Bytes 192) := ruleTag ++ List.ofFn body

def Authorized (K : Hash) (t : Trace) (body : Bytes 192) : Prop :=
  switch t = 1 ∧ ruleBody t = body ∧ clause body = digestPart (authDigest K t) ∧
  ∃ i, clause body i ≠ 0

variable {K : Hash} {t : Trace} {u : Use} {a : Input} {body : Bytes 192}

theorem digestPartInjective {a b : Digest} (h : digestPart a = digestPart b) : a = b := by
  funext i
  exact Fin.ext (congrFun h i)

theorem selection (g : Gates t) (e : Evaluated K t) :
    (switch t = 0 ∧ effective t = fun _ => 0) ∨
    (effective t = digestPart (ruleDigest K t) ∧ Authorized K t (ruleBody t)) := by
  rcases mode g with off | on
  · exact .inl ⟨off,plain g off⟩
  · exact .inr ⟨enabledRule g e on,on,rfl,enabledAuth g e on,requiredByte g on⟩

theorem emptyDesignated (g : Gates t) (zero : designated t = fun _ => 0) :
    switch t = 0 ∧ effective t = fun _ => 0 := by
  rcases mode g with off | on
  · exact ⟨off,plain g off⟩
  obtain ⟨i,hi⟩ := requiredByte g on
  exact absurd (congrFun zero i) hi

theorem coinRule (coinSpend : u.kind = .coinV2) : u.input.rule = effective u.witness := by
  simp only [Use.input,coinSpend]
  rfl

theorem fundedRule (g : Gates u.witness) (e : Evaluated K u.witness)
    (accepted : Verified K u) (coinSpend : u.kind = .coinV2) (canon : a.canonical)
    (matched : Matches K u.input a) (opening : OpeningBinding K u.input a)
    (restricted : a.rule ≠ fun _ => 0) :
    a.rule = digestPart (ruleDigest K u.witness) ∧ Authorized K u.witness (ruleBody u.witness) := by
  have same := sameOpening (canonicalInput accepted) canon matched.1 matched.2.1 opening matched.2.2
  have effectiveEq : a.rule = effective u.witness := same ▸ coinRule coinSpend
  rcases selection g e with no | yes
  · exact absurd (effectiveEq.trans no.2) restricted
  · exact ⟨effectiveEq.trans yes.1,yes.2⟩

-- Binding is required only for the actual policy frame and the frame
-- supplied in this trace. No injectivity of all hashes is assumed.
theorem originalRule
    (use : a.rule = digestPart (ruleDigest K t) ∧ Authorized K t (ruleBody t))
    (initial : a.rule = digestPart (K (policyFrame body)))
    (bind : Agrees K (policyFrame body) (policyFrame (ruleBody t))) :
    Authorized K t body := by
  have eq := bind (digestPartInjective (initial.symm.trans use.1))
  have src : body = ruleBody t := vectorInjective (List.append_cancel_left eq)
  exact src.symm ▸ use.2

theorem noOverride (disabled : clause body = fun _ => 0) : ¬Authorized K t body := by
  rintro ⟨_,_,_,i,hi⟩
  exact absurd (congrFun disabled i) hi

theorem differentDigest (different : clause body ≠ digestPart (authDigest K t)) :
    ¬Authorized K t body := fun ok => different ok.2.2.1

theorem restrictedCannotPay (g : Gates u.witness) (e : Evaluated K u.witness)
    (coinSpend : u.kind = .coinV2) (canon : a.canonical)
    (matched : Matches K u.input a) (opening : OpeningBinding K u.input a)
    (restricted : a.rule ≠ fun _ => 0)
    (initial : a.rule = digestPart (K (policyFrame body)))
    (bind : Agrees K (policyFrame body) (policyFrame (ruleBody u.witness)))
    (disabled : clause body = fun _ => 0) : ¬Verified K u := by
  intro accepted
  have rule := fundedRule g e accepted coinSpend canon matched opening restricted
  exact noOverride disabled (originalRule rule initial bind)

end Ghost.Rule

#print axioms Ghost.Rule.digestPartInjective
#print axioms Ghost.Rule.selection
#print axioms Ghost.Rule.emptyDesignated
#print axioms Ghost.Rule.coinRule
#print axioms Ghost.Rule.fundedRule
#print axioms Ghost.Rule.originalRule
#print axioms Ghost.Rule.noOverride
#print axioms Ghost.Rule.differentDigest
#print axioms Ghost.Rule.restrictedCannotPay
