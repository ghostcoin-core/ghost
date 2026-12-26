import FeeChecks

namespace Ghost.AdmissionFees
open Quote

-- This relation is value based. Equal reference values may recur on
-- another branch or several windows later. Available fee headers and
-- settlement of the underlying record are checked independently.
def Recognizes (old now : Profile) :=
  let r := old.refs (start old.height)
  r = now.refs (start now.height) ∨
    (start now.height / 4 ≠ 0 ∧ (now.fields (previous now.height)).isSome = true ∧
      r = now.refs (previous now.height))

def Repriced (old now : Profile) (k : Kind) :=
  Ready now ∧ now.current k < 2^128 ∧ Recognizes old now ∧
    now.beta ≤ old.current k / units k

variable {old now : Profile} {k : Kind} {fee : Nat}

theorem quoteInjective {a b : Nat} :
    Bundle.charge a (units k) = Bundle.charge b (units k) ↔ a = b :=
  ⟨Bundle.uniquePrice (classBounds k).1,fun eq => eq ▸ rfl⟩

theorem recognized (k : Kind) (old now : Profile) :
    (Needed now k (old.current k) ∧
      matchesPrice now.refs now.height (units k) (old.current k)) ↔ Recognizes old now := by
  rw [matchIff]
  simp only [Needed,Profile.current,Profile.previous,ne_eq,quoteInjective,Recognizes]
  grind

theorem repriceIff (made : quote k old none = .fee fee) :
    Live now k fee ↔ Repriced old now k := by
  obtain ⟨rfl,oldLive⟩ := (fresh ..).mp made
  have legal := ((exactNative ..).mp oldLive.2.2).2.1
  rw [Live,exactNative,accepted,Repriced,← recognized k]
  change (_ ∧ _ ∧ now.current k < 2^128 ∧ _) ↔ _
  grind

theorem replacement (made : quote k old none = .fee fee) :
    quote k now (some fee) = .fee fee ↔ Repriced old now k := by
  rw [requested,and_iff_right rfl,repriceIff made]

theorem sameWindow (same : start now.height = start old.height)
    (price : old.refs (start old.height) = now.refs (start old.height)) :
    Recognizes old now := Or.inl (by rw [same,price])

theorem carry (past : old.height ≤ now.height)
    (soon : now.height < old.height + remaining old.height + 4)
    (stable : old.refs (start old.height) = now.refs (start old.height))
    (present : start now.height ≠ start old.height →
      (now.fields (start old.height)).isSome = true) : Recognizes old now := by
  by_cases same : start now.height = start old.height
  · exact sameWindow same stable
  have after : old.height + remaining old.height ≤ now.height := by
    apply Nat.le_of_not_lt
    intro h
    exact same (beforeRollover past h)
  obtain ⟨existsPrev,prev⟩ := carryWindow after soon
  exact Or.inr ⟨existsPrev,prev.symm ▸ present same,by rw [prev,stable]⟩

theorem stillCovered (made : quote k old none = .fee fee) (ready : Ready now)
    (fits : now.current k < 2^128) (past : old.height ≤ now.height)
    (soon : now.height < old.height + remaining old.height + 4)
    (stable : old.refs (start old.height) = now.refs (start old.height))
    (present : start now.height ≠ start old.height →
      (now.fields (start old.height)).isSome = true) :
    quote k now (some fee) = .fee fee ↔ now.beta ≤ fee / units k := by
  rw [replacement made]
  have value := (fresh ..).mp made
  simp only [Repriced,value.1,ready,fits,carry past soon stable present,true_and]

theorem notRecognized (made : quote k old none = .fee fee)
    (changed : old.refs (start old.height) ≠ now.refs (start now.height))
    (absent : start now.height / 4 ≠ 0 → (now.fields (previous now.height)).isSome = true →
      old.refs (start old.height) ≠ now.refs (previous now.height)) :
    ¬ Live now k fee := by
  rw [repriceIff made]
  intro a
  rcases a.2.2.1 with hit | ⟨earlier,found,hit⟩
  · exact changed hit
  · exact absent earlier found hit

theorem costly (made : quote k old none = .fee fee)
    (high : fee / units k < now.beta) : ¬ Live now k fee := by
  have price := (fresh ..).mp made
  rw [repriceIff made]
  exact fun ok => Nat.not_le_of_lt high (price.1 ▸ ok.2.2.2)

theorem missingPrevious (ready : Ready now) (inWord : now.current k < 2^128)
    (paid : legal k fee) (different : fee ≠ now.current k) (late : 4 ≤ start now.height)
    (absent : now.fields (previous now.height) = none) :
    quote k now (some fee) = .failed .header := by
  simp [quote,(prepareIff _).mpr ready,currentValue,Nat.not_le_of_lt inWord,request,
    (legalIff ..).mpr paid,different,prior,show first now = start now.height from rfl,
    (priorIndex now).1,width,Nat.not_lt_of_le late,absent]

theorem newAtRollover (ready : Ready now) (roll : now.height % 4 = 0)
    (legal : Quote.legal k (now.current k)) :
    quote k now none = .fee (now.current k) := by
  have cap := (classBounds k).2.2
  have fits : now.current k < 2^128 := by unfold Quote.legal at legal; omega
  have startNow : start now.height = now.height := by simp [start,roll]
  have self : now.refs now.height = now.beta := by simp [Profile.refs]
  have freshNow := currentAtRollover startNow self (classBounds k).1
  rw [fresh,Live,exactNative]
  exact ⟨rfl,ready,fun ne => False.elim (ne rfl),fits,legal,by
    rw [Profile.current,← computed]
    exact freshFee freshNow⟩

#print axioms quoteInjective
#print axioms recognized
#print axioms repriceIff
#print axioms replacement
#print axioms sameWindow
#print axioms carry
#print axioms stillCovered
#print axioms notRecognized
#print axioms costly
#print axioms missingPrevious
#print axioms newAtRollover

end Ghost.AdmissionFees
