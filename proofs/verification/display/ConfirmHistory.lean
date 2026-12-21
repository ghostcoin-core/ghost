import CurrentBlock

namespace Ghost.Display

def observe (start : Status) (rounds : List Round) : Status :=
  rounds.foldl recheck start

def Checked (b : Block) (r : Round) : Prop :=
  r.hint = some b ∧ r.confirmed = true ∧
  ∃ v, r.view = some v ∧ v.start < b.height ∧ holds v b

def Retains (b : Block) (r : Round) : Prop :=
  ∃ v, r.view = some v ∧ holds v b

theorem joined (old xs ys) :
    observe old (xs ++ ys) = observe (observe old xs) ys := by
  simp [observe]

theorem keeps {b r} (retained : Retains b r) : recheck (some b) r = some b := by
  obtain ⟨v,e,included⟩ := retained
  cases r
  cases e
  exact stable rfl included

theorem heldThrough {b rs} (ok : ∀ r ∈ rs, Retains b r) :
    observe (some b) rs = some b := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change observe (recheck (some b) r) rs = _
    rw [keeps (ok r (by simp))]
    exact ih fun a e => ok a (by simp [e])

/-- A success has an uninterrupted chain of selected views since
    either the initial success or a successful new confirmation. -/
theorem origin {b old rs} (now : observe old rs = some b) :
    (old = some b ∧ ∀ r ∈ rs, Retains b r) ∨
    ∃ xs r ys, rs = xs ++ r :: ys ∧ Checked b r ∧
      recheck (observe old xs) r = some b ∧ ∀ s ∈ ys, Retains b s := by
  induction rs generalizing old with
  | nil => exact .inl ⟨now,by simp⟩
  | cons r rs ih =>
    change observe (recheck old r) rs = some b at now
    rcases ih now with ⟨d,all⟩ | ⟨xs,s,ys,cut,ok,step,valid⟩
    · by_cases prior : old = some b
      · exact .inl ⟨prior,by simpa using And.intro (show Retains b r from selected d) all⟩
      obtain ⟨hint,good,v,view,low,included,_⟩ := moved d prior
      exact .inr ⟨[],r,rs,rfl,⟨hint,good,v,view,low,included⟩,d,all⟩
    · exact .inr ⟨r::xs,s,ys,by simp [cut],ok,step,valid⟩

theorem afterLoss {b old rs} (now : observe old rs = some b)
    (lost : ∃ r ∈ rs, ¬Retains b r) : ∃ r ∈ rs, Checked b r := by
  rcases origin now with ⟨_,all⟩ | ⟨pre,r,post,cut,ok,_⟩
  · obtain ⟨r,mem,no⟩ := lost
    exact False.elim (no (all r mem))
  exact ⟨r,by simp [cut],ok⟩

theorem newProof {old b rs} (was : old ≠ some b) (now : observe old rs = some b) :
    ∃ r ∈ rs, Checked b r := by
  rcases origin now with ⟨eq,_⟩ | ⟨pre,r,post,cut,ok,_⟩
  · contradiction
  exact ⟨r,by simp [cut],ok⟩

theorem afterDisagreement {old b xs ys h g}
    (now : observe old (xs ++ ⟨none,h,g⟩ :: ys) = some b) :
    ∃ r ∈ ys, Checked b r := by
  rw [joined] at now
  exact newProof (old := none) (by simp) now

theorem afterReplacement {old b xs ys v h g} (gone : ¬holds v b)
    (now : observe old (xs ++ ⟨some v,h,g⟩ :: ys) = some b) :
    ∃ r ∈ ys, Checked b r := by
  rw [joined] at now
  exact newProof (retired (old := observe old xs) (h := h) (good := g) gone) now

theorem grounded {P : Block → Prop} {old b rs}
    (initial : ∀ x, old = some x → P x)
    (sound : ∀ r ∈ rs, ∀ x, Checked x r → P x)
    (now : observe old rs = some b) : P b := by
  by_cases prior : old = some b
  · exact initial b prior
  obtain ⟨r,m,ok⟩ := newProof prior now
  exact sound r m b ok

end Ghost.Display

#print axioms Ghost.Display.joined
#print axioms Ghost.Display.keeps
#print axioms Ghost.Display.heldThrough
#print axioms Ghost.Display.origin
#print axioms Ghost.Display.afterLoss
#print axioms Ghost.Display.newProof
#print axioms Ghost.Display.afterDisagreement
#print axioms Ghost.Display.afterReplacement
#print axioms Ghost.Display.grounded
