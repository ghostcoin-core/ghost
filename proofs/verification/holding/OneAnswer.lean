import HoldEvidence

namespace Ghost.HoldCheck
open Opening

variable [DecidableEq Digest]

def update (book : Book) (k : Digest) (x : Slot) : Book :=
  fun key => if key = k then x else book key

def reserveRequest (book : Book) (k : Digest) (n life : Nat) : Book :=
  update (fun key => prune n (book key)) k (issue n life (book k)).2

def respond (book : Book) (r : Request) (v : View Digest) (valid : Bool) (s t : Nat) : Book :=
  update book r.challenge (answer v r.roots valid s t (book r.challenge)).2

variable {book : Book} {r q : Request} {v w : View Digest} {valid : Bool} {s t n life : Nat}

theorem freshSlot (ok : (issue n life (book r.challenge)).1 = true) :
    reserveRequest book r.challenge n life r.challenge = some ⟨deadline n life,false⟩ := by
  simp only [reserveRequest,update,ite_true,issued ok]

theorem keepOther {d u} (distinct : q.challenge ≠ r.challenge)
    (existsNow : book q.challenge = some ⟨d,u⟩) (live : n < d) :
    reserveRequest book r.challenge n life q.challenge = some ⟨d,u⟩ := by
  simp [reserveRequest,update,distinct,existsNow,prune,Option.filter,live]

theorem noChange (h : ¬ accepted r v book s t valid) : respond book r v valid s t = book := by
  have eq := refused h
  funext k
  by_cases same : k = r.challenge
  · subst k
    simp only [respond,update,ite_true,answer]
    exact eq
  simp [respond,update,same]

theorem separate (distinct : q.challenge ≠ r.challenge) :
    respond book r v valid s t q.challenge = book q.challenge := by
  simp [respond,update,distinct]

theorem once (h : accepted r v book s t valid) (same : q.challenge = r.challenge)
    (ok : Bool) (a b : Nat) : ¬ accepted q w (respond book r v valid s t) a b ok := by
  obtain ⟨d,_,used,_⟩ := consume h
  have later : respond book r v valid s t q.challenge = some ⟨d,true⟩ := by
    simp only [respond,update,same,ite_true,answer]
    exact used
  intro second
  obtain ⟨_,_,_,_,_,_,now,_⟩ := acceptedIff.mp second
  rw [later] at now
  cases now

theorem completeCycle (issued : (issue n life (book r.challenge)).1 = true)
    (clock : n ≤ s ∧ s ≤ t)
    (ok : accepted r v (reserveRequest book r.challenge n life) s t valid) :
    n ≤ s ∧ s ≤ t ∧ t < n+life ∧ t < maxTime ∧ valid = true ∧
    respond (reserveRequest book r.challenge n life) r v valid s t r.challenge =
      some ⟨deadline n life,true⟩ := by
  obtain ⟨_,_,_,_,proof,d,first,_,last⟩ := acceptedIff.mp ok
  rw [freshSlot issued] at first
  cases first
  obtain ⟨e,was,used,_⟩ := consume ok
  rw [freshSlot issued] at was
  cases was
  obtain ⟨finish,limit⟩ := before _ _ _ |>.mp last
  refine ⟨clock.1,clock.2,finish,limit,proof,?_⟩
  simp only [respond,update,ite_true,answer]
  exact used

end Ghost.HoldCheck

#print axioms Ghost.HoldCheck.freshSlot
#print axioms Ghost.HoldCheck.keepOther
#print axioms Ghost.HoldCheck.noChange
#print axioms Ghost.HoldCheck.separate
#print axioms Ghost.HoldCheck.once
#print axioms Ghost.HoldCheck.completeCycle
