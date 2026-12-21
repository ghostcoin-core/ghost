import ChallengeTime

namespace Ghost.HoldCheck

abbrev Slot := Option Entry

/-- Project a shared book onto one challenge value. Issuing *any*
    challenge prunes expired entries, even if insertion fails. -/
inductive Event where
  | cleanup (time : Nat)
  | request (time life : Nat)
  | reply (current valid : Bool) (start finish : Nat)

structure Effect where
  after : Slot
  issued : Nat
  accepted : Nat

def applyEvent (x : Slot) : Event → Effect
  | .cleanup n => ⟨prune n x,0,0⟩
  | .request n t => ⟨(issue n t x).2,if (issue n t x).1 then 1 else 0,0⟩
  | .reply c v a b =>
    let r := verify c v a b x
    ⟨r.2,0,if r.1 = .accepted then 1 else 0⟩

def credit : Slot → Nat
  | some ⟨_,false⟩ => 1
  | _ => 0

def run (x : Slot) : List Event → Effect
  | [] => ⟨x,0,0⟩
  | e :: es =>
    let s := applyEvent x e
    let r := run s.after es
    ⟨r.after,s.issued+r.issued,s.accepted+r.accepted⟩

theorem atMostOne (x : Slot) : credit x ≤ 1 := by
  rcases x with _|⟨d,_|_⟩ <;> simp [credit]

theorem pruneCredit (x : Slot) (t : Nat) : credit (prune t x) ≤ credit x := by
  rcases x with _|⟨d,u⟩
  · exact Nat.le_refl _
  by_cases h : t < d <;> simp [prune,Option.filter,h,credit]

theorem cost (x : Slot) (e : Event) :
    (applyEvent x e).accepted + credit (applyEvent x e).after ≤ credit x + (applyEvent x e).issued := by
  cases e with
  | cleanup n => simpa [applyEvent] using pruneCredit x n
  | request n t =>
    by_cases ok : (issue n t x).1 = true
    · simp only [applyEvent,if_pos ok,Nat.zero_add]
      exact Nat.le_trans (atMostOne _) (Nat.le_add_left ..)
    · have same : (issue n t x).2 = prune n x := by unfold issue at *; split at * <;> simp_all
      simpa [applyEvent,ok,same] using pruneCredit x n
  | reply c v a b =>
    by_cases ok : (verify c v a b x).1 = .accepted
    · obtain ⟨d,prior,post,_⟩ := consume ok
      simp only [applyEvent,if_pos ok,post]
      rw [prior]
      exact Nat.le_refl _
    · simp [applyEvent,ok,refused ok]

theorem account (x : Slot) (es : List Event) :
    (run x es).accepted + credit (run x es).after ≤ credit x + (run x es).issued := by
  induction es generalizing x with
  | nil => simp [run]
  | cons e es ih =>
    have := cost x e
    have := ih (applyEvent x e).after
    simp only [run]
    omega

theorem fromEmpty (es : List Event) : (run none es).accepted ≤ (run none es).issued := by
  have h := account none es
  rw [show credit none = 0 from rfl] at h
  omega

theorem withoutIssue {x : Slot} {es : List Event} (h : (run x es).issued = 0) :
    (run x es).accepted ≤ 1 := by
  have := account x es
  have := atMostOne x
  omega

theorem replayExcluded {x : Slot} {c v a b} {es : List Event}
    (ok : (verify c v a b x).1 = .accepted)
    (fresh : (run (verify c v a b x).2 es).issued = 0) :
    (run (verify c v a b x).2 es).accepted = 0 := by
  obtain ⟨d,_,spent,_⟩ := consume ok
  have h := account (verify c v a b x).2 es
  rw [fresh,spent,show credit (some ⟨d,true⟩) = 0 from rfl] at h
  rw [spent]
  omega

theorem add (x : Slot) (es fs : List Event) :
    let r := run x es
    let s := run r.after fs
    run x (es ++ fs) = ⟨s.after,r.issued+s.issued,r.accepted+s.accepted⟩ := by
  induction es generalizing x with
  | nil => simp [run]
  | cons e es ih => simp only [List.cons_append,run,ih,Nat.add_assoc]

end Ghost.HoldCheck

#print axioms Ghost.HoldCheck.atMostOne
#print axioms Ghost.HoldCheck.pruneCredit
#print axioms Ghost.HoldCheck.cost
#print axioms Ghost.HoldCheck.account
#print axioms Ghost.HoldCheck.fromEmpty
#print axioms Ghost.HoldCheck.withoutIssue
#print axioms Ghost.HoldCheck.replayExcluded
#print axioms Ghost.HoldCheck.add
