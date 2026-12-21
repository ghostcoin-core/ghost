import DeadlineQueue

namespace Ghost.HoldCheck

def early (d : Nat) : Event → Prop
  | .cleanup n | .request n _ => n < d
  | .reply .. => True

theorem usedBeforeExpiry (d : Nat) (e : Event) (h : early d e) :
    applyEvent (some ⟨d,true⟩) e = ⟨some ⟨d,true⟩,0,0⟩ := by
  cases e with
  | cleanup n =>
    change n < d at h
    simp [applyEvent,prune,Option.filter,h]
  | request n t =>
    change n < d at h
    simp [applyEvent,liveUntouched h]
  | reply c v a b => cases c <;> simp [applyEvent,verify,check]

theorem frozen (d : Nat) (es : List Event) (h : ∀ e ∈ es, early d e) :
    run (some ⟨d,true⟩) es = ⟨some ⟨d,true⟩,0,0⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have keep := usedBeforeExpiry d e (h _ List.mem_cons_self)
    have more := ih (fun f m => h f (List.mem_cons_of_mem _ m))
    simp only [run,keep,more,Nat.add_zero]

theorem staysConsumed {c v s t x} (ok : (verify c v s t x).1 = .accepted) :
    ∃ d, x = some ⟨d,false⟩ ∧ s < d ∧ t < d ∧
      ∀ es, (∀ e ∈ es, early d e) → run (verify c v s t x).2 es = ⟨some ⟨d,true⟩,0,0⟩ := by
  obtain ⟨d,before,after,start,finish⟩ := consume ok
  refine ⟨d,before,start,finish,?_⟩
  rw [after]
  exact frozen d

theorem finishRequired {x s t d} (was : x = some ⟨d,false⟩) (live : s < d) (late : d ≤ t) :
    verify true true s t x = (.expired,x) := by
  simp [was,verify,check,Nat.not_le_of_lt live,late]

theorem retry {x s t v} (bad : (verify true v s t x).1 ≠ .accepted)
    (live : check t x = .openNow) : check t (verify true v s t x).2 = .openNow := by
  rw [refused bad,live]

theorem newWindow {n l x} (fresh : (issue n l x).1 = true) (a b : Nat) :
    (verify true true a b (issue n l x).2).1 = .accepted ↔
      a < n+l ∧ a < maxTime ∧ b < n+l ∧ b < maxTime := by
  rw [verifyIff,issued fresh]
  simp [before,and_assoc]

theorem expiryNeverRenews {x a d} (old : x = some ⟨d,false⟩) (expired : d ≤ a) :
    ∀ b, a ≤ b → check b x = .expired := by
  intro b le
  simp [old,check,Nat.le_trans expired le]

theorem trackedInsert {q c d t} (empty : records c none q) (bound : ∀ e ∈ q, e.1 ≤ t)
    {qs : Queue} (inserted : qs.Perm ((d,c) :: q)) :
    records c (some ⟨d,false⟩) qs ∧ ∀ e ∈ qs, e.1 ≤ max t d := by
  constructor
  · intro i
    rw [inserted.mem_iff,List.mem_cons,empty]
    simp [eq_comm]
  intro e mem
  rcases List.mem_cons.mp (inserted.mem_iff.mp mem) with rfl|m
  · exact Nat.le_max_right _ _
  exact Nat.le_trans (bound e m) (Nat.le_max_left _ _)

end Ghost.HoldCheck

#print axioms Ghost.HoldCheck.usedBeforeExpiry
#print axioms Ghost.HoldCheck.frozen
#print axioms Ghost.HoldCheck.staysConsumed
#print axioms Ghost.HoldCheck.finishRequired
#print axioms Ghost.HoldCheck.retry
#print axioms Ghost.HoldCheck.newWindow
#print axioms Ghost.HoldCheck.expiryNeverRenews
#print axioms Ghost.HoldCheck.trackedInsert
