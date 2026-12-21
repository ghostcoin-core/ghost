import SnapshotCount

namespace Ghost.Quota

def Configured (m : Nat) := reserve < m ∧ m ≤ maximum

instance (m : Nat) : Decidable (Configured m) := by unfold Configured; infer_instance

def room (m : Nat) := (m-reserve)*1024/perRecord

inductive Setting where
  | off
  | invalid
  | on (limit : Nat)
  deriving DecidableEq

def startup (moduleEnabled : Bool) (m : Nat) :=
  if m = 0 then Setting.off
  else if moduleEnabled ∧ Configured m then .on (room m)
  else .invalid

theorem defaultOff (moduleEnabled : Bool) : startup moduleEnabled 0 = .off := by rfl

theorem optIn (moduleEnabled : Bool) (m count : Nat) :
    startup moduleEnabled m = .on count ↔
      moduleEnabled ∧ Configured m ∧ count = room m := by
  unfold startup Configured reserve
  by_cases zero : m = 0
  · simp [zero]
  · rw [if_neg zero]
    by_cases valid : moduleEnabled = true ∧ 64 < m ∧ m ≤ maximum
    · rw [if_pos valid]
      simp [valid.1, valid.2.1, valid.2.2,eq_comm]
    · rw [if_neg valid]
      simp only [reduceCtorEq,false_iff]
      exact fun h => valid ⟨h.1,h.2.1⟩

variable {m n k : Nat}

theorem budgetWord (ok : Configured m) :
    reserve < m ∧ (m-reserve)*1024 < 2^64 ∧ 10 ≤ room m ∧
    room m ≤ 11184128 ∧ room m < capacity := by
  have cap := production.1
  unfold Configured at ok
  unfold room perRecord
  unfold reserve maximum at *
  omega

theorem fits (ok : Configured m) :
    n ≤ room m ↔ reserve*1024 + n*perRecord ≤ m*1024 := by
  unfold Configured at ok
  unfold room perRecord
  omega

theorem maximal (ok : Configured m) :
    reserve*1024 + room m*perRecord ≤ m*1024 ∧
    m*1024 < reserve*1024 + (room m+1)*perRecord := by
  exact ⟨(fits ok).mp (Nat.le_refl _),
    Nat.lt_of_not_ge (fun le => Nat.not_succ_le_self _ ((fits ok).mpr le))⟩

-- Error and oversized counters both stop the loop before the next kind.
def consume : Nat → List (Option Nat) → Option Nat
  | left, [] => some left
  | _, none::_ => none
  | left, some n::tail =>
    if n > left ∨ n ≥ capacity then none else consume (left-n) tail

def admit (m : Nat) (reads : List (Option Nat)) : Option Nat :=
  if Configured m then consume (room m) reads else none

theorem total (values : List Nat) (left : Nat) (small : left < capacity) :
    consume left (values.map some) =
      if values.sum ≤ left then some (left-values.sum) else none := by
  induction values generalizing left with
  | nil => simp [consume]
  | cons n tail ih =>
    simp only [List.map_cons,List.sum_cons,consume]
    split
    · rw [if_neg (by omega)]
    · rw [ih (left-n) (by omega)]
      split <;> split <;> first | rfl | congr 1; omega | omega

theorem failClosed (before after : List (Option Nat)) (left : Nat) :
    consume left (before ++ none::after) = none := by
  induction before generalizing left with
  | nil => rfl
  | cons x tail ih =>
    cases x with
    | none => rfl
    | some n => simp only [List.cons_append,consume]; split <;> first | rfl | apply ih

theorem rejectUnreadable (m : Nat) (before after : List (Option Nat)) :
    admit m (before ++ none::after) = none := by
  unfold admit
  split <;> first | exact failClosed .. | rfl

theorem remaining (ok : Configured m) (values : List Nat) :
    admit m (values.map some) =
      if reserve*1024 + values.sum*perRecord ≤ m*1024
      then some (room m-values.sum) else none := by
  unfold admit
  rw [if_pos ok,total values _ (budgetWord ok).2.2.2.2]
  simp only [← fits ok]

theorem exactly (m : Nat) (values : List Nat) :
    (admit m (values.map some)).isSome ↔
    Configured m ∧ reserve*1024 + values.sum*perRecord ≤ m*1024 := by
  by_cases ok : Configured m
  · rw [remaining ok]
    split <;> simp_all
  · simp [admit,ok]

theorem contained (values : List Nat) (mem : n ∈ values) : n ≤ values.sum := by
  induction values with
  | nil => simp at mem
  | cons x tail ih =>
    simp only [List.mem_cons] at mem
    rw [List.sum_cons]
    rcases mem with same | later
    · omega
    · have := ih later
      omega

theorem rejectFull (m : Nat) (values : List Nat) (member : n ∈ values)
    (full : capacity ≤ n) : admit m (values.map some) = none := by
  by_cases ok : Configured m
  · have cap := (budgetWord ok).2.2.2.2
    have large : n ≤ values.sum := contained values member
    rw [remaining ok,if_neg (fun le => by have := (fits ok).mpr le; omega)]
  · simp [admit,ok]

theorem safeSub (left : Nat) (legal : left ≤ room m) (ok : Configured m)
    (take : ¬(n > left ∨ n ≥ capacity)) :
    n ≤ left ∧ left-n+n = left ∧ left-n ≤ room m ∧ left-n < 2^64 := by
  have := budgetWord ok
  omega

theorem four (a b c d : Reader) (height w x y z : Nat)
    (pa : Prefix a height w) (pb : Prefix b height x)
    (pc : Prefix c height y) (pd : Prefix d height z)
    (wa : w ≤ capacity) (xb : x ≤ capacity) (yc : y ≤ capacity) (zd : z ≤ capacity) :
    (admit m [(countAt a height).count,(countAt b height).count,
              (countAt c height).count,(countAt d height).count]).isSome ↔
    Configured m ∧ reserve*1024 + (w+x+y+z)*perRecord ≤ m*1024 := by
  rw [counts pa wa,counts pb xb,counts pc yc,counts pd zd]
  simpa [Nat.add_assoc] using exactly m [w,x,y,z]

end Ghost.Quota

#print axioms Ghost.Quota.defaultOff
#print axioms Ghost.Quota.optIn
#print axioms Ghost.Quota.budgetWord
#print axioms Ghost.Quota.fits
#print axioms Ghost.Quota.maximal
#print axioms Ghost.Quota.total
#print axioms Ghost.Quota.failClosed
#print axioms Ghost.Quota.rejectUnreadable
#print axioms Ghost.Quota.remaining
#print axioms Ghost.Quota.exactly
#print axioms Ghost.Quota.contained
#print axioms Ghost.Quota.rejectFull
#print axioms Ghost.Quota.safeSub
#print axioms Ghost.Quota.four
