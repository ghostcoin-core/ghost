import Std

namespace Ghost.HoldCheck

def maxTime : Nat := 2^64 - 1
def deadline (now life : Nat) := min (now + life) maxTime

structure Entry where
  expires : Nat
  used : Bool
  deriving DecidableEq

inductive Answer where
  | unknown | used | expired | openNow | invalid | accepted | stale
  deriving DecidableEq, Repr

def check (now : Nat) : Option Entry → Answer
  | none => .unknown
  | some e => if e.used then .used else if now ≥ e.expires then .expired else .openNow

def prune (now : Nat) (slot : Option Entry) := slot.filter (fun e => now < e.expires)

def issue (now life : Nat) (slot : Option Entry) : Bool × Option Entry :=
  match prune now slot with
  | none => (true,some ⟨deadline now life,false⟩)
  | some e => (false,some e)

def verify (current valid : Bool) (start finish : Nat) (slot : Option Entry) : Answer × Option Entry :=
  if !current then (.stale,slot)
  else if check start slot != .openNow then (check start slot,slot)
  else if !valid then (.invalid,slot)
  else if check finish slot != .openNow then (check finish slot,slot)
  else (.accepted,slot.map fun e => {e with used := true})

theorem saturated (s t : Nat) (h : s ≤ maxTime) :
    s ≤ deadline s t ∧ deadline s t ≤ maxTime ∧ deadline s t ≤ s + t ∧
      (deadline s t = maxTime ↔ maxTime ≤ s + t) := by
  unfold deadline
  omega

theorem before (start life now : Nat) :
    now < deadline start life ↔ now < start + life ∧ now < maxTime := by
  unfold deadline
  omega

variable {x : Option Entry} {now life start finish d : Nat} {current valid : Bool}

theorem openIff : check now x = .openNow ↔ ∃ d, x = some ⟨d,false⟩ ∧ now < d := by
  rcases x with _|⟨d,_|_⟩ <;> simp [check]

theorem cannotAccept (now : Nat) (x : Option Entry) : check now x ≠ .accepted := by
  rcases x with _|⟨d,_|_⟩ <;> simp [check]
  split <;> decide

theorem issueIff :
    (issue now life x).1 = true ↔ x = none ∨ ∃ d u, x = some ⟨d,u⟩ ∧ d ≤ now := by
  rcases x with _|⟨d,u⟩
  · simp [issue,prune]
  · by_cases h : now < d <;> simp [issue,prune,Option.filter,h] <;> omega

theorem liveUntouched {u : Bool} (h : now < d) :
    issue now life (some ⟨d,u⟩) = (false,some ⟨d,u⟩) := by
  simp [issue,prune,Option.filter,h]

theorem issued (ok : (issue now life x).1 = true) :
    (issue now life x).2 = some ⟨deadline now life,false⟩ := by
  unfold issue at *
  split <;> simp_all

theorem verifyIff :
    (verify current valid start finish x).1 = .accepted ↔
    current = true ∧ valid = true ∧ ∃ d, x = some ⟨d,false⟩ ∧ start < d ∧ finish < d := by
  have c : (verify current valid start finish x).1 = .accepted ↔
      current = true ∧ valid = true ∧ check start x = .openNow ∧ check finish x = .openNow := by
    cases current <;> cases valid <;>
      by_cases a : check start x = .openNow <;>
      by_cases b : check finish x = .openNow <;>
      simp [verify,a,b,cannotAccept]
  rw [c,openIff,openIff]
  constructor
  · rintro ⟨h,v,⟨e,rfl,s⟩,⟨d,eq,f⟩⟩
    cases eq
    exact ⟨h,v,_,rfl,s,f⟩
  · rintro ⟨h,v,e,rfl,s,f⟩
    exact ⟨h,v,⟨_,rfl,s⟩,_,rfl,f⟩

theorem consume (ok : (verify current valid start finish x).1 = .accepted) :
    ∃ d, x = some ⟨d,false⟩ ∧ (verify current valid start finish x).2 = some ⟨d,true⟩ ∧
      start < d ∧ finish < d := by
  obtain ⟨rfl,rfl,e,rfl,s,f⟩ := verifyIff.mp ok
  exact ⟨_,rfl,by simp [verify,check,Nat.not_le_of_lt s,Nat.not_le_of_lt f],s,f⟩

theorem refused (h : (verify current valid start finish x).1 ≠ .accepted) :
    (verify current valid start finish x).2 = x := by
  unfold verify at *
  repeat' first | rfl | split at * | exact False.elim (h rfl)

end Ghost.HoldCheck

#print axioms Ghost.HoldCheck.saturated
#print axioms Ghost.HoldCheck.before
#print axioms Ghost.HoldCheck.openIff
#print axioms Ghost.HoldCheck.cannotAccept
#print axioms Ghost.HoldCheck.issueIff
#print axioms Ghost.HoldCheck.liveUntouched
#print axioms Ghost.HoldCheck.issued
#print axioms Ghost.HoldCheck.verifyIff
#print axioms Ghost.HoldCheck.consume
#print axioms Ghost.HoldCheck.refused
