import NoteStock

namespace Ghost.NoteStock

inductive Change where
  | idle
  | add (note : Note)
  | spend (input marker out fee : Nat) (rest : Note)
  deriving DecidableEq, Repr

def Change.gain : Change → Nat
  | .add n => n.amount
  | _ => 0

def Change.cost : Change → Nat
  | .spend _ _ out fee _ => out + fee
  | _ => 0

def Change.appends : Change → Nat
  | .idle => 0
  | _ => 1

def Change.marks : Change → Nat
  | .spend .. => 1
  | _ => 0

def edit (b : Book) : Change → Option Book
  | .idle => some b
  | .add n => if n.label ∉ b.issued then some (deposit b n) else none
  | .spend i k out fee r =>
    match takeNote i b.live with
    | none => none
    | some (n,rest) =>
      if k ∉ b.markers ∧ r.label ∉ b.issued ∧ n.amount = out + fee + r.amount
      then some (replace b i k r rest) else none

structure Transition (b c : Book) (d : Change) : Prop where
  valid : Sound c
  exactValue : balance b.live + d.gain = balance c.live + d.cost
  appendCount : c.issued.length = b.issued.length + d.appends
  markerCount : c.markers.length = b.markers.length + d.marks
  retained : ∀ x, x ∈ b.used → x ∈ c.used
  remembered : ∀ k, k ∈ b.markers → k ∈ c.markers
  earlier : ∀ n, n ∈ b.issued → n ∈ c.issued

variable {b c : Book} {i k out fee : Nat} {r : Note} {d : Change}

theorem accepted (yes : edit b (.spend i k out fee r) = some c) :
    ∃ n rest, takeNote i b.live = some (n,rest) ∧ k ∉ b.markers ∧
      r.label ∉ b.issued ∧ n.amount = out + fee + r.amount ∧
      c = replace b i k r rest := by
  rw [edit] at yes
  split at yes
  · contradiction
  next n rest pick =>
    split at yes
    next ok =>
      cases yes
      exact ⟨n,rest,pick,ok.1,ok.2.1,ok.2.2,rfl⟩
    · contradiction

theorem step (ok : Sound b) (yes : edit b d = some c) : Transition b c d := by
  cases d with
  | idle =>
    cases yes
    exact ⟨ok,rfl,rfl,rfl,fun _ p => p,fun _ p => p,fun _ p => p⟩
  | add n =>
    rw [edit] at yes
    split at yes
    next fresh =>
      cases yes
      refine ⟨soundDeposit ok fresh,?_,rfl,rfl,fun _ p => p,fun _ p => p,
        fun _ p => List.mem_cons_of_mem _ p⟩
      simp [deposit, balance, Change.cost, Change.gain, Nat.add_comm]
    · contradiction
  | spend i k out fee r =>
    obtain ⟨n,rest,pick,unseen,fresh,split,rfl⟩ := accepted yes
    refine ⟨soundReplace ok pick fresh unseen,?_,rfl,rfl,
      fun _ p => List.mem_cons_of_mem _ p,fun _ p => List.mem_cons_of_mem _ p,
      fun _ p => List.mem_cons_of_mem _ p⟩
    have eq := (ends pick).2
    simp only [Change.cost,Change.gain,replace,balance,List.map_cons,List.sum_cons] at *
    omega

theorem covered (ok : Sound b) (yes : edit b d = some c) :
    d.cost ≤ balance b.live + d.gain := by
  rw [(step ok yes).exactValue]
  exact Nat.le_add_left _ _

theorem noReplay (ok : Sound b) (spent : i ∈ b.used) :
    edit b (.spend i k out fee r) = none := by
  simp [edit,noReuse ok spent]

theorem markerTaken (spent : k ∈ b.markers) :
    edit b (.spend i k out fee r) = none := by
  rw [edit]
  split
  · rfl
  · simp [spent]

theorem recorded (yes : edit b (.spend i k out fee r) = some c) :
    i ∈ c.used ∧ k ∈ c.markers ∧ r ∈ c.live := by
  obtain ⟨n,rest,_,_,_,_,rfl⟩ := accepted yes
  simp [replace]

theorem consumesInput (ok : Sound b) (yes : edit b (.spend i k out fee r) = some c) :
    i ∈ b.live.map Note.label ∧ i ∉ c.live.map Note.label := by
  obtain ⟨n,rest,pick,_⟩ := accepted yes
  exact ⟨(ends pick).1,absent (step ok yes).valid (recorded yes).1⟩

#print axioms accepted
#print axioms step
#print axioms covered
#print axioms noReplay
#print axioms markerTaken
#print axioms recorded
#print axioms consumesInput

end Ghost.NoteStock
