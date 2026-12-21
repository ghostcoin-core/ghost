import CandidateTest

namespace Ghost.Expand
open Ghost.Hint

def complete (n : Int) : Int := if n = 256 then 1 else 0
def State (n b : Int) := 0 ≤ n ∧ n ≤ 256 ∧ b = complete n

variable {d : Cells} {n b : Int}

theorem start : State 0 0 := by unfold State complete; decide

theorem State.binary (s : State n b) : isBit b := by
  rw [s.2.2]
  unfold isBit complete
  split <;> omega

theorem State.openIff (s : State n b) : b = 0 ↔ n < 256 := by
  have hi := s.2.1
  rw [s.2.2]
  unfold complete
  split <;> omega

theorem State.doneIff (s : State n b) : b = 1 ↔ n = 256 := by
  rw [s.2.2]
  unfold complete
  split <;> omega

theorem lastIndex (ok : Correct d n b) (s : State n b) :
    d.endBit = if n = 255 then 1 else 0 := by
  have fit := ok.fields.endBit
  unfold inField modulus at fit
  split
  · rename_i eq
    have test := ok.equations.lastOne
    rw [eq,Int.sub_self,Int.zero_mul,Int.add_zero] at test
    unfold modulus at test
    omega
  · have test := fieldProduct ok.equations.lastZero
    have lo := s.1
    have hi := s.2.1
    unfold modulus at test
    omega

theorem closed (ok : Correct d n 1) : d.act = 0 ∧ d.after = 1 := by
  have none := takeWhileOpen ok (Or.inr rfl)
  have off : d.act = 0 := by simpa using none
  have e := ok.equations.update
  rw [off,Int.zero_mul,Int.sub_zero] at e
  exact ⟨off,sameResidue ok.fields.after (by unfold inField modulus; decide) e⟩

theorem selected (ok : Correct d n b) (s : State n b) :
    d.act = if value d < cutoff ∧ n < 256 then 1 else 0 := by
  rw [takeWhileOpen ok s.binary]
  simp only [s.openIff]

theorem flagStep (ok : Correct d n b) (s : State n b) :
    d.after = b + (if n = 255 then d.act else 0) := by
  have e := ok.equations.update
  rw [lastIndex ok s] at e
  have a := actionBit ok s.binary
  have old := s.binary
  have new : isBit d.after := bitRange ok.fields.after ok.equations.finished
  unfold isBit at *
  unfold modulus at e
  split at e <;> simp only [Int.mul_one,Int.mul_zero] at e <;> split <;> omega

theorem nextState (ok : Correct d n b) (s : State n b) :
    State (n+d.act) d.after := by
  have flag := flagStep ok s
  have choice := selected ok s
  have bounds := s
  unfold State complete at bounds ⊢
  split at choice <;> split at flag <;> split at bounds <;> split <;> omega

theorem stutter (ok : Correct d n b) (s : State n b) (skip : 256 ≤ n ∨ cutoff ≤ value d) :
    n+d.act = n ∧ d.after = b := by
  have no : d.act = 0 := by rw [selected ok s]; split <;> omega
  rw [flagStep ok s,no]
  simp

theorem accept (ok : Correct d n b) (s : State n b) (room : n < 256) (valid : value d < cutoff) :
    d.act = 1 ∧ d.after = complete (n+1) := by
  have yes : d.act = 1 := by rw [selected ok s,if_pos ⟨valid,room⟩]
  have next := nextState ok s
  rw [yes] at next
  exact ⟨yes,next.2.2⟩

end Ghost.Expand

#print axioms Ghost.Expand.start
#print axioms Ghost.Expand.State.binary
#print axioms Ghost.Expand.State.openIff
#print axioms Ghost.Expand.State.doneIff
#print axioms Ghost.Expand.lastIndex
#print axioms Ghost.Expand.closed
#print axioms Ghost.Expand.selected
#print axioms Ghost.Expand.flagStep
#print axioms Ghost.Expand.nextState
#print axioms Ghost.Expand.stutter
#print axioms Ghost.Expand.accept
