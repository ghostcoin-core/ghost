import Settlement

namespace Ghost.Guard

open Ghost.Escrow
variable {s u : Slot} {w : World} {marker fee : Nat} {later : List Request}

theorem noLaterUse (off : s.active = false) (next : Trace s later u) :
    later = [] ∧ u = s ∧ ∀ r, ¬ enabled u r := by
  obtain ⟨nil, same⟩ := staysClosed off next
  exact ⟨nil, same, closedNoAction (same.symm ▸ off)⟩

theorem payCloses (v : Valid s) (link : ReleaseReads w s)
    (ok : run w = some (paid w))
    (next : Trace (step s (.pay (remaining w))) later u) :
    later = [] ∧ u.paid = s.paid + s.remaining ∧ u.recommitted = s.recommitted ∧
    Cleared u ∧ ∀ r, ¬ enabled u r := by
  obtain ⟨_, _, _, _, p, r, off, post⟩ := retainedRelease v link ok
  obtain ⟨nil, rfl, disabled⟩ := noLaterUse off next
  exact ⟨nil, p, r, post.closed off, disabled⟩

theorem cancelCloses (v : Valid s) (link : ActionReads w s marker fee)
    (ok : run w = some (recommitted w))
    (next : Trace (step (afterDebit s fee) (.recommit (balance w))) later u) :
    later = [] ∧ u.paid = s.paid ∧ u.debits = s.debits + fee ∧
    u.recommitted = s.recommitted + (s.remaining - fee) ∧
    Cleared u ∧ ∀ r, ¬ enabled u r := by
  obtain ⟨_, _, p, d, r, off, post⟩ := retainedCancel v link ok
  obtain ⟨nil, rfl, disabled⟩ := noLaterUse off next
  exact ⟨nil, p, d, r, post.closed off, disabled⟩

end Ghost.Guard

#print axioms Ghost.Guard.noLaterUse
#print axioms Ghost.Guard.payCloses
#print axioms Ghost.Guard.cancelCloses
