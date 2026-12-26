import TotalRun

namespace Ghost.TotalWords

/-- Empty-account cleanup is allowed to drop the account only if its
    nonce is zero. This model leaves balance and code eligibility open. -/
def protectedStore (s : Store) : Prop :=
  (atAccount s).nonce = 0 → book s = book none

def cleaned (s : Store) (eligible : Bool) : Store :=
  if eligible ∧ (atAccount s).nonce = 0 then none else s

theorem afterAdd {s : Store} {i : Limb} {v : Counter} {a : Account}
    (ok : addTotal s i v = some a) : protectedStore (some a) := by
  intro zero
  change a.nonce = 0 at zero
  have n := (addOk s i v a ok).2.1
  omega

theorem afterSub {s : Store} {v : Counter} {a : Account}
    (before : protectedStore s) (ok : subTotal s totalEscrow v = some a) :
    protectedStore (some a) := by
  intro zero
  change a.nonce = 0 at zero
  have n := (subOk _ _ _ _ ok).2.1
  have old := before (n ▸ zero)
  have eq := takeResult s v
  rw [ok, Option.map_some, old, ideal, initial] at eq
  split at eq
  · have same := Option.some.inj eq
    rw [initial, same, Nat.zero_sub]
  · cases eq

theorem afterAction (s : Store) (p : Posting) (a : Account)
    (before : protectedStore s) (ok : action s p = some a) :
    protectedStore (some a) := by
  cases p <;> simp only [action] at ok
  · exact afterAdd ok
  · exact afterAdd ok
  · exact afterAdd ok
  · exact afterSub before ok

theorem afterProgram (s t : Store) (ps : List Posting)
    (before : protectedStore s) (ok : execute s ps = some t) : protectedStore t := by
  induction ps generalizing s with
  | nil => cases ok; exact before
  | cons p ps ih =>
    obtain ⟨a, good, more⟩ := Option.bind_eq_some_iff.mp ok
    exact ih _ (afterAction s p a before good) more

theorem afterCleanup (s : Store) (eligible : Bool) (h : protectedStore s) :
    book (cleaned s eligible) = book s := by
  unfold cleaned
  split
  · rename_i ok
    exact (h ok.2).symm
  · rfl

theorem settledCleanup (s : Store) (ps : List Posting) (keep eligible : Bool)
    (before : protectedStore s) :
    book (cleaned (settle keep s ps) eligible) =
      if keep then (ledger (book s) ps).getD (book s) else book s := by
  rw [← settledResult]
  apply afterCleanup
  unfold settle
  split
  · cases ok : execute s ps with
    | none => exact before
    | some a => exact afterProgram s a ps before ok
  · exact before

#print axioms afterAdd
#print axioms afterSub
#print axioms afterAction
#print axioms afterProgram
#print axioms afterCleanup
#print axioms settledCleanup

end Ghost.TotalWords
