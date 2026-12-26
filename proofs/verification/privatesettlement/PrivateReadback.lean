import PrivateEntries

namespace Ghost.PrivateSettlement

open Ghost.Opening (Holder totalOf)
open Ghost.Emission (issued)
open Ghost.NoteStock (balance Change)

-- Read only observable fields. Neither input labels nor change amounts are
-- asserted to have been learned from the public logs.
structure Seen where
  height : Nat
  gas : Nat
  charged : Nat
  burn : Nat
  tip : Nat
  nonce : Nat
  leaves : Nat
  start : Nat
  appends : Nat
  newMarkers : Nat
  balances : List Nat
  incoming : Nat
  outgoing : Nat
  spent : List Nat
  entries : List (Nat × Nat)
  deriving DecidableEq, Repr

def read (keys : List Holder) (payer : Holder) (rs : List Row) (q : Snapshot)
    (r : Row) (u : Snapshot) : Seen :=
  ⟨q.bases.length, cost r.job, paid r.job, loss r.base r.job, gratuity r.base r.job,
    u.nonces payer, u.book.issued.length, q.book.issued.length,
    (delta r.job).appends, (delta r.job).marks, keys.map u.state.accounts,
    u.state.pool.incoming, u.state.pool.outgoing, u.book.markers.reverse,
    positions 0 (events (rs ++ [r]))⟩

def Seen.hidden (s : Seen) := s.incoming - s.outgoing

def Seen.stock (s : Seen) := s.balances.sum + s.hidden

def Seen.check (s : Seen) : Prop :=
  s.charged = s.tip + s.burn ∧ s.start + s.appends = s.leaves ∧
  s.outgoing ≤ s.incoming ∧ s.entries.map Prod.fst = s.spent ∧
  s.spent.Nodup ∧ ∀ entry ∈ s.entries, entry.2 < s.leaves

variable {xs : List Holder} {payer : Holder} {rs ts : List Row} {r : Row}
  {q u : Snapshot} {seen : List Seen}

theorem readCorrect (payer : Holder) (path : Trace xs rs q) (yes : step xs q r = some u) :
    (read xs payer rs q r u).check := by
  have later := path.append yes
  have rule := NoteStock.step path.sound (admitted yes).2.1
  refine ⟨(header yes).2.2,rule.appendCount.symm,?_,(markerOrder later).1,
    (List.reverse_perm _).nodup_iff.mpr later.sound.unique,?_⟩
  · change u.state.pool.outgoing ≤ u.state.pool.incoming
    rw [later.funds]
    exact Nat.le_add_right _ _
  · rintro ⟨k,pos⟩ h
    change pos < u.book.issued.length
    rw [← (markerOrder later).2]
    simpa using (inRange 0 h).2

theorem readStock (payer : Holder) (keys : xs.Nodup) (path : Trace xs rs q)
    (yes : step xs q r = some u) :
    (read xs payer rs q r u).stock + burns (rs ++ [r]) = issued .fast (rs.length + 1) := by
  have later := path.append yes
  unfold Seen.stock Seen.hidden read
  simp only [later.funds,Nat.add_sub_cancel_left]
  simpa [totalOf] using later.stock keys

def view (xs : List Holder) (payer : Holder) : List Row → Snapshot → List Row → Option (List Seen)
  | _, _, [] => some []
  | rs, q, r :: ts => do
    let u ← step xs q r
    let tail ← view xs payer (rs ++ [r]) u ts
    return read xs payer rs q r u :: tail

theorem complete (ok : view xs payer rs q ts = some seen) :
    ∃ u, execute xs q ts = some u ∧ seen.length = ts.length := by
  induction ts generalizing rs q seen with
  | nil => cases ok; exact ⟨q,rfl,rfl⟩
  | cons r ts ih =>
    rw [view] at ok
    cases h : step xs q r with
    | none => simp [h] at ok
    | some t =>
      cases obs : view xs payer (rs ++ [r]) t ts with
      | none => simp [h,obs] at ok
      | some tail =>
        simp [h,obs] at ok
        cases ok
        obtain ⟨u,exec,len⟩ := ih obs
        exact ⟨u,by simp [execute,h,exec],congrArg Nat.succ len⟩

theorem allRead (path : Trace xs rs q) (ok : view xs payer rs q ts = some seen) :
    ∀ x ∈ seen, x.check := by
  induction ts generalizing rs q seen with
  | nil => cases ok; simp
  | cons r ts ih =>
    rw [view] at ok
    cases h : step xs q r with
    | none => simp [h] at ok
    | some t =>
      cases obs : view xs payer (rs ++ [r]) t ts with
      | none => simp [h,obs] at ok
      | some tail =>
        simp [h,obs] at ok
        cases ok
        exact List.forall_mem_cons.mpr ⟨readCorrect _ path h,ih (path.append h) obs⟩

theorem firstReads (ok : view xs payer [] q (rs ++ ts) = some seen) :
    view xs payer [] q rs = some (seen.take rs.length) := by
  generalize eq : ([] : List Row) = pre at ok ⊢
  clear eq
  induction rs generalizing pre q seen with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append,view] at ok
    cases h : step xs q r with
    | none => simp [h] at ok
    | some t =>
      cases obs : view xs payer (pre ++ [r]) t (rs ++ ts) with
      | none => simp [h,obs] at ok
      | some tail =>
        simp [h,obs] at ok
        cases ok
        simp [view,h,ih _ obs]

#print axioms readCorrect
#print axioms readStock
#print axioms complete
#print axioms allRead
#print axioms firstReads

end Ghost.PrivateSettlement
