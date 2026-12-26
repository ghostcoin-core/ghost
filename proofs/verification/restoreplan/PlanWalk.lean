import PlanSchedule

namespace Ghost.RestorePlan

def verifyCandidate (w : Observations) (s : Session) (n p : Nat) : Option Contents := do
  let note ← exchange s .note
  let leaves ← exchange s .coinLeaves
  checked w n p note.answer leaves.answer

def assess (w : Observations) (s : Session) : Verdict :=
  match s.probed with
  | .found n p => match verifyCandidate w s n p with
    | none => .retry (w.tag n,p)
    | some c => .stop (some c)
  | _ => .stop none

theorem candidateVerdict (w : Observations) (r : Search) (n p : Nat) (h : r.outcome = .found n p) :
    verifyCandidate w (assemble w r) n p =
      checked w n p (noteFetch w (.found n p)).answer (leafFetch w (.found n p)).answer := by
  simp [verifyCandidate,(notePair w r).1,(notePair w r).2,h]

theorem fresh (w : Observations) (xs : Skips) (pair : Nat × Nat)
    (retry : assess w (session w xs) = .retry pair) : pair ∉ xs := by
  unfold assess at retry
  cases h : (session w xs).probed with
  | nothing | beyond => simp [h] at retry
  | found n p =>
    rw [h] at retry
    cases hv : verifyCandidate w (session w xs) n p <;> simp [hv] at retry
    subst pair
    exact (selectedReply (w := w) (skipped := xs) h).1

abbrev Source := Nat → Observations

/-- skipped is the ordered suffix added by this call. The Rust vector
    contains the incoming prefix followed by this suffix. -/
def walk (source : Source) : Nat → Nat → Skips → Walk
  | 0, _, _ => ⟨[],none,[]⟩
  | fuel+1, offset, xs =>
    let w := source offset
    let s := session w xs
    match assess w s with
    | .stop verified => ⟨[s],verified,[]⟩
    | .retry pair =>
      let tail := walk source fuel (offset+1) (xs ++ [pair])
      ⟨s :: tail.sessions,tail.verified,pair :: tail.skipped⟩

def restore (source : Source) (limit : Nat) := walk source (sessionLimit limit) 0 []
def Walk.probed (r : Walk) := (r.sessions.getLast?.map Session.probed).getD .nothing

theorem uniqueSkips (source : Source) (fuel offset : Nat) (xs : Skips) (ok : xs.Nodup) :
    (xs ++ (walk source fuel offset xs).skipped).Nodup := by
  induction fuel generalizing offset xs with
  | zero => simpa [walk] using ok
  | succ k ih =>
    rw [walk]
    cases h : assess (source offset) (session (source offset) xs) with
    | stop verified => simpa using ok
    | retry pair =>
      have once : (xs ++ [pair]).Nodup := by
        rw [List.nodup_append]
        exact ⟨ok,by simp,fun a ha b hb => by
          have eq : b = pair := by simpa using hb
          subst b
          exact fun same => fresh _ _ _ h (same ▸ ha)⟩
      simpa using ih (offset+1) _ once

def Bounded (fuel : Nat) (r : Walk) :=
  r.sessions.length ≤ fuel ∧ (0 < fuel → 0 < r.sessions.length) ∧
  ((r.sessions.length = fuel ∧ r.skipped.length = fuel ∧ r.verified = none) ∨
    r.sessions.length = r.skipped.length + 1)

theorem walkBound (source : Source) (fuel offset : Nat) (xs : Skips) :
    Bounded fuel (walk source fuel offset xs) := by
  induction fuel generalizing offset xs with
  | zero => simp [Bounded,walk]
  | succ k ih =>
    rw [walk]
    cases h : assess (source offset) (session (source offset) xs) with
    | stop checked => simp [Bounded]
    | retry pair =>
      have tail := ih (offset+1) (xs ++ [pair])
      simp only [Bounded,List.length_cons] at *
      grind

def Recorded (source : Source) (offset : Nat) (xs : Skips) (r : Walk) : Prop :=
  ∀ j s, r.sessions[j]? = some s →
    s = session (source (offset+j)) (xs ++ r.skipped.take j) ∧
    match r.skipped[j]? with
    | some pair => assess (source (offset+j)) s = .retry pair
    | none => r.sessions.length = j+1 ∧ assess (source (offset+j)) s = .stop r.verified

theorem walkOrder (source : Source) (fuel offset : Nat) (xs : Skips) :
    Recorded source offset xs (walk source fuel offset xs) := by
  induction fuel generalizing offset xs with
  | zero => simp [Recorded,walk]
  | succ k ih =>
    rw [walk]
    cases h : assess (source offset) (session (source offset) xs) with
    | stop verified =>
      intro j s hit
      cases j with
      | zero =>
        simp at hit
        subst s
        simp [h]
      | succ j => simp at hit
    | retry pair =>
      intro j s hit
      cases j with
      | zero =>
        simp at hit
        subst s
        simp [h]
      | succ j =>
        have tail := ih (offset+1) (xs ++ [pair]) j s hit
        rw [show offset+(j+1) = offset+1+j by omega]
        simp only [List.getElem?_cons_succ,List.take_succ_cons,List.length_cons,Nat.succ.injEq]
        simpa using tail

theorem sessionCount (source : Source) (limit : Nat) :
    1 ≤ (restore source limit).sessions.length ∧
    (restore source limit).sessions.length ≤ max limit 1 ∧
    (restore source limit).skipped.Nodup := by
  have h := walkBound source (sessionLimit limit) 0 []
  exact ⟨h.2.1 (by unfold sessionLimit; omega),h.1,uniqueSkips _ _ _ [] (by simp)⟩

theorem sessionAt {source : Source} {limit j : Nat} {s : Session}
    (hit : (restore source limit).sessions[j]? = some s) :
    s = session (source j) ((restore source limit).skipped.take j) ∧
    match (restore source limit).skipped[j]? with
    | some pair => assess (source j) s = .retry pair
    | none => (restore source limit).sessions.length = j+1 ∧
      assess (source j) s = .stop (restore source limit).verified := by
  simpa only [restore,Nat.zero_add,List.nil_append] using walkOrder source (sessionLimit limit) 0 [] j s hit

#print axioms candidateVerdict
#print axioms fresh
#print axioms uniqueSkips
#print axioms walkBound
#print axioms walkOrder
#print axioms sessionCount
#print axioms sessionAt

end Ghost.RestorePlan
