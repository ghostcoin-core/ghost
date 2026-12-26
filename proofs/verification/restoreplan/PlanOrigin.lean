import PlanBounds
import PlanResult

namespace Ghost.RestorePlan

theorem routes :
    plan.map Shape.database =
      List.replicate 22 .lookupHints ++
        [.notes,.coinLeaves,.coinPages,.markerHints,.markerLeaves,.markerPages,
         .lookupLeaves,.lookupPages,.hintOverflow] := by decide

theorem firstMissing (w : Observations) (xs : Skips) :
    (session w xs).probed = .nothing ↔
    select (realProbe w 0 0).answer (w.tag 0) xs = none := by
  change (search (ask w xs)).outcome = .nothing ↔ _
  unfold search
  cases h : ask w xs 0 0 with
  | none =>
    simp only [Search.add]
    simpa [ask] using h
  | some p =>
    have nonempty : select (realProbe w 0 0).answer (w.tag 0) xs ≠ none := by
      intro no
      simp [ask,no] at h
    rcases doubleWindow (ask w xs) (hopBits+1) 1 0 p 1 (by decide) with beyond|⟨n,q,found,_⟩
    · simp [Search.add,beyond,nonempty]
    · simp [Search.add,found,nonempty]

/-- Membership of a result in the actual exchange transcript. Neither
    membership nor a successful note check authenticates the hint table. -/
theorem selectedInSession {w : Observations} {xs : Skips} {n p : Nat}
    (hit : (session w xs).probed = .found n p) :
    n ≤ 1023 ∧ (w.tag n,p) ∉ xs ∧
    ∃ slot hints h, slot < 22 ∧
      (session w xs).exchanges[slot]? = some (realProbe w slot n) ∧
      (realProbe w slot n).answer = .hints hints ∧ h ∈ hints ∧
      h.tag = w.tag n ∧ h.position = p ∧
      ∀ y ∈ hints, y.tag = w.tag n → (w.tag n,y.position) ∉ xs → p ≤ y.position := by
  obtain ⟨fresh,slot,hints,h,bound,step,reply,mem,tag,pos,best⟩ :=
    selectedReply (w := w) (skipped := xs) hit
  refine ⟨foundBound (ask := ask w xs) hit,fresh,slot,hints,h,bound,?_,reply,mem,tag,pos,best⟩
  unfold session assemble
  rw [List.getElem?_append_left (by rw [probeLength]; exact bound)]
  exact step

theorem verifiedOrigin {source : Source} {limit : Nat} {c : Contents}
    (ok : (restore source limit).verified = some c) :
    let r := restore source limit
    let w := source r.skipped.length
    ∃ n p slot s, r.sessions.getLast? = some s ∧ r.probed = .found n p ∧ n ≤ 1023 ∧
      (w.tag n,p) ∉ r.skipped ∧ slot < 22 ∧
      s.exchanges[slot]? = some (realProbe w slot n) ∧
      exchange s .note = some (noteFetch w (.found n p)) ∧
      exchange s .coinLeaves = some (leafFetch w (.found n p)) ∧
      MatchesNote w n p (noteFetch w (.found n p)).answer
        (leafFetch w (.found n p)).answer c (w.commitment c) := by
  obtain ⟨j,s,n,p,hit,skips,length,found,checked⟩ := acceptedLast ok
  subst j
  have last : (restore source limit).sessions.getLast? = some s := by
    rw [List.getLast?_eq_getElem?,length,Nat.add_sub_cancel]
    exact hit
  have probed : s.probed = .found n p := by simpa [Walk.probed,last] using found
  have realized := (sessionAt hit).1
  rw [List.take_length] at realized
  subst s
  obtain ⟨bound,fresh,slot,_,_,used,real,_⟩ := selectedInSession probed
  have actions := notePair (source (restore source limit).skipped.length)
    (search (ask (source (restore source limit).skipped.length) (restore source limit).skipped))
  change (search _).outcome = _ at probed
  rw [probed] at actions
  exact ⟨n,p,slot,_,last,found,bound,fresh,used,real,actions.1,actions.2,checked⟩

#print axioms routes
#print axioms firstMissing
#print axioms selectedInSession
#print axioms verifiedOrigin

end Ghost.RestorePlan
