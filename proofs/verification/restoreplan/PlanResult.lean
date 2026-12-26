import PlanWalk
import PlanCoverage

namespace Ghost.RestorePlan

def intended (e : Exchange) : Option Nat :=
  if e.padding then none else some e.request.record

theorem intendedSend (w : Observations) (slot : Nat) (kind : Kind) (p : Option Nat) :
    intended (send w slot kind p) = p := by cases p <;> rfl

theorem indices (w : Observations) (o : Outcome) :
    (follow w o).map intended =
      [position o,(position o).map (· / 64),(position o).map (· / 4096),
       (marker w o).map (fun m => markRecord m w.markerBuckets),
       (setPosition w o).map (· / 64),(setPosition w o).map (· / 4096),
       (absentLow w o).map (· / 64),(absentLow w o).map (· / 4096),
       some (tagRecord (w.tag 0) w.overflowBuckets)] := by
  simp only [follow,noteFetch,leafFetch,markFetch,List.map_cons,List.map_nil,intendedSend,mini,page]

theorem leafAddress (p : Nat) :
    leafIndex p < 64 ∧ p = (p / page) * page + ((p / mini) % 64) * mini + leafIndex p := by
  unfold leafIndex mini page
  omega

theorem absentPredecessor {w : Observations} {idx : Nat}
    (selected : absentLow w .nothing = some idx) :
    ∃ xs x, (realProbe w 0 0).answer = .hints xs ∧ x ∈ xs ∧ x.index = idx ∧
      x.tag < w.tag 0 ∧ ∀ y ∈ xs, y.tag < w.tag 0 → y.tag ≤ x.tag := by
  simp only [absentLow,Option.map_eq_some_iff] at selected
  obtain ⟨x,h,rfl⟩ := selected
  cases data : (realProbe w 0 0).answer <;> rw [data] at h <;> try contradiction
  rename_i xs
  obtain ⟨mem,lo,best⟩ := predecessorBest h
  exact ⟨xs,x,rfl,mem,rfl,lo,best⟩

theorem skippedPrefix {source : Source} {limit j : Nat} {s : Session}
    (hit : (restore source limit).sessions[j]? = some s)
    (more : j+1 < (restore source limit).sessions.length) :
    ∃ n p, s.probed = .found n p ∧ verifyCandidate (source j) s n p = none ∧
      (restore source limit).skipped[j]? = some ((source j).tag n,p) := by
  have decision := (sessionAt hit).2
  cases h : (restore source limit).skipped[j]? <;> rw [h] at decision
  · have e := decision.1
    omega
  · simp only at decision
    unfold assess at decision
    split at decision
    · rename_i n p np
      cases result : verifyCandidate (source j) s n p <;> simp [result] at decision
      exact ⟨n,p,np,result,congrArg some decision.symm⟩
    · contradiction

theorem exhausted {source : Source} {limit : Nat}
    (allFailed : (restore source limit).sessions.length = (restore source limit).skipped.length) :
    (restore source limit).sessions.length = max limit 1 ∧
    (restore source limit).verified = none := by
  have bounds : Bounded (sessionLimit limit) (restore source limit) := walkBound _ _ _ _
  rcases bounds.2.2 with h|h
  · exact ⟨h.1,h.2.2⟩
  · omega

theorem acceptedLast {source : Source} {limit : Nat} {c : Contents}
    (ok : (restore source limit).verified = some c) :
    ∃ j s n p, (restore source limit).sessions[j]? = some s ∧
      (restore source limit).skipped.length = j ∧ (restore source limit).sessions.length = j+1 ∧
      (restore source limit).probed = .found n p ∧
      MatchesNote (source j) n p (noteFetch (source j) (.found n p)).answer
        (leafFetch (source j) (.found n p)).answer c ((source j).commitment c) := by
  let r := restore source limit
  let j := r.skipped.length
  have bound : Bounded (sessionLimit limit) r := walkBound _ _ _ _
  have length : r.sessions.length = j+1 := by
    rcases bound.2.2 with h|h
    · exact False.elim (by have eq := h.2.2; rw [show r.verified = some c from ok] at eq; contradiction)
    · exact h
  have lt : j < r.sessions.length := by omega
  let s := r.sessions[j]
  have hit : (restore source limit).sessions[j]? = some s := List.getElem?_eq_getElem lt
  have last : (restore source limit).probed = s.probed := by
    change (r.sessions.getLast?.map Session.probed).getD .nothing = _
    rw [List.getLast?_eq_getElem?,length,Nat.add_sub_cancel]
    rw [show r.sessions[j]? = some s from hit]
    rfl
  obtain ⟨same,decision⟩ := sessionAt hit
  have none : (restore source limit).skipped[j]? = none := List.getElem?_eq_none (Nat.le_refl _)
  rw [none] at decision
  have success := decision.2
  rw [ok] at success
  unfold assess at success
  split at success
  · rename_i n p np
    cases result : verifyCandidate (source j) s n p <;> simp [result] at success
    subst c
    refine ⟨j,s,n,p,hit,rfl,length,last.trans np,?_⟩
    rw [same] at result np
    rw [session,candidateVerdict _ _ _ _ np] at result
    exact (checkedExact _ _ _ _ _ _).mp result
  · simp at success

def transcript (r : Walk) := (r.sessions.map Session.exchanges).flatten

theorem totalQueries (source : Source) (limit : Nat) :
    (transcript (restore source limit)).length = 31 * (restore source limit).sessions.length := by
  have each : ∀ s ∈ (restore source limit).sessions, s.exchanges.length = 31 := by
    intro s mem
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    rw [(sessionAt hit).1]
    exact fullLength _ _
  unfold transcript
  generalize (restore source limit).sessions = xs at *
  induction xs with
  | nil => rfl
  | cons h tail ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    rw [each h (by simp),ih (fun x hx => each x (by simp [hx]))]
    omega

theorem queryBudget (source : Source) (limit : Nat) :
    31 ≤ (transcript (restore source limit)).length ∧
      (transcript (restore source limit)).length ≤ 31 * max limit 1 := by
  rw [totalQueries]
  have ⟨lo,hi,_⟩ := sessionCount source limit
  omega

theorem defaultBudget (source : Source) : (transcript (restore source defaultSessions)).length ≤ 496 :=
  (queryBudget source defaultSessions).2

#print axioms intendedSend
#print axioms indices
#print axioms leafAddress
#print axioms absentPredecessor
#print axioms skippedPrefix
#print axioms exhausted
#print axioms acceptedLast
#print axioms totalQueries
#print axioms queryBudget
#print axioms defaultBudget

end Ghost.RestorePlan
