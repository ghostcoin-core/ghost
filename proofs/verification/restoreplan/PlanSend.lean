import PlanSearch
import PlanSelect

namespace Ghost.RestorePlan

theorem bucketBound {head count : Nat} (fits : head < 2^64) (nonempty : 0 < count) :
    bucket head count < count := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr
  rw [Nat.mul_comm count]
  exact Nat.mul_lt_mul_of_pos_right fits nonempty

theorem productFits {head count : Nat} (h : head < 2^64) (c : count < 2^64) :
    head * count < 2^128 := by
  have m := Nat.mul_le_mul (Nat.le_of_lt_succ (show head < (2^64-1)+1 from h))
      (Nat.le_of_lt_succ (show count < (2^64-1)+1 from c))
  omega

theorem emptyBucket (head : Nat) : bucket head 0 = 0 := by simp [bucket]

theorem paddingBound (bound draw : Nat) :
    (bound ≤ 1 → paddingRecord bound draw = 0) ∧
    (0 < bound → paddingRecord bound draw < bound) := by
  unfold paddingRecord
  split
  · simp
  · exact ⟨by omega, fun h => Nat.mod_lt _ h⟩

def tagRecord (tag buckets : Nat) := bucket (tag / 2^64) buckets
def markRecord (marker buckets : Nat) := bucket (marker / 2^192) buckets

theorem tagBound (tag count : Nat) (fits : tag < 2^128) (pos : 0 < count) :
    tagRecord tag count < count :=
  bucketBound ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr fits) pos

theorem markBound (marker count : Nat) (fits : marker < 2^256) (pos : 0 < count) :
    markRecord marker count < count :=
  bucketBound ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2^192)).mpr fits) pos

/-- draw is the accepted draw, when the rejection loop completes. -/
def send (w : Observations) (slot : Nat) (k : Kind) (record : Option Nat) : Exchange :=
  let s := shape k slot
  let req := (⟨s,w.random slot,record.getD (paddingRecord (w.count s) (w.draw s))⟩ : Request)
  ⟨req,record.isNone,w.fetch req⟩

def Linked (w : Observations) (e : Exchange) : Prop :=
  e.answer = w.fetch e.request ∧ e.request.randomness = w.random e.request.shape.slot ∧
  (e.padding = true → e.request.record = paddingRecord (w.count e.request.shape) (w.draw e.request.shape))

theorem linked (w : Observations) (slot : Nat) (k : Kind) (record : Option Nat) :
    Linked w (send w slot k record) := by
  cases record <;> simp [Linked,send,shape]

theorem requested (w : Observations) (slot : Nat) (k : Kind) (record : Nat) :
    (send w slot k (some record)).request.record = record ∧
    (send w slot k (some record)).padding = false := ⟨rfl,rfl⟩

def realProbe (w : Observations) (slot n : Nat) :=
  send w slot .probe (some (tagRecord (w.tag n) w.lookupBuckets))

def ask (w : Observations) (skipped : Skips) : Ask := fun slot n =>
  (select (realProbe w slot n).answer (w.tag n) skipped).map Hint.position

def probeAt (w : Observations) (r : Search) (slot : Nat) : Exchange :=
  match r.steps[slot]? with
  | none => send w slot .probe none
  | some q => realProbe w slot q.number

def probePart (w : Observations) (r : Search) := (List.range probes).map (probeAt w r)

theorem probeShape (w : Observations) (r : Search) (slot : Nat) :
    (probeAt w r slot).request.shape = shape .probe slot := by
  unfold probeAt
  split <;> rfl

theorem probeLength (w : Observations) (r : Search) :
    (probePart w r).length = probes := by simp [probePart]

theorem probeLinked (w : Observations) (r : Search) {e : Exchange} (mem : e ∈ probePart w r) :
    Linked w e := by
  obtain ⟨slot,_,rfl⟩ := List.mem_map.mp mem
  unfold probeAt
  split <;> exact linked _ _ _ _

theorem activeOrPad (w : Observations) (r : Search) (slot : Nat) :
    (probeAt w r slot).padding = true ↔ r.steps.length ≤ slot := by
  unfold probeAt
  by_cases h : r.steps.length ≤ slot
  · rw [List.getElem?_eq_none h]
    exact iff_of_true rfl h
  · rw [List.getElem?_eq_getElem (Nat.lt_of_not_ge h)]
    exact iff_of_false (by simp [realProbe,send]) h

theorem selectedReply {w : Observations} {skipped : Skips} {n p : Nat}
    (found : (search (ask w skipped)).outcome = .found n p) :
    (w.tag n,p) ∉ skipped ∧
      ∃ slot xs h, slot < probes ∧
        (probePart w (search (ask w skipped)))[slot]? = some (realProbe w slot n) ∧
        (realProbe w slot n).answer = .hints xs ∧ h ∈ xs ∧
        h.tag = w.tag n ∧ h.position = p ∧
        ∀ y ∈ xs, y.tag = w.tag n → (w.tag n,y.position) ∉ skipped → p ≤ y.position := by
  obtain ⟨slot,used,step,_,hit⟩ := selectedProbe found
  unfold ask at hit
  obtain ⟨h,pick,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨same,fresh,xs,ans,mem,best⟩ := selectLowest pick
  refine ⟨fresh,slot,xs,h,used,?_,ans,mem,same,rfl,best⟩
  rw [probePart,List.getElem?_map,List.getElem?_range used]
  simp [probeAt,step]

#print axioms bucketBound
#print axioms productFits
#print axioms emptyBucket
#print axioms paddingBound
#print axioms tagBound
#print axioms markBound
#print axioms linked
#print axioms requested
#print axioms probeShape
#print axioms probeLength
#print axioms probeLinked
#print axioms activeOrPad
#print axioms selectedReply

end Ghost.RestorePlan
