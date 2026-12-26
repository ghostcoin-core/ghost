import ResumeReplay

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

-- count.trailing_ones() is exactly the first unset bit. With room,
-- that bit exists in slots 0..=32 even at the last accepted position.
theorem carryStops {n h : Nat} (room : n < 2^h) :
    n.testBit (carries h n) = false ∧ ∀ j < carries h n, n.testBit j := by
  induction h generalizing n with
  | zero =>
    have e : n = 0 := by simpa using room
    simp [e,carries]
  | succ h ih =>
    rw [Nat.pow_succ] at room
    rw [carries]
    split
    next even => simp [Nat.testBit_zero,even]
    next odd =>
      obtain ⟨off,on⟩ := ih (n := n/2) (by omega)
      rw [Nat.testBit_succ]
      refine ⟨off,?_⟩
      rintro (_|j) smaller
      · simp [Nat.testBit_zero, show n%2=1 by omega]
      · rw [Nat.testBit_succ]
        exact on j (Nat.lt_of_succ_lt_succ smaller)

theorem slotRange {n : Nat} (room : n < capacity) :
    n ≤ 4294967295 ∧ carries depth n < steps ∧
    (carries depth n = depth ↔ n = 4294967295) := by
  have size : capacity = 4294967296 := by decide
  have exit : carries depth n = depth ↔ n+1 = capacity := exitsFull room
  exact ⟨by omega,Nat.lt_succ_of_le (atMostDepth ..),by rw [exit]; omega⟩

theorem fullRead {T : Type} {s : State T} {K tag a} (v : Valid K tag depth s a)
    (atEnd : full s.count) :
    s.count = 4294967296 ∧ prefixRoot K tag depth s = s.front.finalRoot ∧
    (freeze K tag depth s).root = s.front.finalRoot ∧
    (freeze K tag depth s).rows = s.pending := by
  have e : s.count = 2^depth := of_decide_eq_true atEnd
  have closeEnd : close K tag depth s = ⟨s.front.finalRoot,[]⟩ := by simp [close,finish,e]
  have hashed := (freezeRead v).1
  simp only [freeze,closeEnd] at hashed
  refine ⟨e,(prefixCorrect v).trans hashed.symm,by simp [freeze,closeEnd],?_⟩
  simp only [freeze,closeEnd,writeAll]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_mapIdx]
  cases s.pending[i]? <;> rfl

theorem fullRefusal {s : Coins} {K tag} (atEnd : full s.count) (r : Request) :
    push K tag s r = (1,s) := by
  have e : s.count = capacity := of_decide_eq_true atEnd
  simp [push,pushGate,e]

theorem finalMarker (p : Nat) (f : Offsets) :
    (1 <<< depth) = 4294967296 ∧ resumeOffsets capacity p f depth = 0 ∧
    ∀ j < depth, resumeOffsets capacity p f j = f j := by
  refine ⟨by decide,?_,?_⟩
  · rw [offsetExact,if_pos (by decide)]
    simp [capacity,marked,Nat.two_pow_pos]
  · intro j hj
    have off : capacity.testBit j = false := by simp [capacity,Nat.ne_of_gt hj]
    simp [offsetExact,off]

theorem lastPush {s : Coins} {K tag a} {r : Request}
    (v : Valid K tag depth s a)
    (last : s.count = 4294967295) (pos : r.position = s.count)
    (present : r.leaf ≠ zero K tag 0) :
    let next := push K tag s r
    next.1 = 0 ∧ next.2.count = 4294967296 ∧ next.2.cached = none ∧
    prefixRoot K tag depth next.2 = next.2.front.finalRoot ∧
    (freeze K tag depth next.2).rows = next.2.pending ∧
    ∀ later, push K tag next.2 later = (1,next.2) := by
  have ok : (push K tag s r).1 = 0 := pushAccept.mpr ⟨last.symm ▸ (by decide),present,pos⟩
  obtain ⟨valid,n,cold,_⟩ := pushValid v ok
  have fullCount : (push K tag s r).2.count = 4294967296 := by rw [n,last]
  have atEnd : full (push K tag s r).2.count := by rw [fullCount]; decide
  obtain ⟨_,root,_,rows⟩ := fullRead valid atEnd
  exact ⟨ok,fullCount,cold,root,rows,fullRefusal atEnd⟩

end Ghost.StreamPaths

#print axioms Ghost.StreamPaths.carryStops
#print axioms Ghost.StreamPaths.slotRange
#print axioms Ghost.StreamPaths.fullRead
#print axioms Ghost.StreamPaths.fullRefusal
#print axioms Ghost.StreamPaths.finalMarker
#print axioms Ghost.StreamPaths.lastPush
