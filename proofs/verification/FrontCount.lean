import FrontPath

namespace Ghost.Opening
namespace Frontier

def Tree.size (s : Tree) := s.number * capacity + s.count

variable {s : Tree} {height : Nat} {v : Digest}

theorem nextAgrees (s : Tree) : s.next.global = s.size := by
  unfold Tree.next Tree.size Location.global
  split
  next full => simp only [full,capacity,Nat.add_mul,Nat.one_mul,Nat.add_zero]
  next => rfl

theorem legal (h : s.accepts height v) : s.next.valid := by
  obtain ⟨good,space,_⟩ := h
  unfold Tree.space at space
  split at space
  · contradiction
  have bounds := of_decide_eq_true space
  refine ⟨bounds.1,?_,bounds.2⟩
  change s.next.position < capacity
  rw [Tree.next]
  split
  · exact Nat.two_pow_pos _
  · exact Nat.lt_of_le_of_ne good (by assumption)

theorem roomNext (h : s.accepts height v) :
    s.number < 256 ∧ s.size < nodeNoGlobalPosition ∧ s.next.position+1 ≤ capacity := by
  have a := legal h
  have size := a.2.2
  rw [nextAgrees] at size
  refine ⟨?_,Nat.lt_of_le_of_lt size (by decide),a.2.1⟩
  have num := a.1
  rw [Tree.next] at num
  split at num <;> simp only at num <;> omega

theorem advances (s : Tree) (K tag height v) :
    (s.apply K tag height v).size = s.size+1 := by
  rw [← nextAgrees s]
  simp only [Tree.size,Tree.apply,Location.global,Nat.add_assoc,capacity]

theorem rolled (h : s.accepts height v) (full : s.count = capacity) :
    s.next = ⟨s.number+1,0⟩ ∧ s.lastFilled ≠ height ∧ s.number < 255 := by
  have a := (legal h).1
  have space := h.2.1
  rw [Tree.next,if_pos full] at a ⊢
  unfold Tree.space at space
  split at space
  · contradiction
  next allowed =>
    simp only at a
    exact ⟨rfl,fun eq => allowed ⟨full,Or.inl eq⟩,by omega⟩

theorem fullNow (s : Tree) (K tag height v)
    (full : s.next.position+1 = capacity) :
    (s.apply K tag height v).count = capacity ∧
      (s.apply K tag height v).lastFilled = height :=
  ⟨full,by simp only [Tree.apply,full,ite_true]⟩

theorem justFilled (s : Tree) (K tag height v) (full : s.next.position+1 = capacity) :
    (s.apply K tag height v).space height = false := by
  have done := fullNow s K tag height v full
  exact if_pos ⟨done.1,Or.inl done.2⟩

theorem nextBlock (full : s.count = capacity) (later : s.lastFilled < height)
    (free : s.number < 255) : s.space height = true := by
  unfold Tree.space
  rw [if_neg (by omega),Tree.next,if_pos full]
  apply decide_eq_true
  unfold Location.global nodeDepth nodeMaxGlobalPosition
  simp only
  omega

theorem noMore (s : Tree) (height : Nat) (endOfSpace : nodeNoGlobalPosition ≤ s.size) :
    s.space height = false := by
  rw [← nextAgrees s] at endOfSpace
  unfold Tree.space
  split
  · rfl
  · apply decide_eq_false
    unfold nodeNoGlobalPosition at endOfSpace
    unfold nodeMaxGlobalPosition
    omega

end Frontier

end Ghost.Opening
#print axioms Ghost.Opening.Frontier.nextAgrees
#print axioms Ghost.Opening.Frontier.legal
#print axioms Ghost.Opening.Frontier.roomNext
#print axioms Ghost.Opening.Frontier.advances
#print axioms Ghost.Opening.Frontier.rolled
#print axioms Ghost.Opening.Frontier.fullNow
#print axioms Ghost.Opening.Frontier.justFilled
#print axioms Ghost.Opening.Frontier.nextBlock
#print axioms Ghost.Opening.Frontier.noMore
