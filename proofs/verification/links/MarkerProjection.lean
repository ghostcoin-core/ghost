import FullTraversal
import LinkRows

namespace Ghost.Links
open Opening

abbrev Row := Nat × Nat × Nat × Nat
abbrev State := List Row

def pack (c : Cell) : Row := (c.key,c.next,c.nextIndex,c.extra)

def cell (r : Row) : Cell := ⟨r.1,r.2.1,r.2.2.1,r.2.2.2⟩

def index (rows : State) : Index := fun i => rows[i]?.map cell

def inside (x : Nat) (r : Row) :=
  decide (r.1 < x ∧ (x < r.2.1 ∨ r.2.1 = 0))

def validAt (rows : State) (low x : Nat) :=
  match rows[low]? with
  | none => false
  | some r => inside x r && decide (0 < x ∧ x < 2^256)

def same (expected : Index) (rows : State) :=
  (List.range rows.length).all (fun i => decide ((expected i).map pack = rows[i]?))

def step (prior rows : State) (low x extra : Nat) :=
  match prior[low]? with
  | none => false
  | some r => validAt prior low x && decide (rows.length = prior.length + 1) &&
      same (insertCell (index prior) low prior.length x extra (cell r)) rows

theorem validPlan {prior : State} {low x : Nat} {r : Row} (e : prior[low]? = some r) (ok : validAt prior low x = true) :
    Insertion (index prior) low prior.length x (cell r) := by
  simp only [validAt,e,Bool.and_eq_true,inside,decide_eq_true_eq] at ok
  exact ⟨by simp [index,e],by simp [index],ok.1,ok.2⟩

theorem sameAt {ix rows i} (ok : same ix rows = true) (limit : i < rows.length) :
    ix i = index rows i := by
  have mem := List.all_eq_true.mp ok i (List.mem_range.mpr limit)
  have eq := of_decide_eq_true mem
  have back := congrArg (Option.map cell) eq
  change _ = index rows i at back
  rw [←back]
  cases ix i <;> rfl

theorem reflects {prior rows low x extra} (ok : step prior rows low x extra = true) :
    ∃ c, Insertion (index prior) low prior.length x c ∧
      index rows = insertCell (index prior) low prior.length x extra c := by
  unfold step at ok
  split at ok
  · contradiction
  next r e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨cell r,validPlan e ok.1.1,?_⟩
    have len := ok.1.2
    have pos : low < prior.length := List.getElem?_eq_some_iff.mp e |>.choose
    funext i
    by_cases small : i < rows.length
    · exact (sameAt ok.2 small).symm
    have ne : i ≠ prior.length := by omega
    have other : i ≠ low := by omega
    simp [insertCell,index,ne,other,List.getElem?_eq_none (by omega : rows.length ≤ i),
      List.getElem?_eq_none (by omega : prior.length ≤ i)]

end Ghost.Links

#print axioms Ghost.Links.validPlan
#print axioms Ghost.Links.sameAt
#print axioms Ghost.Links.reflects
