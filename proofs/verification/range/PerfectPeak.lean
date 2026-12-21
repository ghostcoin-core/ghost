import IndexBinding

namespace Ghost.Range

inductive Perfect (K : Hash) : Nat → List Node → Node → Prop
  | one (x : Node) : Perfect K 0 [x] x
  | join {h xs ys a b} : Perfect K h xs a → Perfect K h ys b →
      Perfect K (h+1) (xs++ys) (merge K a b)

variable {K : Hash} {h : Nat} {xs : List Node} {top : Node}

theorem perfectLayout (root : Perfect K h xs top) :
    xs.length = 2^h ∧ top.work = weight xs := by
  induction root with
  | one x => simp [weight]
  | join _ _ left right =>
    rw [List.length_append,Nat.two_pow_succ,weightAppend,merge,left.1,right.1,left.2,right.2]
    exact ⟨rfl,rfl⟩

theorem peakStep (K : Hash) (i : Nat) (x y : Node) (path : List Node) :
    climb K i x (path++[y]) =
    step K (i / 2^path.length) (climb K i x path) y := by
  induction path generalizing i x with
  | nil => simp [climb]
  | cons z zs ih =>
    rw [List.cons_append,climb,ih,climb,List.length_cons,Nat.pow_succ,
        Nat.div_div_eq_div_mul,Nat.mul_comm 2]

theorem workStep (i : Nat) (y : Node) (path : List Node) :
    toLeft i (path++[y]) =
    toLeft i path + (if i / 2^path.length % 2 = 0 then 0 else y.work) := by
  induction path generalizing i with
  | nil => simp [toLeft]
  | cons z zs ih =>
    rw [List.cons_append,toLeft,ih,toLeft,List.length_cons,Nat.pow_succ,
        Nat.div_div_eq_div_mul,Nat.mul_comm 2,Nat.add_assoc]

theorem leafPath (root : Perfect K h xs top) (i : Nat) :
    ∃ x path, xs[i % 2^h]? = some x ∧ path.length = h ∧
      climb K i x path = top ∧ toLeft i path = weight (xs.take (i % 2^h)) := by
  induction root with
  | one x => exact ⟨x,[],by simp [Nat.mod_one],rfl,rfl,by simp [toLeft,Nat.mod_one,weight]⟩
  | @join k ls rs a b l r left right =>
    obtain ⟨len,work⟩ := perfectLayout l
    have mod := Nat.mod_lt i (Nat.two_pow_pos k)
    rw [Nat.pow_succ,Nat.mod_mul]
    by_cases side : i / 2^k % 2 = 0
    · obtain ⟨x,path,mem,depth,peak,prior⟩ := left
      rw [side,Nat.mul_zero,Nat.add_zero]
      have le : i%2^k < ls.length := by omega
      refine ⟨x,path++[b],?_,?_,?_,?_⟩
      · exact (List.getElem?_append_left le).trans mem
      · simp [depth]
      · rw [peakStep,depth,peak,step,if_pos side]
      · rw [workStep,depth,prior,if_pos side,Nat.add_zero,List.take_append_of_le_length (Nat.le_of_lt le)]
    · obtain ⟨x,path,mem,depth,peak,prior⟩ := right
      rw [show i / 2^k % 2 = 1 by omega,Nat.mul_one,
        show i % 2^k + 2^k = ls.length + i % 2^k by omega]
      refine ⟨x,path++[a],?_,?_,?_,?_⟩
      · rw [List.getElem?_append_right (by omega : ls.length ≤ ls.length+i%2^k),
          Nat.add_sub_cancel_left,mem]
      · simp [depth]
      · rw [peakStep,depth,peak,step,if_neg side]
      · rw [workStep,depth,prior,if_neg side,work,List.take_length_add_append,weightAppend,
          Nat.add_comm]

end Ghost.Range

#print axioms Ghost.Range.perfectLayout
#print axioms Ghost.Range.peakStep
#print axioms Ghost.Range.workStep
#print axioms Ghost.Range.leafPath
