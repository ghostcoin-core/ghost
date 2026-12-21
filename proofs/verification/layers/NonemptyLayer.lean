import BindOrder

namespace Ghost.Layers
variable {F R X : Type} (o : Ops F)

theorem zeroRows (prev : F) (m : Nat) : Rows o prev (List.replicate m (o.enc 0)) := by
  induction m generalizing prev with
  | zero => exact trivial
  | succ m ih => rw [List.replicate_succ,Rows,o.kill,o.kill]; exact ⟨rfl,rfl,ih _⟩

theorem packRows (n m : Nat) :
    Rows o (o.enc 1) (List.replicate n (o.enc 1) ++ List.replicate m (o.enc 0)) := by
  induction n with
  | zero => exact zeroRows o _ _
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,firstRow,o.left,o.cancel]
    exact ⟨rfl,ih⟩

theorem ignoreCopies {l : Level F R X} {x : X}
    (ok : ∀ i d, l.check i d (o.enc 0) x) (m i d count) :
    Steps o l i d count (List.replicate m (o.enc 0,x)) d count := by
  induction m generalizing i with
  | zero => exact .done
  | succ m ih =>
    rw [List.replicate_succ]
    apply Steps.more (ok _ _)
    rw [takePrev,o.kill,o.zero]
    exact ih _

def decimal : Ops Int where
  enc n := n
  sub := Int.sub
  mul := Int.mul
  add := Int.add
  distinct := by decide
  cancel _ _ := Int.sub_eq_zero
  product _ _ := Int.mul_eq_zero.mp
  left := Int.one_mul
  right := Int.mul_one
  kill := Int.zero_mul
  skip := Int.mul_zero
  swap := Int.add_comm
  zero := Int.zero_add
  diff := Int.sub_add_cancel
  total _ _ _ := rfl
  inj _ _ _ _ eq := Int.ofNat_inj.mp eq

def trial : Input Int Int where
  absorb d x i := d i * 10 + x
  scope _ _ := 17
  verified x := 0 < x ∧ x < 10

def child (index start finish count : Int) (xs : List Int) : Child Int Int :=
  ⟨index,⟨fun _ => 17,fun _ => start,fun _ => finish,count⟩,xs⟩

def a := child 0 0 31 2 [3,1]
def b := child 1 31 314 1 [4]
def joined := child 0 0 314 3 [3,1,4]

theorem firstBatch : Batch decimal trial a := by
  refine ⟨(1,3) :: (1,1) :: List.replicate 6 (0,1),2,by decide,
    ⟨rfl,packRows decimal 2 6,?_⟩,rfl,rfl⟩
  refine .more ⟨rfl,by simp [trial]⟩ (.more ⟨rfl,by simp [trial]⟩ ?_)
  apply ignoreCopies decimal
  exact fun _ _ => ⟨rfl,by simp [trial]⟩

theorem otherBatch : Batch decimal trial b := by
  refine ⟨(1,4) :: List.replicate 7 (0,4),1,by decide,⟨rfl,packRows decimal 1 7,?_⟩,rfl,rfl⟩
  refine .more ⟨rfl,by simp [trial]⟩ ?_
  apply ignoreCopies decimal
  exact fun _ _ => ⟨rfl,by simp [trial]⟩

theorem assembled : Root decimal trial joined := by
  refine ⟨(1,a) :: (1,b) :: List.replicate 27 (0,b),2,by decide,
    ⟨rfl,packRows decimal 2 27,?_⟩,rfl,rfl⟩
  refine .more ⟨rfl,firstBatch,rfl,fun _ => rfl⟩ (.more ⟨rfl,otherBatch,rfl,fun _ => rfl⟩ ?_)
  apply ignoreCopies decimal
  intro i d
  exact ⟨rfl,otherBatch,decimal.skip _,fun _ => decimal.skip _⟩

theorem wrapped : Shrink decimal trial joined := by
  refine ⟨[(1,joined)],1,by decide,⟨rfl,packRows decimal 1 0,?_⟩,rfl,rfl⟩
  exact .more ⟨rfl,assembled,rfl,fun _ => rfl⟩ .done

theorem nonempty : Covers decimal trial capacity joined.port [3,1,4] :=
  shrink decimal trial wrapped

end Ghost.Layers

#print axioms Ghost.Layers.zeroRows
#print axioms Ghost.Layers.packRows
#print axioms Ghost.Layers.ignoreCopies
#print axioms Ghost.Layers.firstBatch
#print axioms Ghost.Layers.otherBatch
#print axioms Ghost.Layers.assembled
#print axioms Ghost.Layers.wrapped
#print axioms Ghost.Layers.nonempty
