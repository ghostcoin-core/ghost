import ActiveExecution

namespace Ghost.Layers
variable {F R : Type} (o : Ops F) (k : Input F R)

theorem firstRow {b : F} {bs : List F} :
    Rows o (o.enc 1) (b :: bs) ↔
      o.mul b (o.sub b (o.enc 1)) = o.enc 0 ∧ Rows o b bs := by
  rw [Rows,(o.cancel _ _).mpr rfl,o.skip]
  simp

/-- Each child of a batch checks its own binding, including in padding.
    The sum of bits and the weighted accumulator agree below. -/
def leaf (a : Binding F) : Level F R R where
  part x := [x]
  weight _ := o.enc 1
  next := k.absorb
  check _ _ _ x := k.scope x = a ∧ k.verified x

theorem leafOK (a : Binding F) : Implements o k a 1 (leaf o k a) := by
  intro i d x h
  exact ⟨by simpa [valid,leaf] using h, Nat.le_refl 1,rfl,rfl⟩

theorem ordinarySum (b t : F) (x : R) (a : Binding F) :
    o.add (o.mul b ((leaf o k a).weight x)) t = o.add t b := by
  change o.add (o.mul b (o.enc 1)) t = _
  rw [o.right,o.swap]

theorem emitted (a : Binding F) (xs : List (F × R)) :
    emit (leaf o k a) xs = xs.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons item t ih =>
    change item.2 :: emit (leaf o k a) t = _
    rw [ih,List.map_cons]

structure Child (F R : Type) where
  index : F
  port : Public F
  items : List R

/-- The child's verification is at its supplied index. The parent checks
    that index and the joining start digest only on active slots. -/
def nested (a : Binding F) (verified : Child F R → Prop) : Level F R (Child F R) where
  part := Child.items
  weight x := x.port.count
  next _ x := x.port.last
  check i d b x := x.port.binding = a ∧ verified x ∧
    o.mul (o.sub x.index (o.enc i)) b = o.enc 0 ∧
    ∀ j, o.mul (o.sub (x.port.first j) (d j)) b = o.enc 0

variable {verified : Child F R → Prop} {a : Binding F}

theorem indexAndStart {i : Nat} {d : Digest F} {x : Child F R}
    (h : (nested o a verified).check i d (o.enc 1) x) :
    x.index = o.enc i ∧ x.port.first = d := by
  obtain ⟨_,_,idx,gaps⟩ := h
  rw [o.right,o.cancel] at idx
  refine ⟨idx,funext fun j => ?_⟩
  have eq := gaps j
  rwa [o.right,o.cancel] at eq

theorem nestOK {width}
    (children : ∀ x, verified x → Covers o k width x.port x.items) :
    Implements o k a width (nested o a verified) := by
  intro i d x chk
  have eq := (indexAndStart o chk).2
  obtain ⟨bind,ok,_⟩ := chk
  obtain ⟨scope,size,reach,count⟩ := children x ok
  rw [bind] at scope
  rw [eq] at reach
  exact ⟨scope,size,count,reach.symm⟩

theorem ordered {s : List (F × Child F R)} {i d t out n}
    (run : Steps o (nested o a verified) i d t s out n)
    (ones : s.map Prod.fst = List.replicate s.length (o.enc 1))
    (j : Nat) (bound : j < s.length) :
    s[j].2.index = o.enc (i+j) ∧ s[j].2.port.binding = a ∧ verified s[j].2 := by
  induction run generalizing j with
  | done => simp at bound
  | @more pos d t b x tail out n chk rest ih =>
    simp only [List.map_cons,List.length_cons,List.replicate_succ,List.cons.injEq] at ones
    rw [ones.1] at chk
    cases j with
    | zero => exact ⟨(indexAndStart o chk).1,chk.1,chk.2.1⟩
    | succ u =>
      rw [List.getElem_cons_succ,show pos + u.succ = pos+1+u by omega]
      exact ih ones.2 _ (Nat.lt_of_succ_lt_succ bound)

end Ghost.Layers

#print axioms Ghost.Layers.firstRow
#print axioms Ghost.Layers.leafOK
#print axioms Ghost.Layers.ordinarySum
#print axioms Ghost.Layers.emitted
#print axioms Ghost.Layers.indexAndStart
#print axioms Ghost.Layers.nestOK
#print axioms Ghost.Layers.ordered
