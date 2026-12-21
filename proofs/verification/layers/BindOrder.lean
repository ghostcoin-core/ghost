import OrderedBatches

namespace Ghost.Layers
variable {F R : Type} (o : Ops F) (k : Input F R)
variable {xs ys : List R} {d : Digest F}

/-- Only pairs encountered in the two concrete folds must be bound.
    The circuit algebra alone does not establish this assumption. -/
def binds (d : Digest F) (xs ys : List R) :=
  ∀ (a b : List R) (x y : R), (a ++ [x]).IsPrefix xs → (b ++ [y]).IsPrefix ys →
    k.absorb (a.foldl k.absorb d) x = k.absorb (b.foldl k.absorb d) y →
    a.foldl k.absorb d = b.foldl k.absorb d ∧ x = y

theorem shorten {x y : R} (h : binds k d (xs ++ [x]) (ys ++ [y])) : binds k d xs ys := by
  intro a b r s left right
  obtain ⟨u,rfl⟩ := left
  obtain ⟨v,rfl⟩ := right
  apply h
  · exact ⟨u ++ [x],(List.append_assoc _ _ _).symm⟩
  · exact ⟨v ++ [y],(List.append_assoc _ _ _).symm⟩

theorem rightInduction {P : List R → Prop} (xs : List R) (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs ++ [x])) : P xs := by
  suffices h : ∀ ys : List R, P ys.reverse by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons x ys ih =>
    rw [List.reverse_cons]
    exact snoc _ x ih

theorem sameOrder (guarded : binds k d xs ys) (len : xs.length = ys.length)
    (same : xs.foldl k.absorb d = ys.foldl k.absorb d) : xs = ys := by
  induction xs using rightInduction generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | snoc xs x ih =>
    induction ys using rightInduction with
    | nil => simp at len
    | snoc ys y _ =>
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at len
      rw [List.foldl_append,List.foldl_append] at same
      have last := guarded xs ys x y (by exact ⟨[],by simp⟩) (by exact ⟨[],by simp⟩) same
      rw [ih (shorten k guarded) len last.1,last.2]

theorem verifiedOrder {p} {actual : List R}
    (h : Shrink o k p) (len : actual.length ≤ capacity)
    (n : p.port.count = o.enc actual.length)
    (endPort : p.port.last = actual.foldl k.absorb p.port.first)
    (guarded : binds k p.port.first p.items actual) :
    p.items = actual ∧ valid k p.port.binding actual := by
  obtain ⟨size,eq,ok⟩ := agreesWithNode o k h len n endPort
  have order := sameOrder k guarded size eq
  exact ⟨order,order ▸ ok⟩

theorem eachChecked {p} {actual : List R}
    (h : Shrink o k p) (len : actual.length ≤ capacity)
    (n : p.port.count = o.enc actual.length)
    (endPort : p.port.last = actual.foldl k.absorb p.port.first)
    (guarded : binds k p.port.first p.items actual)
    (i : Nat) (lt : i < actual.length) :
    p.items[i]? = some actual[i] ∧ k.scope actual[i] = p.port.binding ∧ k.verified actual[i] := by
  obtain ⟨eq,ok⟩ := verifiedOrder o k h len n endPort guarded
  exact ⟨by rw [eq,List.getElem?_eq_getElem lt],ok _ (List.getElem_mem lt)⟩

theorem unequalCount {p} {actual : List R}
    (h : Shrink o k p) (len : actual.length ≤ capacity)
    (different : p.items.length ≠ actual.length) : p.port.count ≠ o.enc actual.length := by
  intro eq
  have proof := shrink o k h
  have cap := dimensions.2.2.2.2
  exact different (o.inj _ _ (Nat.lt_of_le_of_lt proof.bounded cap)
    (Nat.lt_of_le_of_lt len cap) (proof.count.symm.trans eq))

end Ghost.Layers

#print axioms Ghost.Layers.shorten
#print axioms Ghost.Layers.rightInduction
#print axioms Ghost.Layers.sameOrder
#print axioms Ghost.Layers.verifiedOrder
#print axioms Ghost.Layers.eachChecked
#print axioms Ghost.Layers.unequalCount
