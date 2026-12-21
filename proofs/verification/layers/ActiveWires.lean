import LayerEquations

namespace Ghost.Layers

/-- Only the listed algebraic laws are used. A witness wire may be an
    extension element, even if the honest witness uses a base hint. -/
structure Ops (F : Type) where
  enc : Nat → F
  sub : F → F → F
  mul : F → F → F
  add : F → F → F
  distinct : enc 0 ≠ enc 1
  cancel : ∀ x y, sub x y = enc 0 ↔ x = y
  product : ∀ x y, mul x y = enc 0 → x = enc 0 ∨ y = enc 0
  left : ∀ x, mul (enc 1) x = x
  right : ∀ x, mul x (enc 1) = x
  kill : ∀ x, mul (enc 0) x = enc 0
  skip : ∀ x, mul x (enc 0) = enc 0
  swap : ∀ x y, add x y = add y x
  zero : ∀ x, add (enc 0) x = x
  diff : ∀ x y, add (sub x y) y = x
  total : ∀ a b, a+b < characteristic → add (enc a) (enc b) = enc (a+b)
  inj : ∀ a b, a < characteristic → b < characteristic → enc a = enc b → a = b

variable {F : Type} (o : Ops F)

def select (b x y : F) := o.add (o.mul (o.sub x y) b) y

theorem inactive (x y : F) : select o (o.enc 0) x y = y := by
  rw [select,o.skip,o.zero]

theorem active (x y : F) : select o (o.enc 1) x y = x := by
  rw [select,o.right,o.diff]

def Rows : F → List F → Prop
  | _, [] => True
  | prev, b :: bs =>
      o.mul b (o.sub b (o.enc 1)) = o.enc 0 ∧
      o.mul b (o.sub (o.enc 1) prev) = o.enc 0 ∧ Rows b bs

theorem bit {prev b : F} {bs : List F} (h : Rows o prev (b :: bs)) :
    b = o.enc 0 ∨ b = o.enc 1 :=
  (o.product _ _ h.1).imp_right (o.cancel _ _).mp

theorem follows {prev b : F} {bs : List F} (h : Rows o prev (b :: bs)) (onBit : b = o.enc 1) :
    prev = o.enc 1 := by
  have p := h.2.1
  rw [onBit,o.left,o.cancel] at p
  exact p.symm

theorem zeroTail {bs : List F} (h : Rows o (o.enc 0) bs) :
    bs = List.replicate bs.length (o.enc 0) := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    have off := (bit o h).resolve_right (fun x => o.distinct (follows o h x))
    subst b
    rw [List.length_cons,List.replicate_succ,← ih h.2.2]

def pack (cap n : Nat) := List.replicate n (o.enc 1) ++ List.replicate (cap-n) (o.enc 0)

theorem initial {bs : List F} (h : Rows o (o.enc 1) bs) :
    ∃ n ≤ bs.length, bs = pack o bs.length n := by
  induction bs with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons b t ih =>
    rcases bit o h with off|onBit
    · subst b
      refine ⟨0,Nat.zero_le _,?_⟩
      simp only [pack,List.replicate_zero,List.nil_append,List.length_cons,Nat.sub_zero,
        List.replicate_succ]
      rw [←zeroTail o h.2.2]
    · subst b
      obtain ⟨n,le,eq⟩ := ih h.2.2
      refine ⟨n+1,Nat.succ_le_succ le,?_⟩
      simp only [pack,List.length_cons,List.replicate_succ,Nat.add_sub_add_right,List.cons_append]
      exact congrArg _ eq

theorem size {cap n : Nat} (le : n ≤ cap) : (pack o cap n).length = cap := by
  simp only [pack,List.length_append,List.length_replicate]
  omega

theorem noHole {bs : List F} (h : Rows o (o.enc 1) bs) {i j} (early : i < j)
    (bound : j < bs.length) (onBit : bs[j]? = some (o.enc 1)) :
    bs[i]? = some (o.enc 1) := by
  obtain ⟨n,_,eq⟩ := initial o h
  rw [eq] at onBit ⊢
  unfold pack at *
  by_cases activeJ : j < n
  · rw [List.getElem?_append_left (by simp; omega)]
    simp [show i < n by omega]
  rw [List.getElem?_append_right (by simp; omega)] at onBit
  simp [show j-n < bs.length-n by omega,o.distinct] at onBit

end Ghost.Layers

#print axioms Ghost.Layers.inactive
#print axioms Ghost.Layers.active
#print axioms Ghost.Layers.bit
#print axioms Ghost.Layers.follows
#print axioms Ghost.Layers.zeroTail
#print axioms Ghost.Layers.initial
#print axioms Ghost.Layers.size
#print axioms Ghost.Layers.noHole
