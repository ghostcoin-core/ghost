import MemProof

namespace Ghost.VMMemory

variable {op : Op} {a : Args} {c : Context} {m : Memory}

theorem extraBound {s : Shape} {t : Tariff} (terms : permitted s t)
    (c : Context) (small : need a s ≤ cap) :
    additional a c t < 2^41 := by
  cases t with
  | plain => exact Nat.pow_pos (by decide)
  | perWord i rate ext =>
    simp only [permitted,decide_eq_true_eq] at terms
    have bound := (smallPerWord small terms.1 terms.2).2
    rw [additional]
    unfold coldCost
    split <;> omega
  | events i n =>
    simp only [permitted,decide_eq_true_eq] at terms
    have size := Nat.le_trans (sizeLe _ _ _ terms.1) small
    rw [additional]
    unfold logBase logTopic logData
    unfold cap at size
    omega
  | init i rate =>
    simp only [permitted,decide_eq_true_eq] at terms
    have bound := (smallPerWord small terms.1 terms.2).2
    rw [additional,Nat.mul_comm]
    omega
  | invoke value create => exact Nat.lt_of_le_of_lt (smallCall _ _ _ _) (by decide)

theorem fitsBudget (included : op ∈ ops) (ok : Ready m) (small : need a op.shape ≤ cap) (c : Context) :
    required op a c m < 2^57 := by
  have fixed := (member included).2.2
  have extra := extraBound (member included).2.1 c small
  have mem := feeBound ok small
  unfold required surcharge upfront coldCost
  split <;> omega

theorem minimum (included : op ∈ ops) (ok : Ready m) (c : Context)
    (small : need a op.shape ≤ cap) (legal : allowed a op.tariff) :
    let bill := required op a c m
    bill < modulus ∧
    charge op a c m bill = ⟨.enter,0,post m (need a op.shape),0⟩ ∧
    ∀ gas < bill, (charge op a c m gas).status = .outOfGas := by
  intro bill
  have fits : bill < modulus := Nat.lt_trans (fitsBudget included ok small c) (by decide)
  have model := correct included ok fits a c
  have funded := model.funded.mpr ⟨small,legal,Nat.le_refl _⟩
  refine ⟨fits,?_,?_⟩
  · rw [model.exact funded]
    simp [success,bill,forward,share]
  · intro gas short
    have result := correct included ok (Nat.lt_trans short fits) a c
    cases reason : (charge op a c m gas).status with
    | outOfGas => rfl
    | overflow =>
      have large := (result.overflow.mp reason).2
      exact False.elim ((Nat.not_le_of_gt large) (Nat.le_trans small ceiling))
    | enter => exact False.elim ((Nat.not_le_of_gt short) (result.funded.mp reason).2.2)

theorem firstQuadratic : total 22 = 66 ∧ total 23 = 70 ∧
    (∀ w ≤ 22, total w = 3*w) := by
  refine ⟨by decide,by decide,?_⟩
  intro w bound
  have square := Nat.mul_le_mul bound bound
  unfold total
  omega

end Ghost.VMMemory

#print axioms Ghost.VMMemory.extraBound
#print axioms Ghost.VMMemory.fitsBudget
#print axioms Ghost.VMMemory.minimum
#print axioms Ghost.VMMemory.firstQuadratic
