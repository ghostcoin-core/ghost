import NonemptyLayer

namespace Ghost.Layers

def shape (cap count : Nat) : Nat × Nat × Nat × Nat :=
  (cap,count,(2^count - 1) * 2^(cap-count),7*cap-3)

def allShapes (cap : Nat) := (List.range (cap+1)).map (shape cap)

theorem recorded : schedules = allShapes 1 ++ allShapes batchSlots ++ allShapes rootSlots := by
  decide +kernel

theorem validDigit {xs : List Int} {x : Int} {a : Binding Int} {pre : List Int}
    (h : valid trial a xs) (p : (pre ++ [x]).IsPrefix xs) : 0 < x ∧ x < 10 := by
  obtain ⟨tail,rfl⟩ := p
  exact (h _ (by simp : x ∈ pre ++ [x] ++ tail)).2

theorem trialBinds {xs ys : List Int} {a : Binding Int}
    (left : valid trial a xs) (right : valid trial a ys) (d : Digest Int) :
    binds trial d xs ys := by
  intro r s x y hx hy eq
  have ax := validDigit left hx
  have ay := validDigit right hy
  have component := fun j => congrFun eq j
  change ∀ j, r.foldl trial.absorb d j * 10 + x = s.foldl trial.absorb d j * 10 + y at component
  have first := component ⟨0,by decide⟩
  have same : x = y := by omega
  refine ⟨funext fun j => ?_,same⟩
  have := component j
  omega

theorem orderedExample : joined.items = [3,1,4] ∧ valid trial joined.port.binding [3,1,4] :=
  verifiedOrder decimal trial wrapped (by decide) rfl rfl
    (trialBinds nonempty.scope nonempty.scope _)

end Ghost.Layers

#print axioms Ghost.Layers.recorded
#print axioms Ghost.Layers.validDigit
#print axioms Ghost.Layers.trialBinds
#print axioms Ghost.Layers.orderedExample
