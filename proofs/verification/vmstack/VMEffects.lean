import VMRules

namespace Ghost.VMStack

def effect : Access → Effect
  | .pop => ⟨1,0⟩
  | .peek => ⟨1,1⟩
  | .push => ⟨0,1⟩
  | .dup n => ⟨n,n+1⟩
  | .swap n => ⟨n,n⟩

def rankOK : Access → Bool
  | .dup n => decide (0 < n ∧ n ≤ 16)
  | .swap n => decide (1 < n ∧ n ≤ 17)
  | _ => true

def result (e : Effect) (depth : Nat) := depth - e.take + e.give

-- A later action can consume some or all of the first action's words.
-- Only the deficit contributes to the minimum initial stack.
def combine (a b : Effect) : Effect :=
  ⟨a.take + (b.take - a.give), b.give + (a.give - b.take)⟩

def summarize : List Access → Effect
  | [] => ⟨0,0⟩
  | a :: xs => combine (effect a) (summarize xs)

-- The actual handler traces only grow in their last access. Check this
-- separately before reducing the bound to the final depth.
def shaped : List Access → Bool
  | [] => true
  | a :: xs => rankOK a && (xs.isEmpty || decide ((effect a).give ≤ (effect a).take)) && shaped xs

def checked (depth : Nat) : List Access → Option Nat
  | [] => some depth
  | a :: xs =>
    let next := result (effect a) depth
    if (effect a).take ≤ depth ∧ next ≤ limit then checked next xs else none

theorem combinedDemand (a b : Effect) (h : Nat) :
    (combine a b).take ≤ h ↔ a.take ≤ h ∧ b.take ≤ result a h := by
  simp only [combine,result]
  omega

theorem combinedResult (a b : Effect) (h : Nat) (ready : (combine a b).take ≤ h) :
    result (combine a b) h = result b (result a h) := by
  simp only [combine,result] at *
  omega

theorem shapedCons {a : Access} {xs : List Access} (shape : shaped (a :: xs)) :
    rankOK a = true ∧ (xs = [] ∨ (effect a).give ≤ (effect a).take) ∧ shaped xs = true := by
  simpa [shaped,and_assoc] using shape

theorem exactDepth (xs : List Access) (h : Nat) (shape : shaped xs)
    (fits : h ≤ limit) :
    checked h xs = if (summarize xs).take ≤ h ∧ result (summarize xs) h ≤ limit
      then some (result (summarize xs) h) else none := by
  induction xs generalizing h with
  | nil => simp [checked,summarize,result,fits]
  | cons a xs ih =>
    obtain ⟨_,flat,tail⟩ := shapedCons shape
    simp only [checked,summarize]
    by_cases next : (effect a).take ≤ h ∧ result (effect a) h ≤ limit
    · rw [if_pos next,ih _ tail next.2]
      by_cases room : (combine (effect a) (summarize xs)).take ≤ h
      · have ok := (combinedDemand _ _ _).mp room
        simp only [room,ok.2,true_and,combinedResult _ _ _ room]
      · have no : ¬ (summarize xs).take ≤ result (effect a) h :=
          fun enough => room ((combinedDemand _ _ _).mpr ⟨next.1,enough⟩)
        simp [room,no]
    · rw [if_neg next]
      symm
      apply if_neg
      rintro ⟨room,bound⟩
      obtain ⟨enough,_⟩ := (combinedDemand _ _ _).mp room
      apply next
      refine ⟨enough,?_⟩
      rcases flat with rfl | le
      · rw [combinedResult _ _ _ room] at bound
        simpa [summarize,result] using bound
      · unfold result
        omega

theorem completeTrace {xs : List Access} {h : Nat} (shape : shaped xs) (fits : h ≤ limit) :
    (checked h xs).isSome = true ↔
      (summarize xs).take ≤ h ∧ result (summarize xs) h ≤ limit := by
  rw [exactDepth _ _ shape fits]
  split <;> simp_all

theorem minimumExact {xs : List Access} (shape : shaped xs)
    (small : (summarize xs).take ≤ limit) (out : (summarize xs).give ≤ limit) :
    checked (summarize xs).take xs = some (summarize xs).give ∧
    ∀ h < (summarize xs).take, checked h xs = none := by
  refine ⟨?_,?_⟩
  · simp [exactDepth _ _ shape small,result,out]
  · intro h short
    rw [exactDepth _ _ shape (by omega)]
    exact if_neg (fun ok => (Nat.not_le_of_gt short) ok.1)

end Ghost.VMStack

#print axioms Ghost.VMStack.combinedDemand
#print axioms Ghost.VMStack.combinedResult
#print axioms Ghost.VMStack.shapedCons
#print axioms Ghost.VMStack.exactDepth
#print axioms Ghost.VMStack.completeTrace
#print axioms Ghost.VMStack.minimumExact
