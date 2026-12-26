import VMEffects

namespace Ghost.VMStack

def accessed (depth : Nat) : Access → List Nat
  | .push => []
  | .peek | .pop => [depth-1]
  | .dup n => [depth-n]
  | .swap n => [depth-n,depth-1]

def execute (stack : Data) (value : Word) (actions : List Access) : Data :=
  actions.foldl (fun data a => nodeAccess data value a) stack

-- Include all intermediate indices and capacity checks, including
-- accesses in a handler that returns early after part of the trace.
def safe (stack : Data) (value : Word) : List Access → Prop
  | [] => stack.length ≤ limit
  | a :: xs =>
    stack.length ≤ limit ∧ (∀ i ∈ accessed stack.length a, i < stack.length) ∧
    safe (nodeAccess stack value a) value xs

theorem indexBound (a : Access) (h : Nat) (rank : rankOK a)
    (enough : (effect a).take ≤ h) : ∀ i ∈ accessed h a, i < h := by
  cases a <;> simp [accessed,effect,rankOK] at * <;> omega

theorem accessLength (a : Access) (stack : Data) (v : Word)
    (enough : (effect a).take ≤ stack.length) :
    (nodeAccess stack v a).length = result (effect a) stack.length := by
  cases a <;> simp [nodeAccess,result,effect] at * <;> omega

theorem execution {actions : List Access} {stack : Data} {h : Nat} (v : Word)
    (shape : shaped actions) (fits : stack.length ≤ limit)
    (success : checked stack.length actions = some h) :
    safe stack v actions ∧ (execute stack v actions).length = h ∧ h ≤ limit := by
  induction actions generalizing stack with
  | nil =>
    simp only [checked,Option.some.injEq] at success
    exact ⟨fits,success,success ▸ fits⟩
  | cons a xs ih =>
    obtain ⟨rank,_,tail⟩ := shapedCons shape
    simp only [checked] at success
    split at success
    next ok =>
      have size := accessLength a stack v ok.1
      obtain ⟨indices,len,cap⟩ := ih (stack := nodeAccess stack v a)
        tail (size.symm ▸ ok.2) (by rw [size]; exact success)
      exact ⟨⟨fits,indexBound a _ rank ok.1,indices⟩,len,cap⟩
    · contradiction

theorem safePrefix (stack : Data) (value : Word) (front back : List Access)
    (all : safe stack value (front ++ back)) :
    safe stack value front ∧ safe (execute stack value front) value back := by
  induction front generalizing stack with
  | nil =>
    have within : stack.length ≤ limit := by
      cases back
      · exact all
      · exact all.1
    exact ⟨within,all⟩
  | cons a xs ih =>
    obtain ⟨left,right⟩ := ih (nodeAccess stack value a) all.2.2
    exact ⟨⟨all.1,all.2.1,left⟩,right⟩

theorem popTop (before : Data) (x v : Word) : nodeAccess (before ++ [x]) v .pop = before := by
  simp [nodeAccess]

theorem replaceTop (before : Data) (x v : Word) :
    nodeAccess (before ++ [x]) v .peek = before ++ [v] := by
  simp [nodeAccess]

theorem dupExact (below above : Data) (x v : Word) :
    nodeAccess (below ++ x :: above) v (.dup (above.length+1)) =
      (below ++ x :: above) ++ [x] := by
  have pos : (below ++ x :: above).length - (above.length + 1) = below.length := by simp
  simp only [nodeAccess,pos,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem swapExact (below middle : Data) (x top v : Word) :
    nodeAccess ((below ++ x :: middle) ++ [top]) v (.swap (middle.length+2)) =
      (below ++ top :: middle) ++ [x] := by
  let region := below ++ x :: middle
  have pos : (region ++ [top]).length - (middle.length+2) = below.length := by
    simp only [region,List.length_append,List.length_cons,List.length_nil]
    omega
  have inside : below.length < region.length := by simp [region]
  have same : region.length = (below ++ top :: middle).length := by simp [region]
  change nodeAccess (region ++ [top]) _ _ = _
  have high : (region ++ [top]).length - 1 = region.length := by simp
  simp only [nodeAccess,pos,high,List.getElem?_concat_length,List.getElem?_append_left inside,
    Option.getD_some,List.set_append_left _ _ inside]
  rw [same]
  simp [region]

theorem swapTwice (below middle : Data) (x top v : Word) :
    let data := (below ++ x :: middle) ++ [top]
    let a := Access.swap (middle.length+2)
    nodeAccess (nodeAccess data v a) v a = data := by
  simp only [swapExact]

end Ghost.VMStack

#print axioms Ghost.VMStack.indexBound
#print axioms Ghost.VMStack.accessLength
#print axioms Ghost.VMStack.execution
#print axioms Ghost.VMStack.safePrefix
#print axioms Ghost.VMStack.popTop
#print axioms Ghost.VMStack.replaceTop
#print axioms Ghost.VMStack.dupExact
#print axioms Ghost.VMStack.swapExact
#print axioms Ghost.VMStack.swapTwice
