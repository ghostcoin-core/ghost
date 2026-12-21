import CanonicalRange

namespace Ghost.Range

-- Top of stack first. The vector in the full check is iterated in
-- the opposite direction when its peaks are bagged.
abbrev Stack := List (Nat × Node)
def levels (s : Stack) := (s.map Prod.fst).reverse
def tips (s : Stack) := (s.map Prod.snd).reverse
def above (s : Stack) (k : Nat) := ∀ h ∈ levels s, k < h

inductive Stacked (K : Hash) : List Node → Stack → Prop
  | empty : Stacked K [] []
  | push {xs s h top tree} : Stacked K xs s → Perfect K h tree top →
      above s h → Stacked K (xs++tree) ((h,top)::s)

variable {K : Hash} {xs ys roots : List Node} {s : Stack} {h : Nat} {x : Node}

theorem snocForest {hs : List Nat} (base : Forest K hs xs roots)
    (top : Perfect K h ys x) : Forest K (hs++[h]) (xs++ys) (roots++[x]) := by
  induction base with
  | nil =>
    simpa using (Forest.cons top (.nil : Forest K [] [] []))
  | cons t _ ih =>
    rw [List.cons_append,List.cons_append,List.append_assoc]
    exact .cons t ih

theorem snocOrder {hs : List Nat} (base : Decreasing hs) (tall : ∀ m ∈ hs, h < m) :
    Decreasing (hs++[h]) := by
  rw [Decreasing,List.pairwise_append]
  exact ⟨base,by simp,by simpa using tall⟩

theorem stacking (full : Stacked K xs s) :
    Forest K (levels s) xs (tips s) ∧ Decreasing (levels s) := by
  induction full with
  | empty => exact ⟨.nil,.nil⟩
  | push _ t tall ih =>
    simp only [tips,levels,List.map_cons,List.reverse_cons]
    exact ⟨snocForest ih.1 t,snocOrder ih.2 tall⟩

theorem topLevels (s : Stack) (h : Nat) (x : Node) :
    levels ((h,x)::s) = levels s ++ [h] := by simp [levels]

theorem peakStack (valid : Stacked K xs s) (fits : xs.length < 2^64) :
    Forest K (peaks xs.length) xs (tips s) ∧ s.length ≤ 64 := by
  obtain ⟨layout,order⟩ := stacking valid
  rw [canonical layout order fits] at layout
  have len := (forestLayout layout).2.1
  simp only [tips,List.length_reverse,List.length_map] at len
  exact ⟨layout,len ▸ (peakLimit _ 64).1⟩

end Ghost.Range

#print axioms Ghost.Range.snocForest
#print axioms Ghost.Range.snocOrder
#print axioms Ghost.Range.stacking
#print axioms Ghost.Range.topLevels
#print axioms Ghost.Range.peakStack
