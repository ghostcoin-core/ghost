import PerfectPeak

namespace Ghost.Range

inductive Forest (K : Hash) : List Nat → List Node → List Node → Prop
  | nil : Forest K [] [] []
  | cons {h hs tree rest top roots} : Perfect K h tree top → Forest K hs rest roots →
      Forest K (h::hs) (tree++rest) (top::roots)

variable {K : Hash} {hs l r : List Nat} {xs roots : List Node} {k : Nat}

theorem forestLayout (trees : Forest K hs xs roots) :
    xs.length = size hs ∧ roots.length = hs.length ∧ weight roots = weight xs := by
  induction trees with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons t _ ih =>
    obtain ⟨len,work⟩ := perfectLayout t
    rw [List.length_append,len,ih.1,size,List.length_cons,List.length_cons,ih.2.1,
      weightCons,weightAppend,work,ih.2.2]
    exact ⟨rfl,rfl,rfl⟩

theorem splitForest (trees : Forest K (l ++ k::r) xs roots) :
    ∃ before tree after left top right,
      xs = before ++ (tree ++ after) ∧ roots = left ++ top :: right ∧
      Forest K l before left ∧ Perfect K k tree top ∧ Forest K r after right := by
  induction l generalizing xs roots with
  | nil =>
    rw [List.nil_append] at trees
    cases trees with
    | cons t tail => exact ⟨[],_,_,[],_,_,by simp,by simp,.nil,t,tail⟩
  | cons h l ih =>
    rw [List.cons_append] at trees
    cases trees with
    | @cons _ _ t _ x _ first rest =>
      obtain ⟨pre,mid,last,a,b,c,u,v,left,center,right⟩ := ih rest
      exact ⟨t++pre,mid,last,x::a,b,c,
        by rw [u,List.append_assoc],by rw [v,List.cons_append],.cons first left,center,right⟩

theorem inTree {before tree after : List Node} {offset : Nat} {x : Node}
    (foundHere : tree[offset]? = some x) :
    (before ++ (tree++after))[before.length+offset]? = some x ∧
    weight ((before ++ (tree++after)).take (before.length+offset)) =
      weight before + weight (tree.take offset) := by
  have lt : offset < tree.length := (List.getElem?_eq_some_iff.mp foundHere).choose
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left lt,List.take_length_add_append,
    List.take_append_of_le_length (Nat.le_of_lt lt),weightAppend,foundHere]
  exact ⟨rfl,rfl⟩

end Ghost.Range

#print axioms Ghost.Range.forestLayout
#print axioms Ghost.Range.splitForest
#print axioms Ghost.Range.inTree
