import NodeFormat

namespace Ghost.Range

-- Only the frames used by the two evaluations are compared. This is
-- an explicit assumption, never a general injectivity claim.
def Binds (K : Hash) (xs ys : List Bytes) :=
  ∀ a ∈ xs, ∀ b ∈ ys, K a = K b → a = b

variable {K : Hash} {xs ys : List Bytes}

theorem subsetBinds {as' bs : List Bytes} (h : Binds K xs ys)
    (left : as' ⊆ xs) (right : bs ⊆ ys) : Binds K as' bs :=
  fun x hx y hy => h x (left hx) y (right hy)

theorem headBind {a b : Bytes} (h : Binds K (a::xs) (b::ys)) :
    (K a = K b → a = b) ∧ Binds K xs ys :=
  ⟨h _ (by simp) _ (by simp),fun x hx y hy =>
    h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩

theorem joint {a b : List Bytes} (h : Binds K (a++xs) (b++ys)) :
    Binds K a b ∧ Binds K xs ys := by
  exact ⟨fun p hp q hq => h p (List.mem_append.mpr (Or.inl hp)) q
    (List.mem_append.mpr (Or.inl hq)),fun p hp q hq => h p (List.mem_append.mpr (Or.inr hp)) q
    (List.mem_append.mpr (Or.inr hq))⟩

theorem recoverRoot {n m : Nat} {a b : Node}
    (nx : n < 2^64) (my : m < 2^64) (left : a.fits) (right : b.fits)
    (eq : rootInput n a = rootInput m b) : n = m ∧ a = b := by
  have s := List.append_cancel_left eq
  obtain ⟨count,bytes⟩ := List.append_inj s (by rw [sizeOfBE,sizeOfBE])
  exact ⟨unambiguous (n := 8) nx my count,unpack left right bytes⟩

theorem childrenFit {l r : Node} (ok : (merge K l r).fits) : l.fits ∧ r.fits := by
  simp only [Node.fits,merge] at *
  omega

theorem recoverPair {a b c d : Node}
    (left : (merge K a b).fits) (right : (merge K c d).fits)
    (bind : K (nodeInput a b) = K (nodeInput c d) → nodeInput a b = nodeInput c d)
    (eq : merge K a b = merge K c d) : a = c ∧ b = d := by
  have s := List.append_cancel_left (bind (congrArg Node.hash eq))
  obtain ⟨lo,hi⟩ := List.append_inj s (by rw [nodeSize,nodeSize])
  obtain ⟨la,lb⟩ := childrenFit left
  obtain ⟨rc,rd⟩ := childrenFit right
  exact ⟨unpack la rc lo,unpack lb rd hi⟩

theorem recoverLeaf {h j : Digest} {w v : Nat}
    (left : w < capacity) (right : v < capacity)
    (bind : K (leafInput h w) = K (leafInput j v) → leafInput h w = leafInput j v)
    (eq : leaf K h w = leaf K j v) : h = j ∧ w = v := by
  have s := List.append_cancel_left (bind (congrArg Node.hash eq))
  have same := unpack (a := ⟨h,w⟩) (b := ⟨j,v⟩) left right s
  exact ⟨congrArg Node.hash same,congrArg Node.work same⟩

end Ghost.Range

#print axioms Ghost.Range.subsetBinds
#print axioms Ghost.Range.headBind
#print axioms Ghost.Range.joint
#print axioms Ghost.Range.recoverRoot
#print axioms Ghost.Range.childrenFit
#print axioms Ghost.Range.recoverPair
#print axioms Ghost.Range.recoverLeaf
