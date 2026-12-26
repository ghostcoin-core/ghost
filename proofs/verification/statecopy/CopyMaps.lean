import CopyLayout

namespace Ghost.StateCopy

variable {α : Type}

theorem written (m : Rows α) (k : Nat) (v : Option α) :
    write m k v k = v := by simp [write]

theorem unrelated (m : Rows α) (k j : Nat) (v : Option α) (ne : j ≠ k) :
    write m k v j = m j := by simp [write, ne]

theorem prefixCopy (b : List UInt8) : copyInto (List.replicate b.length 0) b = b := by
  simp [copyInto]

theorem nilCopy : copyBytes none = none := by rfl

theorem emptySliceCopy : copyBytes (some []) = some [] := by rfl

theorem copiedBytes (b : Stored) : copyBytes b = b := by
  cases b with
  | none => exact nilCopy
  | some xs => simp only [copyBytes, prefixCopy]

theorem nilDistinct (b : List UInt8) : copyBytes none ≠ copyBytes (some b) := by
  simp [copiedBytes]

theorem fillAt (src : Rows α) (order : List Nat) (dst : Rows α) (k : Nat) :
    fill src order dst k = if k ∈ order then src k else dst k := by
  induction order generalizing dst with
  | nil => simp [fill]
  | cons a as ih =>
    change fill src as (write dst a (src a)) k = _
    rw [ih]
    by_cases h : k ∈ as
    · simp [h]
    · by_cases eq : k = a
      · subst a
        simp [h, written]
      · simp [h, eq, unrelated]

theorem fillComplete (src : Rows α) (order : List Nat) (all : Covers src order) :
    fill src order emptyRows = src := by
  funext k
  rw [fillAt]
  cases val : src k with
  | none => simp [emptyRows]
  | some x => simp [all k x val]

theorem fillSplit (src dst : Rows α) (xs ys : List Nat) :
    fill src (xs ++ ys) dst = fill src ys (fill src xs dst) := by
  simp [fill, List.foldl_append]

theorem fillPermutation (src dst : Rows α) {xs ys : List Nat} (p : xs.Perm ys) :
    fill src xs dst = fill src ys dst := by
  funext k
  rw [fillAt, fillAt]
  simp [p.mem_iff]

theorem flatExact (src : Flat) (order : List Nat) (all : Covers src order) :
    copyFlat src order = src := by
  have eq : (fun k => (src k).map copyBytes) = src := by
    funext k
    cases src k <;> simp [copiedBytes]
  unfold copyFlat
  rw [eq, fillComplete src order all]

theorem nestedExact (src : Nested) (order : Traversal) (all : NestedCovers src order) :
    copyNested src order = src := by
  have eq : (fun a => (src a).map fun row => copyFlat row (order.slots a)) = src := by
    funext k
    cases e : src k with
    | none => rfl
    | some row => simp [flatExact row _ (all.2 k row e)]
  unfold copyNested
  rw [eq, fillComplete src order.owners all.1]

theorem copyExact (s : Fields) (o : Orders) (all : Visits s o) : copyFields s o = s := by
  obtain ⟨ha, hs, hoa, hos⟩ := all
  unfold copyFields
  rw [flatExact _ _ ha, nestedExact _ _ hs, flatExact _ _ hoa, nestedExact _ _ hos]

theorem independentOrder (s : Fields) (a b : Orders) (ha : Visits s a) (hb : Visits s b) :
    copyFields s a = copyFields s b := by
  rw [copyExact s a ha, copyExact s b hb]

theorem copyOfCopy (s : Fields) (a b : Orders) (ha : Visits s a) (hb : Visits s b) :
    copyFields (copyFields s a) b = s := by
  rw [copyExact s a ha, copyExact s b hb]

theorem finiteCopies (s : Fields) (orders : List Orders) (valid : ∀ o ∈ orders, Visits s o) :
    orders.foldl copyFields s = s := by
  induction orders with
  | nil => rfl
  | cons o os ih =>
    rw [List.foldl_cons, copyExact s o (valid o (by simp))]
    exact ih (fun x hx => valid x (by simp [hx]))

#print axioms written
#print axioms unrelated
#print axioms prefixCopy
#print axioms nilCopy
#print axioms emptySliceCopy
#print axioms copiedBytes
#print axioms nilDistinct
#print axioms fillAt
#print axioms fillComplete
#print axioms fillSplit
#print axioms fillPermutation
#print axioms flatExact
#print axioms nestedExact
#print axioms copyExact
#print axioms independentOrder
#print axioms copyOfCopy
#print axioms finiteCopies

end Ghost.StateCopy
