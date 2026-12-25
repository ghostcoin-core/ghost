import IterationStep

namespace Ghost.Iteration
variable {α ε : Type}

-- Normal form for the concrete cache and unread channel prefix. The
-- warm bit indicates that peek has already requested this position.
def stateAt (headers : List (Option ε)) (i : Nat) (warm : Bool) : Cursor ε :=
  let read := if warm then i + 1 else i
  ⟨i, headers.take read, headers.drop read⟩

theorem startAtZero (headers : List (Option ε)) :
    start headers = stateAt headers 0 false := by
  simp [start, stateAt]

theorem cachedPrefix (headers : List (Option ε)) (i : Nat) (warm : Bool) :
    (stateAt headers i warm).cache ++ (stateAt headers i warm).queue = headers ∧
    (stateAt headers i warm).cache.length =
      min (if warm then i + 1 else i) headers.length := by
  simp [stateAt]

theorem exhaustedCache (headers : List (Option ε)) (i : Nat) (warm : Bool)
    (h : headers.length ≤ i) :
    stateAt headers i warm = ⟨i, headers, []⟩ := by
  have h' : headers.length ≤ (if warm then i + 1 else i) := by split <;> omega
  simp only [stateAt, List.take_of_length_le h', List.drop_eq_nil_of_le h']

theorem fetchAt (headers : List (Option ε)) (i : Nat) (warm : Bool) :
    fetch (stateAt headers i warm) = stateAt headers i true := by
  by_cases h : headers.length ≤ i
  · rw [exhaustedCache headers i warm h, exhaustedCache headers i true h]
    simp [fetch, h]
  · cases warm
    · have bound : (headers.take i).length ≤ i := by simp; omega
      simp only [fetch, stateAt, Bool.false_eq_true, ↓reduceIte, bound, List.drop_drop, List.take_add]
    · have bound : ¬ (headers.take (i + 1)).length ≤ i := by
        rw [List.length_take]
        omega
      simp only [fetch, stateAt, ↓reduceIte, bound]

theorem fetchIdempotent (headers : List (Option ε)) (i : Nat) (warm : Bool) :
    fetch (fetch (stateAt headers i warm)) = fetch (stateAt headers i warm) := by
  rw [fetchAt, fetchAt]

theorem cacheLookup (headers : List (Option ε)) (i : Nat) :
    (stateAt headers i true).cache[i]? = headers[i]? :=
  List.getElem?_take_of_lt (Nat.lt_succ_self i)

theorem peekAt (validate : α → Option ε) (blocks : List α) (headers : List (Option ε))
    (i : Nat) (warm : Bool) (block : α) (header : Option ε)
    (hb : blocks[i]? = some block) (hh : headers[i]? = some header) :
    run validate blocks (stateAt headers i warm) .peek =
      some (stateAt headers i true, some (block, ⟨header, false⟩)) := by
  have small := (List.getElem?_eq_some_iff.mp hb).choose
  have pos : (stateAt headers i warm).offset = i := rfl
  simp only [run, pos, if_neg (Nat.not_le.mpr small), fetchAt, hb, cacheLookup, hh,
    peekOnlyHeader]
  rfl

theorem nextAt (validate : α → Option ε) (blocks : List α) (headers : List (Option ε))
    (i : Nat) (warm : Bool) (block : α) (header : Option ε)
    (hb : blocks[i]? = some block) (hh : headers[i]? = some header) :
    run validate blocks (stateAt headers i warm) .next =
      some (stateAt headers (i + 1) false, some (block, step validate block header)) := by
  have small := (List.getElem?_eq_some_iff.mp hb).choose
  have pos : (stateAt headers i warm).offset = i := rfl
  simp only [run, pos, if_neg (Nat.not_le.mpr small), fetchAt, hb, cacheLookup, hh]
  rfl

-- An unavailable result is never interpreted as a successful header.
-- As in the node we assume an open channel at a pending read.
theorem missingResult (validate : α → Option ε) (blocks : List α)
    (headers : List (Option ε)) (i : Nat) (warm : Bool) (op : Op)
    (hb : i < blocks.length) (hh : headers.length ≤ i) :
    run validate blocks (stateAt headers i warm) op = none := by
  have pos : (stateAt headers i warm).offset = i := rfl
  simp [run, pos, Nat.not_le.mpr hb, fetchAt, List.getElem?_eq_getElem hb, cacheLookup,
    List.getElem?_eq_none hh]

theorem peekEnd (validate : α → Option ε) (blocks : List α) (it : Cursor ε)
    (endOfChain : blocks.length ≤ it.offset) :
    run validate blocks it .peek = some (it, none) := by
  simp [run, endOfChain]

theorem nextEnd (validate : α → Option ε) (blocks : List α) (it : Cursor ε)
    (endOfChain : blocks.length ≤ it.offset) :
    run validate blocks it .next = some ({ it with offset := blocks.length + 1 }, none) := by
  simp [run, endOfChain]

theorem readsBeforeStart (blocks : List α) (headers : List (Option ε)) :
    current blocks (start headers) = none ∧
    previous blocks (start headers) = none ∧
    processed (start headers) = 0 ∧
    remaining blocks (start headers) = blocks.length + 1 := by
  simp [start, current, previous, processed, remaining]

theorem readsAfterNext (blocks : List α) (headers : List (Option ε)) (i : Nat) (warm : Bool)
    (h : i < blocks.length) :
    current blocks (stateAt headers (i + 1) warm) = some blocks[i] ∧
    previous blocks (stateAt headers (i + 1) warm) = (if i = 0 then none else blocks[i - 1]?) ∧
    processed (stateAt headers (i + 1) warm) = i + 1 ∧
    remaining blocks (stateAt headers (i + 1) warm) = blocks.length - i := by
  have hi : ¬ i + 1 > blocks.length := by omega
  simp [current, previous, processed, remaining, stateAt, hi, List.getElem?_eq_getElem h]
  cases i <;> simp <;> omega

theorem readsPastEnd (blocks : List α) (headers : List (Option ε)) (warm : Bool) :
    current blocks (stateAt headers (blocks.length + 1) warm) = none ∧
    previous blocks (stateAt headers (blocks.length + 1) warm) = blocks.getLast? ∧
    processed (stateAt headers (blocks.length + 1) warm) = blocks.length + 1 ∧
    remaining blocks (stateAt headers (blocks.length + 1) warm) = 0 := by
  cases blocks <;> simp [stateAt, current, previous, processed, remaining, List.getLast?_eq_getElem?]

theorem firstNonempty (block : α) (blocks : List α) :
    first (block :: blocks) (by simp) = block := rfl

end Ghost.Iteration

#print axioms Ghost.Iteration.startAtZero
#print axioms Ghost.Iteration.cachedPrefix
#print axioms Ghost.Iteration.exhaustedCache
#print axioms Ghost.Iteration.fetchAt
#print axioms Ghost.Iteration.fetchIdempotent
#print axioms Ghost.Iteration.cacheLookup
#print axioms Ghost.Iteration.peekAt
#print axioms Ghost.Iteration.nextAt
#print axioms Ghost.Iteration.missingResult
#print axioms Ghost.Iteration.peekEnd
#print axioms Ghost.Iteration.nextEnd
#print axioms Ghost.Iteration.readsBeforeStart
#print axioms Ghost.Iteration.readsAfterNext
#print axioms Ghost.Iteration.readsPastEnd
#print axioms Ghost.Iteration.firstNonempty
