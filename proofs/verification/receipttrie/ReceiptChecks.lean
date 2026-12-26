import ReceiptBuild

namespace Ghost.ReceiptTrie

-- The caller captures the receipt byte slices once. The only error at
-- this gate is RootMismatch. Receipt decoding happens after this gate.
def fullRoot (client : Bool) (hash : Digest) (empty : Bytes) (values : List Bytes)
    (paths : Paths) :=
  root client hash empty [] (lookup values.length (fun i => values[i]!)) paths

def checkedBytes (hash : Digest) (empty expected : Bytes) (values : List Bytes) :=
  let actual := fullRoot true hash empty values ((visits values.length).map indexKey)
  if actual = expected then some values else none

theorem checkedIff {hash empty expected values output}
    (size : values.length ≤ 2^64) :
    checkedBytes hash empty expected values = some output ↔
      fullRoot false hash empty values ((baseline values.length).map key) = expected ∧ output = values := by
  unfold checkedBytes fullRoot
  rw [sameRoot hash empty [] [] _ size]
  dsimp only
  split <;> simp_all [eq_comm]

theorem mismatched {hash empty expected values}
    (size : values.length ≤ 2^64)
    (bad : fullRoot false hash empty values ((baseline values.length).map key) ≠ expected) :
    checkedBytes hash empty expected values = none := by
  unfold checkedBytes fullRoot
  rw [sameRoot hash empty [] [] _ size]
  exact if_neg bad

section Topics

variable {α : Type}

def store (xs : List α) : List α × List α :=
  if xs.length ≤ 2 then (xs, []) else (xs.take 2, xs)

def pushTopic (state : List α × List α) (topic : α) :=
  if state.1.length < 2 then (state.1 ++ [topic], state.2)
  else
    let full := if state.2.isEmpty then state.1 else state.2
    (state.1, full ++ [topic])

def visitTopics (xs : List α) :=
  let state := xs.foldl pushTopic ([], [])
  if state.2.isEmpty then state.1 else state.2

theorem pushExact (xs : List α) (topic : α) :
    pushTopic (store xs) topic = store (xs ++ [topic]) := by
  by_cases few : xs.length < 2
  · simp [store, pushTopic, few, show xs.length ≤ 2 by omega]
    omega
  have le : 2 ≤ xs.length := by omega
  by_cases equal : xs.length = 2
  · simp [store, pushTopic, equal, List.take_append_of_le_length le, List.take_of_length_le (Nat.le_of_eq equal)]
  have longer : ¬xs.length ≤ 2 := by omega
  have nonempty : xs.isEmpty = false := by
    cases xs with
    | nil => simp at longer
    | cons a xs => rfl
  simp [store, pushTopic, longer, List.take_append_of_le_length le, nonempty,
    Nat.min_eq_left le, show ¬xs.length + 1 ≤ 2 by omega]

theorem topicState (old xs : List α) :
    xs.foldl pushTopic (store old) = store (old ++ xs) := by
  induction xs generalizing old with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, pushExact, ih]; simp

theorem topicsPreserved (xs : List α) : visitTopics xs = xs := by
  have h := topicState [] xs
  rw [List.nil_append, show store ([] : List α) = ([],[]) by rfl] at h
  unfold visitTopics
  rw [h]
  by_cases small : xs.length ≤ 2
  · simp [store, small]
  · have nonempty : xs.isEmpty = false := by
      cases xs with
      | nil => simp at small
      | cons a xs => rfl
    simp [store, small, nonempty]

theorem inlinePair (xs : List α) (small : xs.length ≤ 2) :
    xs.foldl pushTopic ([], []) = (xs, []) := by
  have h := topicState [] xs
  rw [List.nil_append, show store ([] : List α) = ([],[]) by rfl] at h
  simpa only [store, if_pos small] using h

end Topics
end Ghost.ReceiptTrie

#print axioms Ghost.ReceiptTrie.checkedIff
#print axioms Ghost.ReceiptTrie.mismatched
#print axioms Ghost.ReceiptTrie.pushExact
#print axioms Ghost.ReceiptTrie.topicState
#print axioms Ghost.ReceiptTrie.topicsPreserved
#print axioms Ghost.ReceiptTrie.inlinePair
