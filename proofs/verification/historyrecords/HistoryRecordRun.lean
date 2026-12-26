import HistoryRecordShape

namespace Ghost.HistoryRecords

-- An empty outer entry is an empty or nil receipt. Within a receipt
-- none represents a nil log. The API distinguishes these stops
-- from empty receipts when it checks for the first error.
abbrev Tape := List (Option Entry)
abbrev Receipts := List Tape

def flatten (first : Nat) : Receipts → Tape
  | [] => []
  | []::rest => none :: flatten 0 rest
  | (a::row)::rest => (a::row).drop first ++ flatten 0 rest

-- The inner Go loop resumes the next receipt only when it reaches
-- the end of this one without a stop.
def readLogs (resume : Nat → Nat → Nat) : Nat → Nat → Tape → Nat
  | n,s,[] => resume n s
  | n,_,none::_ => n
  | n,s,some x::xs =>
    if ignored x.header then
      if stop n (s+1) then n else readLogs resume n (s+1) xs
    else readLogs resume (n + weight x.header) s xs

def readRows : Nat → Nat → Nat → Receipts → Nat
  | n,_,_,[] => n
  | n,_,_,[]::_ => n
  | n,s,first,(x::row)::rs =>
    readLogs (fun needed skipped => readRows needed skipped 0 rs) n s ((x::row).drop first)

def inspected : Nat → Nat → Tape → List Entry
  | _,_,[] | _,_,none::_ => []
  | n,s,some x::xs =>
    x :: if ignored x.header then
      if stop n (s+1) then [] else inspected n (s+1) xs
    else inspected (n + weight x.header) s xs

def space : List Entry → Nat
  | [] => 0
  | x::xs => weight x.header + space xs

theorem scanRow (rest : Tape) (resume : Nat → Nat → Nat)
    (continuation : ∀ n s, resume n s = n + space (inspected n s rest))
    (row : Tape) (n s : Nat) :
    readLogs resume n s row = n + space (inspected n s (row ++ rest)) := by
  induction row generalizing n s with
  | nil => exact continuation n s
  | cons x xs ih =>
    cases x with
    | none => simp [readLogs,inspected,space]
    | some x =>
      rw [readLogs,List.cons_append,inspected,space]
      cases skip : ignored x.header with
      | false => simp [ih,Nat.add_assoc]
      | true =>
        have zero := (weightBound x.header).2.mpr skip
        cases stop n (s+1) <;> simp [ih,zero,space]

theorem fromOffset (rs : Receipts) (first n s : Nat) :
    readRows n s first rs = n + space (inspected n s (flatten first rs)) := by
  induction rs generalizing first n s with
  | nil => simp [readRows,flatten,inspected,space]
  | cons row rs ih =>
    cases row with
    | nil => simp [readRows,flatten,inspected,space]
    | cons x xs =>
      rw [readRows,flatten]
      exact scanRow _ _ (ih 0) _ n s

theorem resetOffset (first : Nat) (x : Option Entry) (row : Tape) (rs : Receipts) :
    flatten 0 ((x::row)::rs) = (x::row).take first ++ flatten first ((x::row)::rs) := by
  simp [flatten,← List.append_assoc]

theorem inspectedPrefix (xs : Tape) (n s : Nat) :
    (inspected n s xs).map some <+: xs := by
  induction xs generalizing n s with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    cases a with
    | none => exact ⟨none::xs,rfl⟩
    | some x =>
      rw [inspected,List.map_cons]
      refine List.cons_prefix_cons.mpr ⟨rfl,?_⟩
      split
      · split
        · exact ⟨xs,rfl⟩
        · exact ih ..
      · exact ih ..

-- A scan skips at most one unrelated log beyond its estimate. No
-- density assumption or log-shape validation is needed for this bound.
theorem scanCost (xs : Tape) (n s : Nat) (budget : s ≤ n) :
    let seen := inspected n s xs
    seen.length + s ≤ 2 * space seen + n + 1 := by
  induction xs generalizing n s with
  | nil => simp [inspected,space]; omega
  | cons a xs ih =>
    cases a with
    | none => simp [inspected,space]; omega
    | some x =>
      dsimp only
      rw [inspected,List.length_cons,space]
      cases skip : ignored x.header with
      | true =>
        have zero := (weightBound x.header).2.mpr skip
        simp only [if_true,zero,Nat.zero_add]
        split
        · simp [space]; omega
        · next keep =>
          have more := ih n (s+1) (by simp only [stop,decide_eq_true_eq] at keep; omega)
          omega
      | false =>
        have positive := weightBound x.header
        simp [skip] at positive
        simp only [Bool.false_eq_true,if_false]
        have more := ih (n + weight x.header) s (by omega)
        omega

theorem boundedScan (rs : Receipts) (first : Nat) :
    (inspected 0 0 (flatten first rs)).length ≤ 2 * readRows 0 0 first rs + 1 := by
  rw [fromOffset]
  have bound := scanCost (flatten first rs) 0 0 (by decide)
  omega

#print axioms scanRow
#print axioms fromOffset
#print axioms resetOffset
#print axioms inspectedPrefix
#print axioms scanCost
#print axioms boundedScan

end Ghost.HistoryRecords
