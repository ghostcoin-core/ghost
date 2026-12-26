namespace Ghost.Confirmation

-- A token denotes a complete captured byte string. Its length and first
-- byte are exposed for the gates that inspect them directly.
structure Blob where
  token : Nat
  size : Nat
  kind : Nat
  deriving DecidableEq

abbrev maxItems : Nat := 4096
abbrev maxListBytes : Nat := 67108864

def shape (n m : Nat) := n == m && decide (1 ≤ n ∧ n ≤ maxItems)

def fits (available : Nat) : List Blob → Bool
  | [] => true
  | row :: rows => row.size != 0 && decide (row.size ≤ available) &&
      fits (available-row.size) rows

def legal (rows : List Blob) : Prop :=
  (∀ row ∈ rows, 0 < row.size) ∧ (rows.map Blob.size).sum ≤ maxListBytes

theorem fitsIff (available : Nat) (rows : List Blob) :
    fits available rows = true ↔
      (∀ row ∈ rows, 0 < row.size) ∧ (rows.map Blob.size).sum ≤ available := by
  induction rows generalizing available with
  | nil => simp [fits]
  | cons row rows ih =>
    simp [fits,ih]
    constructor
    · rintro ⟨⟨nonzero,bound⟩,valid,total⟩
      exact ⟨⟨by omega,valid⟩,by omega⟩
    · rintro ⟨⟨positive,valid⟩,total⟩
      exact ⟨⟨by omega,by omega⟩,valid,by omega⟩

theorem shapeIff (n m : Nat) :
    shape n m = true ↔ n = m ∧ 1 ≤ n ∧ n ≤ 4096 := by
  simp [shape,maxItems]

-- The iterator's matching positions in encounter order. check_pair asks
-- for the first two results, rejecting both an empty and a non-singleton run.
def positions (digest : Blob → Nat) (sent : Nat) : List Blob → List Nat
  | [] => []
  | row :: rows =>
    let later := (positions digest sent rows).map Nat.succ
    if digest row = sent then 0 :: later else later

theorem neverTwice (digest : Blob → Nat) (sent : Nat) (rows : List Blob) :
    (positions digest sent rows).Nodup := by
  induction rows with
  | nil => simp [positions]
  | cons row rows ih =>
    have unique : ((positions digest sent rows).map Nat.succ).Nodup := by
      unfold List.Nodup at *
      rw [List.pairwise_map]
      exact ih.imp (fun ne eq => ne (Nat.succ.inj eq))
    by_cases matchesHash : digest row = sent <;> simp [positions,matchesHash,unique]

theorem positionIff (digest : Blob → Nat) (sent : Nat) (rows : List Blob) (i : Nat) :
    i ∈ positions digest sent rows ↔ ∃ row, rows[i]? = some row ∧ digest row = sent := by
  induction rows generalizing i with
  | nil => simp [positions]
  | cons row rows ih =>
    by_cases same : digest row = sent <;> cases i <;>
      simp [positions,same,ih]

theorem singleton {indices : List Nat} (unique : indices.Nodup) (i : Nat) :
    indices = [i] ↔ i ∈ indices ∧ ∀ j ∈ indices, j = i := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨mem,only⟩
    cases indices with
    | nil => contradiction
    | cons k rest =>
      have eq := only k (by simp)
      subst k
      have absent := (List.nodup_cons.mp unique).1
      have empty : rest = [] := by
        cases rest with
        | nil => rfl
        | cons j xs =>
          have o := only j (by simp)
          subst j
          simp at absent
      rw [empty]

def sole (digest : Blob → Nat) (sent : Nat) (rows : List Blob) (i : Nat) :=
  (∃ row, rows[i]? = some row ∧ digest row = sent) ∧
  ∀ j row, rows[j]? = some row → digest row = sent → j = i

theorem uniqueIff (digest : Blob → Nat) (sent : Nat) (rows : List Blob) (i : Nat) :
    positions digest sent rows = [i] ↔ sole digest sent rows i := by
  rw [singleton (neverTwice ..)]
  simp only [positionIff,sole]
  constructor
  · rintro ⟨m,only⟩
    exact ⟨m,fun j row h ok => only j ⟨row,h,ok⟩⟩
  · rintro ⟨m,only⟩
    exact ⟨m,fun j ⟨row,h,ok⟩ => only j row h ok⟩

theorem oneIndex {digest : Blob → Nat} {sent i j : Nat} {rows : List Blob}
    (first : sole digest sent rows i) (second : sole digest sent rows j) : i = j := by
  obtain ⟨row,h,ok⟩ := first.1
  exact second.2 i row h ok

end Ghost.Confirmation

#print axioms Ghost.Confirmation.fitsIff
#print axioms Ghost.Confirmation.shapeIff
#print axioms Ghost.Confirmation.neverTwice
#print axioms Ghost.Confirmation.positionIff
#print axioms Ghost.Confirmation.singleton
#print axioms Ghost.Confirmation.uniqueIff
#print axioms Ghost.Confirmation.oneIndex
