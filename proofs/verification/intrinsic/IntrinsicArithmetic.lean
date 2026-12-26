import IntrinsicCounts

namespace Ghost.Intrinsic

def fixed (d : Destination) : Nat := if d = .create then 53000 else 21000
def code (d : Destination) (n : Nat) : Nat :=
  if d = .create then ((n + 31) / 32) * 2 else 0
def dataCost (d : Destination) (x : Counts) : Nat :=
  fixed d + x.nz * 16 + (x.bytes - x.nz) * 4 + code d x.bytes
def accessCost (x : Counts) := x.tuples * 2400 + x.keys * 1900
def raw (d : Destination) (x : Counts) := dataCost d x + accessCost x
def surcharge (d : Destination) : Nat := if d.commit then 200000 else 0
def total (d : Destination) (x : Counts) (extra : Nat) :=
  raw d x + extra + surcharge d

theorem wordExact {n : Nat} (word : n ≤ top) :
    wordSize n = (n + 31) / 32 ∧ wordSize n ≤ 2^59 ∧
    (n ≤ top - 31 → n + 31 ≤ top) := by
  unfold wordSize top modulus at *
  split <;> omega

theorem wordLeast {n : Nat} (word : n ≤ top) (k : Nat) :
    wordSize n ≤ k ↔ n ≤ k * 32 := by
  rw [(wordExact word).1]
  omega

-- The three checked multiplications in IntrinsicGas reject exactly when
-- the combined base cost and byte/word charges exceed a uint64.
theorem dataExact (d : Destination) {x : Counts} (nz : x.nz ≤ x.bytes)
    (size : x.bytes ≤ top) :
    dataCharge d x = if dataCost d x ≤ top then some (dataCost d x) else none := by
  have words := (wordExact size).1
  unfold dataCharge dataCost fixed code
  by_cases empty : x.bytes = 0
  · have zero : x.nz = 0 := by omega
    by_cases create : d = .create <;> simp [empty, zero, create, top, modulus]
  by_cases create : d = .create
  · simp [empty, create, words, top, modulus]
    repeat' (split <;> try rfl)
    all_goals omega
  · simp [empty, create, top, modulus]
    repeat' (split <;> try rfl)
    all_goals omega

-- The two access-list additions in Go operate directly on uint64. Keep
-- those operations modular until the size bound has been established.
theorem accessResidue (gas : Nat) (x : Counts) :
    accessCharge gas x = (gas + accessCost x) % modulus := by
  unfold accessCharge accessCost
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem accessWord {gas : Nat} {x : Counts} (ok : gas + accessCost x ≤ top) :
    gas + x.tuples * 2400 ≤ top ∧ x.keys * 1900 ≤ top ∧
    accessCharge gas x = gas + accessCost x := by
  rw [accessResidue]
  unfold accessCost top modulus at *
  exact ⟨by omega, by omega, Nat.mod_eq_of_lt (by omega)⟩

theorem extrasExact (d : Destination) {gas extra : Nat} (word : extra ≤ top) :
    addExtra gas extra d =
      if gas + extra + surcharge d ≤ top then some (gas + extra + surcharge d) else none := by
  unfold addExtra surcharge top modulus at *
  by_cases isEntry : d.commit = true <;> simp [isEntry] <;>
    repeat' (split <;> try rfl)
  all_goals omega

theorem machine (d : Destination) {x : Counts} {extra : Nat}
    (nz : x.nz ≤ x.bytes) (size : x.bytes ≤ top) (word : extra ≤ top) :
    projected d x extra =
      let full := raw d x % modulus + extra + surcharge d
      if dataCost d x ≤ top ∧ full ≤ top then some full else none := by
  unfold projected
  rw [dataExact d nz size]
  by_cases fits : dataCost d x ≤ top
  · simp [fits, extrasExact d word, accessResidue, raw]
  · simp [fits]

theorem exact (d : Destination) {x : Counts} {extra : Nat}
    (nz : x.nz ≤ x.bytes) (size : x.bytes ≤ top)
    (access : raw d x ≤ top) (word : extra ≤ top) :
    projected d x extra = if total d x extra ≤ top then some (total d x extra) else none := by
  have room : raw d x < modulus := by unfold top modulus at *; omega
  have fits : dataCost d x ≤ top := by unfold raw at access; omega
  rw [machine d nz size word, Nat.mod_eq_of_lt room]
  simp [fits, total]

theorem listPrice (d : Destination) (data : List UInt8) (access : List Access)
    (extra : Nat) :
    total d (measure data access) extra = fixed d + (data.map byteCost).sum +
      code d data.length + (access.map tupleCost).sum + extra + surcharge d := by
  have prices := counts data access
  unfold total raw dataCost accessCost
  have : (measure data access).bytes = data.length := rfl
  rw [← this]
  omega

-- This is the actual division test before each multiplication in the
-- data path. Acceptance bounds both the product and its addition.
theorem checkedProduct {gas unit n : Nat} (room : gas ≤ top) (positive : 0 < unit) :
    ¬ ((top - gas) / unit < n) ↔ n * unit ≤ top ∧ gas + n * unit ≤ top := by
  rw [Nat.not_lt, Nat.le_div_iff_mul_le positive]
  omega

end Ghost.Intrinsic

#print axioms Ghost.Intrinsic.wordExact
#print axioms Ghost.Intrinsic.wordLeast
#print axioms Ghost.Intrinsic.dataExact
#print axioms Ghost.Intrinsic.accessResidue
#print axioms Ghost.Intrinsic.accessWord
#print axioms Ghost.Intrinsic.extrasExact
#print axioms Ghost.Intrinsic.machine
#print axioms Ghost.Intrinsic.exact
#print axioms Ghost.Intrinsic.listPrice
#print axioms Ghost.Intrinsic.checkedProduct
