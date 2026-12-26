import IntrinsicRules

namespace Ghost.Intrinsic

def measure (data : List UInt8) (access : List Access) : Counts :=
  ⟨data.length, data.foldl byteStep 0, access.length, access.foldl keyStep 0⟩

def byteCost (b : UInt8) := if b = 0 then 4 else 16
def tupleCost (a : Access) := 2400 + a.keys.length * 1900

-- The loop processes a concrete byte sequence. The equalities also give
-- the counter bound during every prefix of the walk.
theorem scan (data : List UInt8) (start : Nat) :
    let n := data.foldl byteStep start
    n = start + (data.filter (· != 0)).length ∧
    n + (data.filter (· == 0)).length = start + data.length ∧
    n * 16 + (data.filter (· == 0)).length * 4 =
      start * 16 + (data.map byteCost).sum := by
  induction data generalizing start with
  | nil => simp
  | cons b rest ih =>
    dsimp only [List.foldl_cons]
    specialize ih (byteStep start b)
    by_cases z : b = 0 <;> simp [byteStep, byteCost, z] at * <;> omega

theorem keySum (access : List Access) (start : Nat) :
    let n := access.foldl keyStep start
    n = start + (access.map fun a => a.keys.length).sum ∧
    access.length * 2400 + n * 1900 = start * 1900 + (access.map tupleCost).sum := by
  induction access generalizing start with
  | nil => simp
  | cons a rest ih =>
    specialize ih (keyStep start a)
    simp [keyStep, tupleCost] at *
    omega

theorem counts (data : List UInt8) (access : List Access) :
    let c := measure data access
    c.nz ≤ c.bytes ∧ c.bytes - c.nz = (data.filter (· == 0)).length ∧
    c.nz * 16 + (c.bytes - c.nz) * 4 = (data.map byteCost).sum ∧
    c.tuples * 2400 + c.keys * 1900 = (access.map tupleCost).sum := by
  have bytes := scan data 0
  have keys := keySum access 0
  dsimp only [measure]
  omega

theorem scanWords (data : List UInt8) (access : List Access)
    (size : data.length ≤ top)
    (stored : (access.map fun a => a.keys.length).sum < 2^63) :
    data.foldl byteStep 0 ≤ top ∧ access.foldl keyStep 0 < 2^63 := by
  have bytes := scan data 0
  have keys := keySum access 0
  omega

-- Every increment fits, including the int accumulator in StorageKeys on
-- the 64-bit profile. The bound on the entire input also covers each cut.
theorem prefixWords (head tail : List UInt8) (early later : List Access)
    (size : (head ++ tail).length ≤ top)
    (stored : ((early ++ later).map fun a => a.keys.length).sum < 2^63) :
    head.foldl byteStep 0 ≤ top ∧ early.foldl keyStep 0 < 2^63 := by
  simp only [List.length_append] at size
  simp only [List.map_append, List.sum_append_nat] at stored
  exact scanWords head early (by omega) (by omega)

end Ghost.Intrinsic

#print axioms Ghost.Intrinsic.scan
#print axioms Ghost.Intrinsic.keySum
#print axioms Ghost.Intrinsic.counts
#print axioms Ghost.Intrinsic.scanWords
#print axioms Ghost.Intrinsic.prefixWords
