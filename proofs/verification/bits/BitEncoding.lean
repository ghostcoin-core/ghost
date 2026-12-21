import BitPositions

namespace Ghost.Bits

def encode (n : Nat) : Row := fun i =>
  if i = 31 then product (digit n) else digit n i

def Represents (v : Row) (n : Nat) :=
  bounded v ∧ assertions v ∧ reconstruction v % modulus = n

variable {v w : Row} {n i : Nat}

theorem given (n : Nat) (pos : i < 31) : encode n i = digit n i := by
  rw [encode,if_neg (by omega)]

theorem assigned (n : Nat) : binary (encode n) := by
  intro i pos
  rw [given n pos]
  exact digitBound _ _

theorem assignedAux (n : Nat) : encode n 31 = product (encode n) := by
  unfold product
  rw [given n (by decide : 27 < 31),given n (by decide : 28 < 31),given n (by decide : 29 < 31)]
  rfl

theorem assignedRange (n : Nat) : bounded (encode n) := by
  intro i lim
  have bits := assigned n
  unfold modulus
  by_cases last : i = 31
  · subst i
    rw [assignedAux]
    have := helperRange bits
    omega
  · have := bits i (by omega)
    omega

theorem recover (small : n < modulus) : reconstruction (encode n) = n := by
  have short : n < 2^31 := Nat.lt_trans small (by decide)
  rw [(translated _).1,fromBits (n := n) (v := encode n) (k := 31) (fun _ lt => given n lt),Nat.mod_eq_of_lt short]

theorem complete (small : n < modulus) : Represents (encode n) n := by
  have bounds := assignedRange n
  refine ⟨bounds,(canonical bounds).mpr ⟨assigned n,assignedAux n,?_⟩,?_⟩
  · rwa [recover small]
  · rw [recover small,Nat.mod_eq_of_lt small]

theorem exactReconstruction (ok : Represents v n) :
    reconstruction v = n ∧ n < modulus := by
  have cap := ((canonical ok.1).mp ok.2.1).2.2
  have same := ok.2.2
  rw [Nat.mod_eq_of_lt cap] at same
  exact ⟨same,same ▸ cap⟩

theorem exactWire (ok : Represents v n) (pos : i < 31) :
    v i = (n >>> i) &&& 1 := by
  rw [readBit (binaryRows ok.1 ok.2.1) pos,(exactReconstruction ok).1,shiftMask]

theorem exactLow (ok : Represents v n) (count : i ≤ 31) :
    partialValue v i = n % 2^i := by
  rw [← wiredLow (binaryRows ok.1 ok.2.1) count,(exactReconstruction ok).1]

theorem uniqueRow (one : Represents v n) (two : Represents w n) :
    ∀ i < 32, v i = w i := by
  have same : ∀ j < 31, v j = w j :=
    fun j lt => (exactWire one lt).trans (exactWire two lt).symm
  intro i pos
  by_cases last : i = 31
  · subst i
    rw [helper one.1 one.2.1,helper two.1 two.2.1,product,product,
      same 27 (by decide),same 28 (by decide),same 29 (by decide)]
  · exact same i (by omega)

theorem existenceAndUniqueness (n : Nat) :
    n < modulus ↔ Represents (encode n) n ∧
      ∀ v, Represents v n → ∀ i < 32, v i = encode n i :=
  ⟨fun fit => ⟨complete fit,fun _ ok => uniqueRow ok (complete fit)⟩,
   fun ok => (exactReconstruction ok.1).2⟩

end Ghost.Bits

#print axioms Ghost.Bits.given
#print axioms Ghost.Bits.assigned
#print axioms Ghost.Bits.assignedAux
#print axioms Ghost.Bits.assignedRange
#print axioms Ghost.Bits.recover
#print axioms Ghost.Bits.complete
#print axioms Ghost.Bits.exactReconstruction
#print axioms Ghost.Bits.exactWire
#print axioms Ghost.Bits.exactLow
#print axioms Ghost.Bits.uniqueRow
#print axioms Ghost.Bits.existenceAndUniqueness
