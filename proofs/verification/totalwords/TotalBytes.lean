import TotalValue

namespace Ghost.TotalWords

structure Octets where
  b0 : Fin 256
  b1 : Fin 256
  b2 : Fin 256
  b3 : Fin 256
  b4 : Fin 256
  b5 : Fin 256
  b6 : Fin 256
  b7 : Fin 256
  deriving DecidableEq, Repr

def octet (n : Nat) : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩

def bigEndian (v : Limb) : Octets :=
  ⟨octet (v.val / 2^56), octet (v.val / 2^48), octet (v.val / 2^40),
   octet (v.val / 2^32), octet (v.val / 2^24), octet (v.val / 2^16),
   octet (v.val / 2^8), octet v.val⟩

def unpack (b : Octets) : Nat :=
  b.b7.val + 256 * (b.b6.val + 256 * (b.b5.val + 256 * (b.b4.val +
  256 * (b.b3.val + 256 * (b.b2.val + 256 * (b.b1.val + 256 * b.b0.val))))))

theorem octetsFit (b : Octets) : unpack b < radix := by
  unfold unpack radix
  omega

def uint64 (b : Octets) : Limb := ⟨unpack b, octetsFit b⟩

theorem readAfterWrite (v : Limb) : uint64 (bigEndian v) = v := by
  apply Fin.ext
  have r : radix = 18446744073709551616 := rfl
  simp only [uint64, unpack, bigEndian, octet]
  omega

theorem eqOctets {x y : Octets} (h : uint64 x = uint64 y) : x = y := by
  cases x
  cases y
  have eq := congrArg Fin.val h
  simp only [uint64, unpack] at eq
  congr 1 <;> apply Fin.ext <;> omega

theorem writeAfterRead (b : Octets) : bigEndian (uint64 b) = b :=
  eqOctets (readAfterWrite _)

structure StorageWord where
  first : Octets
  second : Octets
  third : Octets
  fourth : Octets
  deriving DecidableEq, Repr

def bigValue (b : StorageWord) : Nat :=
  unpack b.fourth + radix * (unpack b.third + radix * (unpack b.second +
    radix * unpack b.first))

theorem storageFits (b : StorageWord) : bigValue b < limit :=
  valueLt ⟨uint64 b.fourth, uint64 b.third, uint64 b.second, uint64 b.first⟩

def blank : Octets := bigEndian 0

theorem allZeros : unpack blank = 0 := rfl

#print axioms octetsFit
#print axioms readAfterWrite
#print axioms eqOctets
#print axioms writeAfterRead
#print axioms storageFits
#print axioms allZeros

end Ghost.TotalWords
