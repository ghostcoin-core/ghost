import TotalArith
import SupplyEquation

namespace Ghost.TotalWords

/-- The view of the totals account used by the counter helpers. Storage
    is total so equality at an unrelated key is observable. -/
structure Account where
  nonce : Nat
  cells : StorageWord → StorageWord

abbrev Store := Option Account

def empty : Account := ⟨0, fun _ => bytes32 (words 0)⟩

def atAccount (s : Store) : Account := s.getD empty

def write (a : Account) (key v : StorageWord) : Account :=
  {a with cells := fun k => if k = key then v else a.cells k}

def load (s : Store) (key : StorageWord) : Counter :=
  set32 ((atAccount s).cells key)

def read (s : Store) (i : Limb) : Nat := value (load s (slot i))

def book (s : Store) : Escrow.Book :=
  ⟨read s totalIn, read s totalOut, read s totalEscrow⟩

theorem bounded (s : Store) (i : Limb) : read s i < limit := valueLt _

theorem bookFits (s : Store) : (book s).fits :=
  ⟨bounded s totalIn, bounded s totalOut, bounded s totalEscrow⟩

theorem missing (i : Limb) : read none i = 0 := by
  change value (set32 (bytes32 (words 0))) = 0
  rw [setBytes, zeroValue]

theorem initial : book none = ⟨0, 0, 0⟩ := by
  simp only [book, missing]

theorem exactWrite (a : Account) (i : Limb) (v : Counter) :
    read (some (write a (slot i) (bytes32 v))) i = value v := by
  simp [read, load, atAccount, write, setBytes]

theorem frameWrite (a : Account) (i j : Limb) (v : Counter) (h : j ≠ i) :
    read (some (write a (slot i) (bytes32 v))) j = read (some a) j := by
  simp [read, load, atAccount, write, slotEq, h]

theorem nonceWrite (a : Account) (k v : StorageWord) : (write a k v).nonce = a.nonce :=
  rfl

#print axioms bounded
#print axioms bookFits
#print axioms missing
#print axioms initial
#print axioms exactWrite
#print axioms frameWrite
#print axioms nonceWrite

end Ghost.TotalWords
