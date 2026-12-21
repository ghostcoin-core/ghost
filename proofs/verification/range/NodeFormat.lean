import RangeTags
import Std

namespace Ghost.Range

abbrev Digest := Fin (256^32)
abbrev Bytes := List Nat
abbrev Hash := Bytes → Digest
def capacity := 2^128

structure Node where
  hash : Digest
  work : Nat
  deriving DecidableEq

def Node.fits (v : Node) := v.work < capacity

def be : Nat → Nat → Bytes
  | 0,_ => []
  | n+1,x => be n (x/256) ++ [x%256]

def read (s : Bytes) := s.foldl (fun a b => a*256+b) 0

def pack (v : Node) := be 32 v.hash.val ++ be 16 v.work

def leafInput (h : Digest) (w : Nat) := leafTag ++ pack ⟨h,w⟩
def nodeInput (l r : Node) := nodeTag ++ (pack l ++ pack r)
def rootInput (n : Nat) (p : Node) := rootTag ++ (be 8 n ++ pack p)

def leaf (K : Hash) (h : Digest) (w : Nat) : Node := ⟨K (leafInput h w),w⟩
def merge (K : Hash) (l r : Node) : Node := ⟨K (nodeInput l r),l.work+r.work⟩

theorem sizeOfBE (n x : Nat) : (be n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [be,ih]

theorem bytesOnly (n x : Nat) : ∀ b ∈ be n x, b < 256 := by
  induction n generalizing x with
  | zero => simp [be]
  | succ n ih =>
    intro b mem
    rw [be,List.mem_append] at mem
    rcases mem with left|right
    · exact ih _ _ left
    · rw [List.mem_singleton.mp right]
      omega

theorem readBE {x n : Nat} (fits : x < 256^n) : read (be n x) = x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero] at fits
    have eq : x = 0 := by omega
    subst x
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    have small := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr fits)
    rw [be,read,List.foldl_append,List.foldl_cons,List.foldl_nil]
    unfold read at small
    rw [small]
    omega

theorem unambiguous {n x y : Nat} (a : x < 256^n) (b : y < 256^n)
    (eq : be n x = be n y) : x = y := by
  rw [← readBE a,eq,readBE b]

theorem nodeSize (v : Node) : (pack v).length = nodeWidth := by
  rw [pack,List.length_append,sizeOfBE,sizeOfBE]
  rfl

theorem distinctTags :
    leafTag.length = 25 ∧ nodeTag.length = 25 ∧ rootTag.length = 25 ∧
    leafTag ≠ nodeTag ∧ leafTag ≠ rootTag ∧ nodeTag ≠ rootTag := by decide +kernel

theorem shape (h : Digest) (n w : Nat) (p q : Node) :
    (leafInput h w).length = 73 ∧ (nodeInput p q).length = 121 ∧
    (rootInput n p).length = 81 := by
  obtain ⟨a,b,c,_⟩ := distinctTags
  simp only [leafInput,nodeInput,rootInput,List.length_append,sizeOfBE,nodeSize,
    nodeWidth,a,b,c]
  decide

theorem unpack {a b : Node} (left : a.fits) (right : b.fits) (eq : pack a = pack b) :
    a = b := by
  obtain ⟨hash,work⟩ := List.append_inj eq (by rw [sizeOfBE,sizeOfBE])
  have key := Fin.ext (unambiguous a.hash.isLt b.hash.isLt hash)
  have qty := unambiguous (n := 16) left right work
  cases a
  cases b
  simp only at key qty
  rw [key,qty]

end Ghost.Range

#print axioms Ghost.Range.sizeOfBE
#print axioms Ghost.Range.bytesOnly
#print axioms Ghost.Range.readBE
#print axioms Ghost.Range.unambiguous
#print axioms Ghost.Range.nodeSize
#print axioms Ghost.Range.distinctTags
#print axioms Ghost.Range.shape
#print axioms Ghost.Range.unpack
