import PeakLayout

namespace Ghost.Range

structure Slot where
  left : List Nat
  height : Nat
  right : List Nat
  offset : Nat
  deriving DecidableEq

def Slot.prepend (k : Nat) (s : Slot) := {s with left := k::s.left}

def locate : List Nat → Nat → Option Slot
  | [],_ => none
  | h::hs,i =>
    if i < 2^h then some ⟨[],h,hs,i⟩
    else (locate hs (i-2^h)).map (Slot.prepend h)

structure Covers (hs : List Nat) (i : Nat) (s : Slot) : Prop where
  split : hs = s.left ++ s.height :: s.right
  index : i = size s.left + s.offset
  valid : s.offset < 2^s.height

variable {hs : List Nat} {slot : Slot} {i n : Nat}

theorem found (eq : locate hs i = some slot) : Covers hs i slot := by
  induction hs generalizing i slot with
  | nil => contradiction
  | cons h hs ih =>
    rw [locate] at eq
    split at eq
    · cases eq
      exact ⟨rfl,by simp [size],by assumption⟩
    · obtain ⟨s,hits,rfl⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨shape,idx,small⟩ := ih hits
      exact ⟨by simp only [Slot.prepend,List.cons_append]; rw [← shape],
        by simp only [Slot.prepend,size]; omega,small⟩

theorem firstCover (ok : Covers hs i slot) : locate hs i = some slot := by
  obtain ⟨l,k,r,o⟩ := slot
  obtain ⟨rfl,rfl,lt⟩ := ok
  change locate (l ++ k::r) (size l + o) = some ⟨l,k,r,o⟩
  change o < 2^k at lt
  induction l with
  | nil => simp [size,locate,lt]
  | cons h l ih =>
    rw [List.cons_append,locate,size,if_neg (by omega : ¬2^h+size l+o < 2^h),
      show 2^h+size l+o-2^h = size l+o by omega,ih]
    rfl

theorem onePeak {other : Slot} (a : Covers hs i slot) (b : Covers hs i other) :
    slot = other := Option.some.inj ((firstCover a).symm.trans (firstCover b))

theorem partition (room : i < size hs) : ∃ s, locate hs i = some s := by
  induction hs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i room)
  | cons h hs ih =>
    rw [size] at room
    rw [locate]
    split
    · exact ⟨_,rfl⟩
    · obtain ⟨s,hit⟩ := ih (i := i - 2^h) (by omega)
      exact ⟨s.prepend h,by rw [hit]; rfl⟩

theorem locateExact (fits : n < 2^64) :
    (∃ s, locate (peaks n) i = some s) ↔ i < n := by
  have count := totalLeaves fits
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨shape,idx,lt⟩ := found h
    rw [shape,appendSize,size] at count
    omega
  · intro lt
    exact partition (by omega)

theorem safePosition (fits : n < 2^64) (ok : Covers (peaks n) i slot) :
    slot.height < 64 ∧ slot.left.length + slot.right.length < 64 ∧
    size slot.left ≤ i ∧ i < size slot.left + 2^slot.height ∧
    size slot.left + 2^slot.height ≤ n := by
  obtain ⟨len,maximum⟩ := peakLimit n 64
  have count := totalLeaves fits
  change (peaks n).length ≤ 64 at len
  obtain ⟨shape,idx,small⟩ := ok
  have inside : slot.height ∈ peaks n := by rw [shape]; simp
  rw [shape,appendSize,size] at count
  rw [shape,List.length_append,List.length_cons] at len
  exact ⟨maximum _ inside,by omega,by omega,by omega,by omega⟩

end Ghost.Range

#print axioms Ghost.Range.found
#print axioms Ghost.Range.firstCover
#print axioms Ghost.Range.onePeak
#print axioms Ghost.Range.partition
#print axioms Ghost.Range.locateExact
#print axioms Ghost.Range.safePosition
