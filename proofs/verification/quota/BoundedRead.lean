import Std
import BudgetRows

namespace Ghost.Quota

def capacity := 2^depth
def probes := depth+1

inductive Record where
  | missing
  | stored (height : Nat)
  | failed
  deriving DecidableEq

abbrev Reader := Nat → Record

structure Answer where
  count : Option Nat
  positions : List Nat
  fetched : Nat
  deriving DecidableEq

def returned (lo : Nat) : Answer := ⟨some lo,[],0⟩
def stopped : Answer := ⟨none,[],0⟩

def add (i f : Nat) (r : Answer) : Answer :=
  ⟨r.count,i::r.positions,f+r.fetched⟩

def middle (lo hi : Nat) := lo + (hi-lo)/2

-- Fuel distinguishes the proved bound from unbounded recursion.
def search (read : Reader) (atHeight : Nat) : Nat → Nat → Nat → Answer
  | 0, lo, hi => if lo < hi then stopped else returned lo
  | steps+1, lo, hi =>
    if lo < hi then
      let i := middle lo hi
      match read i with
      | .failed => add i 0 stopped
      | .missing => add i 0 (search read atHeight steps lo i)
      | .stored height =>
        if height ≤ atHeight then add i 1 (search read atHeight steps (i+1) hi)
        else add i 1 (search read atHeight steps lo i)
    else returned lo

def countAt (read : Reader) (anchor : Nat) :=
  search read anchor probes 0 capacity

def visible (height : Nat) : Record → Bool
  | .stored h => decide (h ≤ height)
  | _ => false

def Prefix (read : Reader) (height endPos : Nat) :=
  ∀ i < capacity, read i ≠ .failed ∧ (visible height (read i) = true ↔ i < endPos)

variable {lo hi fuel k : Nat}

theorem production : capacity = 4294967296 ∧ probes = 33 ∧ capacity < 2^probes := by decide

theorem midpoint (live : lo < hi) :
    lo ≤ middle lo hi ∧ middle lo hi < hi := by unfold middle; omega

theorem halves (live : lo < hi) (short : hi-lo < 2^(fuel+1)) :
    middle lo hi-lo < 2^fuel ∧ hi-(middle lo hi+1) < 2^fuel := by
  rw [Nat.pow_succ] at short
  unfold middle
  omega

theorem wordSafety (live : lo < hi) (legal : hi ≤ capacity) :
    hi-lo < 2^64 ∧ middle lo hi < 2^32 ∧ middle lo hi+1 < 2^64 := by
  have eq := production.1
  have mid := midpoint live
  omega

theorem finished (read : Reader) (height fuel lo : Nat) :
    search read height fuel lo lo = returned lo := by
  cases fuel <;> simp [search]

theorem alwaysBounded (read : Reader) (height fuel lo hi : Nat) :
    let result := search read height fuel lo hi
    result.positions.length ≤ fuel ∧ result.fetched ≤ result.positions.length ∧
    ∀ i ∈ result.positions, lo ≤ i ∧ i < hi := by
  induction fuel generalizing lo hi with
  | zero => simp [search]; split <;> simp [returned,stopped]
  | succ k ih =>
    dsimp only
    rw [search]
    split
    · rename_i live
      have mid := midpoint live
      have left := ih lo (middle lo hi)
      have right := ih (middle lo hi+1) hi
      dsimp only at left right ⊢
      split
      · simp [add,stopped,mid]
      · simp [add,mid]
        exact ⟨left.1,by omega,fun i mem => ⟨(left.2.2 i mem).1,by have := left.2.2 i mem; omega⟩⟩
      · split
        · simp [add,mid]
          exact ⟨right.1,by omega,fun i mem => ⟨by have := right.2.2 i mem; omega,(right.2.2 i mem).2⟩⟩
        · simp [add,mid]
          exact ⟨left.1,by omega,fun i mem => ⟨(left.2.2 i mem).1,by have := left.2.2 i mem; omega⟩⟩
    · simp [returned]

end Ghost.Quota

#print axioms Ghost.Quota.production
#print axioms Ghost.Quota.midpoint
#print axioms Ghost.Quota.halves
#print axioms Ghost.Quota.wordSafety
#print axioms Ghost.Quota.finished
#print axioms Ghost.Quota.alwaysBounded
