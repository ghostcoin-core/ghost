import CacheRead

namespace Ghost.CacheCut

-- One rule per effect on the cache. Publication is a single successful
-- OnceLock initialization. A read may publish any number of such slots,
-- even stopping after a sibling query or while a higher slot is being built.
inductive Reachable (d : Nat) : Nat → Cache α → Prop
  | sentinel : Reachable d 0 (cold α)
  | borrowed (n : Nat) : Reachable d n (cut d (cold α) 0 n)
  | append {n : Nat} {c : Cache α} (src : Reachable d n c) (low : Nat) (atMost : low ≤ n) :
      Reachable d (n+1) (cut d c low (n+1))
  | rewind {n : Nat} {c : Cache α} (src : Reachable d (n+1) c) (low : Nat) (atMost : low ≤ n) :
      Reachable d n (cut d c low n)
  | fill {n k i : Nat} {c : Cache α} (src : Reachable d n c)
      (inside : k < d) (bound : i ≤ index n k) (empty : (c k).slot i = none)
      (children : ReadyAt c k i) (a : α) :
      Reachable d n (publish c k i a)
  | clone {n : Nat} {src : Timeline α} (valid : ∀ t, Reachable d n (src t))
      (shared : Shared src) (clock : Clock) (order : Ordered d clock) :
      Reachable d n (copied src clock)

theorem invariant {c : Cache α} {d n : Nat} (r : Reachable d n c) : Valid d n c := by
  induction r with
  | sentinel => exact newValid _
  | borrowed n => exact bulkValid _ _
  | append _ low atMost ih => exact cutValid ih (by omega) (by omega)
  | rewind _ low atMost ih => exact cutValid ih atMost (by omega)
  | fill _ _ bound empty children a ih => exact publishValid ih bound empty children a
  | clone _ shared clock order ih => exact cloneValid ih shared order

-- The live client uses 40 rows and has an addressable sentinel even at last = 0.
theorem actualDepth : depth = 40 := by decide

theorem parentRequiresChild {c : Cache α} {d last : Nat} (r : Reachable d last c)
    {k i : Nat} (above : k + 1 < d) (bound : i ≤ index last k)
    (parentSet : (c (k+1)).slot (parent i) ≠ none) :
    (c k).slot i ≠ none := fun missing => parentSet ((invariant r).support k i above bound missing)

theorem exactUpdate {c : Cache α} {n : Nat} (r : Reachable depth n c)
    {low last : Nat} (le : low ≤ last) :
    cut depth c low last = full depth c low last := cutExact (invariant r) le

-- Substitution is valid for any deterministic subsequent root or witness
-- read, even when it publishes values that will be observed by later calls.
theorem sameRead {c : Cache α} {n : Nat} (r : Reachable depth n c)
    {low last : Nat} (le : low ≤ last) (read : Cache α → β) :
    read (cut depth c low last) = read (full depth c low last) :=
  congrArg read (exactUpdate r le)

theorem afterAppend {c : Cache α} {n : Nat} (r : Reachable depth n c)
    {low : Nat} (le : low ≤ n) :
    Reachable depth (n+1) (full depth c low (n+1)) := by
  rw [← exactUpdate r (show low ≤ n+1 by omega)]
  exact .append r low le

theorem afterRewind {c : Cache α} {n : Nat} (r : Reachable depth (n+1) c)
    {low : Nat} (le : low ≤ n) :
    Reachable depth n (full depth c low n) := by
  rw [← exactUpdate r le]
  exact .rewind r low le

#print axioms invariant
#print axioms actualDepth
#print axioms parentRequiresChild
#print axioms exactUpdate
#print axioms sameRead
#print axioms afterAppend
#print axioms afterRewind

end Ghost.CacheCut
