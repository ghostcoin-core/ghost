import RoundTrip

namespace Ghost.RecoveryRoundtrip

open PathRecovery

-- A total extension of the node's 32-byte word representation to
-- natural-number labels. All labels in numericTrip are in range.
def word (v : Nat) := be 32 (min v (256^32 - 1))

structure Numeric (b : Base) (xs : StateFinal.Writes) : Prop where
  representation : b.word = word
  old : ∀ k, bound 32 (b.disk k)
  writes : ∀ w ∈ xs, bound 32 w.2

theorem exactWord {v : Nat} (fits : bound 32 v) : word v = be 32 v := by
  unfold bound at fits
  rw [word,Nat.min_eq_left (by omega)]

theorem wordNumber {v : Nat} (fits : bound 32 v) : number (word v) = v := by
  rw [exactWord fits,beRead fits]

theorem wordZero (v : Nat) : word v = StateFinal.zeroWord ↔ v = 0 := by
  have zero : StateFinal.zeroWord = be 32 0 := by decide
  rw [zero]
  constructor
  · intro eq
    have size : bound 32 (min v (256^32-1)) := by unfold bound; omega
    have decoded := congrArg number eq
    rw [word,beRead size,beRead (by decide : 0 < 256^32)] at decoded
    omega
  · intro eq
    subst v
    rfl

variable {b : Base} {p : Point} {xs : StateFinal.Writes} {s : Store}

theorem numericWords (n : Numeric b xs) : Words b := by
  constructor
  · intro v
    rw [n.representation]
    exact beSize _ _
  · intro v
    rw [n.representation]
    exact wordZero v

theorem patchBound (disk : Nat → Nat) (xs : StateFinal.Writes)
    (old : ∀ k, bound 32 (disk k)) (changes : ∀ w ∈ xs, bound 32 w.2) :
    ∀ k, bound 32 (StateFinal.patch disk xs k) := by
  induction xs generalizing disk with
  | nil => exact old
  | cons w xs ih =>
    apply ih (StateFinal.put disk w.1 w.2)
    · intro k
      unfold StateFinal.put
      split
      · exact changes _ List.mem_cons_self
      · exact old k
    · exact fun _ hit => changes _ (List.mem_cons_of_mem _ hit)

theorem numericTrip (n : Numeric b xs) (run : Run b p xs) (fits : Fits b xs)
    (db : Backing s b p) (k : Nat) :
    (readSlot (post s.bg b p) b.owner k).map number = some (StateFinal.patch b.disk xs k) ∧
    (afterRead s b p k).map number = some (b.disk k) := by
  have w := numericWords n
  rw [beforeRead w run,recoveredRead w run fits db,n.representation,
    Option.map_some,Option.map_some,wordNumber (patchBound _ _ n.old n.writes k),wordNumber (n.old k)]
  trivial

theorem pairTrip (b : Base) (x y : Batch) (n : Numeric b (x.writes ++ y.writes))
    (fits : Fits b (x.writes ++ y.writes)) (db : Backing s b (pair b x y)) (k : Nat) :
    (readSlot (post s.bg b (pair b x y)) b.owner k).map number =
      some (StateFinal.patch (StateFinal.patch b.disk x.writes) y.writes k) ∧
    (afterRead s b (pair b x y) k).map number = some (b.disk k) := by
  simpa only [StateFinal.patch,List.foldl_append] using numericTrip n (copiedPair b x y (numericWords n)) fits db k

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.exactWord
#print axioms Ghost.RecoveryRoundtrip.wordNumber
#print axioms Ghost.RecoveryRoundtrip.wordZero
#print axioms Ghost.RecoveryRoundtrip.numericWords
#print axioms Ghost.RecoveryRoundtrip.patchBound
#print axioms Ghost.RecoveryRoundtrip.numericTrip
#print axioms Ghost.RecoveryRoundtrip.pairTrip
