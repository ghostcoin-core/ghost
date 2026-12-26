import HeaderVerify

namespace Ghost.RandomX

-- Any branch beginning with height zero and following the checked
-- number and timestamp rules. The contexts may vary from block to block.
inductive FromGenesis : Header → Prop where
  | genesis {h : Header} (origin : h.number = 0) : FromGenesis h
  | next {p h : Header} {ctx : VerifyContext} {check : Bool} {value : Nat}
      (prior : FromGenesis p) (accepted : verifyHeader ctx p h check value = .ok) :
      FromGenesis h

theorem genesisBound {h : Header} (chain : FromGenesis h) :
    h.number ≤ h.time ∧ h.number < maxTimestamp := by
  induction chain with
  | genesis origin =>
    rw [origin]
    exact ⟨Nat.zero_le _, by decide⟩
  | @next p h ctx check value _ accepted ih =>
    obtain ⟨num, _, _, after, limit, _⟩ := verifyHeader_sound ctx p h check value accepted
    exact ⟨by omega, by omega⟩

-- The API height and recorded prefix length are decoded uint64 values.
-- The marker zero denotes absence, so the slot holds a successor.
def maxHeightWord : Nat := 2^64 - 1

def recordWord (n : Nat) := (n+1) % (2^64)

theorem admittedHeight {h : Header} (chain : FromGenesis h) :
    h.number < maxHeightWord ∧ h.number+1 ≤ 2^63 := by
  have limit := (genesisBound chain).2
  unfold maxTimestamp maxTimestampBits at limit
  unfold maxHeightWord
  omega

theorem representable {n : Nat} (fits : n < maxHeightWord) :
    recordWord n = n+1 := by
  unfold maxHeightWord at fits
  exact Nat.mod_eq_of_lt (by omega)

theorem recordNonzero {h : Header} (chain : FromGenesis h) :
    0 < recordWord h.number ∧ recordWord h.number ≤ 2^63 := by
  obtain ⟨fits, limit⟩ := admittedHeight chain
  rw [representable fits]
  exact ⟨Nat.succ_pos _,limit⟩

theorem onlyWrap {n : Nat} (word : n ≤ maxHeightWord) :
    recordWord n = 0 ↔ n = maxHeightWord := by
  rcases Nat.eq_or_lt_of_le word with rfl | fits
  · decide
  · rw [representable fits]
    omega

structure ListStart where
  last : Nat
  pos : Nat
  deriving DecidableEq

def readStart (n : Nat) (r : ListStart) : Option Nat :=
  if r.last = 0 ∨ r.last - 1 ≠ n then none else some r.pos

-- A failing guard precedes the first write. For permitted heights,
-- noteBlockStart keeps the first position recorded in that block.
def recordStart (n pos : Nat) (r : ListStart) : Option ListStart :=
  if n = maxHeightWord then none
  else if r.last = recordWord n then some r
  else some ⟨recordWord n,pos⟩

theorem guardExact (n pos r) :
    recordStart n pos r = none ↔ n = maxHeightWord := by
  by_cases same : r.last = recordWord n <;> simp [recordStart, same]

theorem readCurrent (n pos : Nat) (r : ListStart) :
    readStart n r = some pos ↔ r.last = n+1 ∧ r.pos = pos := by
  unfold readStart
  split
  · simp; omega
  · simp; omega

theorem changedStart {n : Nat} (fits : n < maxHeightWord) (pos : Nat) (r : ListStart)
    (newBlock : r.last ≠ n+1) :
    recordStart n pos r = some ⟨n+1,pos⟩ := by
  simp [recordStart, representable fits, Nat.ne_of_lt fits, newBlock]

theorem firstPosition {n : Nat} (fits : n < maxHeightWord) (first later : Nat) :
    recordStart n later ⟨n+1,first⟩ = some ⟨n+1,first⟩ := by
  simp [recordStart, representable fits, Nat.ne_of_lt fits]

theorem laterAbsent {a b : Nat} (different : a ≠ b) (pos : Nat) :
    readStart b ⟨a+1,pos⟩ = none := by
  simp [readStart, different]

theorem lookupRoundTrip {h : Header} (chain : FromGenesis h) (pos : Nat) (r : ListStart)
    (earlier : r.last ≤ h.number) :
    recordStart h.number pos r = some ⟨h.number+1,pos⟩ ∧
    readStart h.number ⟨h.number+1,pos⟩ = some pos ∧
    ∀ later, recordStart h.number later ⟨h.number+1,pos⟩ = some ⟨h.number+1,pos⟩ := by
  have fits := (admittedHeight chain).1
  exact ⟨changedStart fits pos r (by omega), (readCurrent _ _ _).mpr ⟨rfl,rfl⟩,
    firstPosition fits pos⟩

theorem heightEndpoints :
    recordWord 0 = 1 ∧ recordWord (2^63-1) = 2^63 ∧
    recordWord (2^64-2) = maxHeightWord ∧ recordWord maxHeightWord = 0 ∧
    recordStart maxHeightWord 3 ⟨0,0⟩ = none := by decide

end Ghost.RandomX

#print axioms Ghost.RandomX.genesisBound
#print axioms Ghost.RandomX.admittedHeight
#print axioms Ghost.RandomX.representable
#print axioms Ghost.RandomX.recordNonzero
#print axioms Ghost.RandomX.onlyWrap
#print axioms Ghost.RandomX.guardExact
#print axioms Ghost.RandomX.readCurrent
#print axioms Ghost.RandomX.changedStart
#print axioms Ghost.RandomX.firstPosition
#print axioms Ghost.RandomX.laterAbsent
#print axioms Ghost.RandomX.lookupRoundTrip
#print axioms Ghost.RandomX.heightEndpoints
