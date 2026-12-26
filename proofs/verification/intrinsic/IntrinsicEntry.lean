import IntrinsicBudget
import Settlement

namespace Ghost.Intrinsic

open Ghost.GasFees (Offer Purchase Eligible Usage buy buyExact enter
  gross charged intrinsicBound receiptBudget returnGas)

inductive Verdict where
  | overflow
  | short
  | initSize
  | ready
  deriving DecidableEq, Repr

structure Entry where
  verdict : Verdict
  purchase : Purchase
  deriving DecidableEq, Repr

-- Only the intrinsic tests are classified here. Assume the fee gate and
-- non-gas checks pass where reached. Commit destinations perform the
-- intrinsic test in checkCommit before the funds check and purchase.
def stage (d : Destination) (x : Counts) (fee : Nat) (o : Offer) (balance pool : Nat) : Entry :=
  let before : Purchase := {status := .ok, balance, pool}
  let first := if d.commit then before else buy o balance pool
  match projected d x fee with
  | none => ⟨.overflow, first⟩
  | some gas =>
    if o.limit < gas then ⟨.short, first⟩ else
      let after := (enter o balance pool gas).1
      if d = .create ∧ x.bytes > maxInit then ⟨.initSize, after⟩
      else ⟨.ready, after⟩

variable {x : Counts} {k : Kind} {s fee : Nat} {d : Destination}
  {o : Offer} {balance pool : Nat}

theorem overflowAt (over : projected d x fee = none) (o : Offer) (balance pool : Nat) :
    stage d x fee o balance pool =
      ⟨.overflow, if d.commit then {status := .ok, balance, pool} else buy o balance pool⟩ := by
  simp [stage, over]

theorem shortOrder (ok : Sized x) (price : extra k s = some fee)
    (short : o.limit < total d x fee) (balance pool : Nat) :
    stage d x fee o balance pool =
      ⟨.short, if d.commit then {status := .ok, balance, pool} else buy o balance pool⟩ := by
  simp [stage, totalExact d ok price, short]

theorem tooLarge (ok : Sized x) (price : extra k s = some fee)
    (funded : Eligible o balance pool) (enough : total .create x fee ≤ o.limit)
    (large : 49152 < x.bytes) :
    let e := stage .create x fee o balance pool
    e.verdict = .initSize ∧ e.purchase.left + total .create x fee = o.limit ∧
      e.purchase.pool + o.limit = pool := by
  have buyRoom := (buyExact funded).2.2.2.1
  have status := (buyExact funded).1
  have initial := (buyExact funded).2.2.2.2.2
  simp [stage, totalExact .create ok price, Nat.not_lt.mpr enough,
    schedule.2.2.1, large, enter, status, initial, buyRoom, Nat.sub_add_cancel enough]

theorem readyIff (ok : Sized x) (price : extra k s = some fee)
    (o : Offer) (balance pool : Nat) (d : Destination) :
    (stage d x fee o balance pool).verdict = .ready ↔
      total d x fee ≤ o.limit ∧ (d = .create → x.bytes ≤ 49152) := by
  simp only [stage, totalExact d ok price, schedule.2.2.1]
  by_cases create : d = .create
  · subst d
    repeat' split
    all_goals simp_all <;> omega
  · simp [create]
    split <;> simp_all <;> omega

theorem entryExact (ok : Sized x) (price : extra k s = some fee)
    (funded : Eligible o balance pool)
    (ready : (stage d x fee o balance pool).verdict = .ready) :
    let p := (stage d x fee o balance pool).purchase
    p.initial = o.limit ∧ p.left + total d x fee = o.limit ∧
    p.balance + Ghost.GasFees.prepay o = balance ∧ p.pool + o.limit = pool := by
  obtain ⟨enough, size⟩ := (readyIff ok price o balance pool d).mp ready
  have permitted : ¬(d = .create ∧ x.bytes > maxInit) := by
    rw [schedule.2.2.1]
    exact fun h => Nat.not_lt.mpr (size h.1) h.2
  have ⟨status, amount, _, room, start, left⟩ := buyExact funded
  simp [stage, totalExact d ok price, Nat.not_lt.mpr enough, permitted,
    enter, status, left, amount, room, start, Nat.sub_add_cancel enough]

theorem pricedLists (data : List UInt8) (access : List Access)
    (room : payload (measure data access) * 120 + 412232 ≤ top)
    (price : extra k s = some fee) (funded : Eligible o balance pool)
    (ready : (stage d (measure data access) fee o balance pool).verdict = .ready) :
    let p := (stage d (measure data access) fee o balance pool).purchase
    p.left + (fixed d + (data.map byteCost).sum + code d data.length +
      (access.map tupleCost).sum + fee + surcharge d) = o.limit := by
  rw [← listPrice d data access fee]
  exact (entryExact ⟨(counts data access).1, room⟩ price funded ready).2.1

-- No fee proof needs to assume the intrinsic amount. The VM must return
-- at most the gas passed to it after the computed intrinsic subtraction.
theorem receipt (ok : Sized x) (price : extra k s = some fee)
    (funded : Eligible o balance pool)
    (ready : (stage d x fee o balance pool).verdict = .ready)
    {u : Usage} (left : u.left ≤ (stage d x fee o balance pool).purchase.left)
    {prior limit : Nat} (allocation : prior + pool = limit) (word : limit < 2^64) :
    total d x fee ≤ gross o u ∧ 4 * total d x fee ≤ 5 * charged o u ∧
    prior + charged o u < 2^64 ∧
    prior + charged o u + returnGas o u (stage d x fee o balance pool).purchase.pool = limit := by
  obtain ⟨_, taken, _, room⟩ := entryExact ok price funded ready
  have reserve := (buyExact funded).2.2.2.1
  have within : u.left + total d x fee ≤ o.limit := by omega
  have ⟨rawBound, postBound⟩ := intrinsicBound within
  have poolSame : (stage d x fee o balance pool).purchase.pool = (buy o balance pool).pool := by
    omega
  rw [poolSame]
  exact ⟨rawBound, postBound, receiptBudget funded (by omega) allocation word⟩

-- Start with a valid decoded shape, actual bytes and actual access tuples.
-- There is no supplied intrinsic amount, byte count or gas premium.
theorem fromLists (k : Kind) (d : Destination) (data : List UInt8) (access : List Access)
    {s pk sig : Nat} (shape : Ghost.TxGate.schemeSizes s = some (pk, sig))
    (fits : payload (measure data access) ≤ proofLimit) :
    let bill := fixed d + (data.map byteCost).sum + code d data.length +
      (access.map tupleCost).sum + keyPrice k s pk sig + surcharge d
    (extra k s).bind (projected d (measure data access)) = some bill ∧ bill ≤ top := by
  have ok := envelope (counts data access).1 fits (Nat.le_refl _)
  have fee := byScheme k shape
  have ⟨_, _, _, _, _, _, _, _, full⟩ := allWords d ok fee
  dsimp only
  rw [← listPrice d data access (keyPrice k s pk sig), fee, Option.bind_some]
  exact ⟨totalExact d ok fee, full⟩

end Ghost.Intrinsic

#print axioms Ghost.Intrinsic.overflowAt
#print axioms Ghost.Intrinsic.shortOrder
#print axioms Ghost.Intrinsic.tooLarge
#print axioms Ghost.Intrinsic.readyIff
#print axioms Ghost.Intrinsic.entryExact
#print axioms Ghost.Intrinsic.pricedLists
#print axioms Ghost.Intrinsic.receipt
#print axioms Ghost.Intrinsic.fromLists
