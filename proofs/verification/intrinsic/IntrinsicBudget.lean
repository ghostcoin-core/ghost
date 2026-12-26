import IntrinsicArithmetic
import IntrinsicAuth

namespace Ghost.Intrinsic

-- Bytes of payload only. Encoding the surrounding list, integer fields
-- and key material can only increase a transaction's length.
def payload (x : Counts) := x.bytes + x.tuples * 20 + x.keys * 32

-- A sufficient arithmetic bound independent of any pool admission rule.
-- One tuple costs 2400 gas and contains a 20-byte address.
structure Sized (x : Counts) : Prop where
  counted : x.nz ≤ x.bytes
  room : payload x * 120 + 412232 ≤ top

variable {x : Counts} {k : Kind} {s amount : Nat}

theorem schedule : accountLimit = 131072 ∧ proofLimit = 1572864 ∧
    maxInit = 49152 ∧ accountLimit ≤ proofLimit ∧
    proofLimit * 120 + 412232 ≤ top := by decide

theorem envelope (nz : x.nz ≤ x.bytes) {bytes : Nat}
    (cover : payload x ≤ bytes) (bound : bytes ≤ proofLimit) : Sized x := by
  have largest := schedule.2.2.2.2
  exact ⟨nz, by omega⟩

theorem sizes (ok : Sized x) :
    x.bytes < 2^63 ∧ x.tuples < 2^63 ∧ x.keys < 2^63 ∧ x.bytes ≤ top := by
  have room := ok.room
  unfold payload top modulus at *
  omega

theorem routeBounds (d : Destination) (n : Nat) :
    21000 ≤ fixed d ∧ fixed d ≤ 53000 ∧ code d n ≤ n * 2 ∧ surcharge d ≤ 200000 := by
  have start : 21000 ≤ fixed d ∧ fixed d ≤ 53000 := by unfold fixed; split <;> omega
  have words : code d n ≤ n * 2 := by unfold code; split <;> omega
  exact ⟨start.1, start.2, words, by unfold surcharge; split <;> omega⟩

theorem costBound (d : Destination) (nz : x.nz ≤ x.bytes)
    (price : extra k s = some amount) :
    total d x amount ≤ payload x * 120 + 412232 := by
  have fee := (extraBounds price).2.1
  have components := routeBounds d x.bytes
  unfold total raw dataCost accessCost payload
  omega

theorem allWords (d : Destination) (ok : Sized x) (price : extra k s = some amount) :
    x.nz * 16 ≤ top ∧ (x.bytes - x.nz) * 4 ≤ top ∧
    wordSize x.bytes * 2 ≤ top ∧ x.tuples * 2400 ≤ top ∧ x.keys * 1900 ≤ top ∧
    dataCost d x + x.tuples * 2400 ≤ top ∧ raw d x ≤ top ∧
    raw d x + amount ≤ top ∧ total d x amount ≤ top := by
  have within := Nat.le_trans (costBound d ok.counted price) ok.room
  have words := (wordExact (sizes ok).2.2.2).2.1
  unfold total raw dataCost accessCost top modulus at *
  omega

theorem totalExact (d : Destination) (ok : Sized x) (price : extra k s = some amount) :
    projected d x amount = some (total d x amount) := by
  have ⟨_, _, _, _, _, _, base, _, full⟩ := allWords d ok price
  have fee := (extraBounds price).2.1
  rw [exact d ok.counted (sizes ok).2.2.2 base (by unfold top modulus; omega), if_pos full]

theorem noExtraWrap (d : Destination) (ok : Sized x) (price : extra k s = some amount) :
    dataCharge d x = some (dataCost d x) ∧
    accessCharge (dataCost d x) x = raw d x ∧
    addExtra (raw d x) amount d = some (total d x amount) := by
  have ⟨_, _, _, _, _, _, base, _, _⟩ := allWords d ok price
  have rawBytes : dataCost d x ≤ top := by unfold raw at base; omega
  have cost := (accessWord (gas := dataCost d x) (x := x) base).2.2
  have result := totalExact d ok price
  rw [projected, dataExact d ok.counted (sizes ok).2.2.2, if_pos rawBytes,
    Option.bind_some, cost] at result
  exact ⟨by rw [dataExact d ok.counted (sizes ok).2.2.2, if_pos rawBytes], cost, result⟩

theorem minCost (d : Destination) (x : Counts) (price : extra k s = some amount) :
    21544 ≤ total d x amount ∧ (k = .account → 83744 ≤ total d x amount) ∧
    (d = .create → 53544 ≤ total d x amount) ∧
    (d.commit = true → 221544 ≤ total d x amount) := by
  have b := extraBounds price
  have base := (routeBounds d x.bytes).1
  have floor : fixed d + amount + surcharge d ≤ total d x amount := by
    unfold total raw dataCost
    omega
  refine ⟨by omega, fun acc => ?_, fun creation => ?_, fun entry => ?_⟩
  · have := b.2.2.1 acc
    omega
  · have : fixed d = 53000 := by simp [fixed, creation]
    omega
  · have : surcharge d = 200000 := by simp [surcharge, entry]
    omega

theorem routes (x : Counts) (fee : Nat) :
    total .coin x fee = total .call x fee + 200000 ∧
    total .data x fee = total .coin x fee ∧
    total .create x fee = total .call x fee + 32000 + (x.bytes + 31) / 32 * 2 := by
  simp [total, raw, dataCost, fixed, code, surcharge, Destination.commit]
  omega

theorem scheduleGap (d : Destination) (x : Counts) {pk sig : Nat}
    (valid : Ghost.TxGate.schemeSizes s = some (pk, sig))
    {account binding : Nat} (a : extra .account s = some account)
    (b : extra .binding s = some binding) :
    total d x account = total d x binding + sig * 16 + Ghost.TxGate.accountTxVerifyGas s ∧
    total d x binding < total d x account := by
  have delta := accountDifference valid
  rw [a, b, Option.map_some, Option.some.injEq] at delta
  have agree := schemesAgree s
  have smaller := Ghost.TxGate.bindingCheaperThanAccount s account binding
    (agree.1.symm.trans a) (agree.2.symm.trans b)
  unfold total
  omega

end Ghost.Intrinsic

#print axioms Ghost.Intrinsic.schedule
#print axioms Ghost.Intrinsic.envelope
#print axioms Ghost.Intrinsic.sizes
#print axioms Ghost.Intrinsic.routeBounds
#print axioms Ghost.Intrinsic.costBound
#print axioms Ghost.Intrinsic.allWords
#print axioms Ghost.Intrinsic.totalExact
#print axioms Ghost.Intrinsic.noExtraWrap
#print axioms Ghost.Intrinsic.minCost
#print axioms Ghost.Intrinsic.routes
#print axioms Ghost.Intrinsic.scheduleGap
