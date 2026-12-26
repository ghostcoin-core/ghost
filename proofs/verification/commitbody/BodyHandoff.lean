import BodyReceipt

namespace Ghost.CommitBody
open Opening

-- A successful public completion determines all three transaction
-- operands even before an independent Deposit.ok witness is supplied.
theorem prepareResult {k p v b} (h : rustPrepare k p v = some b) :
    b.to = destination k ∧ b.wire = rustPayload p ∧ Allowed k b.value ∧
      nonzero p.fp = true ∧ nonzero p.tag = true ∧ (k = .coinV2 → b.value = v) := by
  cases k with
  | coinV2 =>
    simp only [rustPrepare] at h
    split at h
    · contradiction
    rename_i check
    split at h
    · contradiction
    rename_i fields
    simp [rustConstructor] at check
    simp at fields
    have := Option.some.inj h
    subst b
    exact ⟨rfl,rfl,⟨by dsimp; omega,check.1⟩,fields.1,fields.2,fun _ => rfl⟩
  | dataV2 =>
    simp only [rustPrepare] at h
    split at h
    · contradiction
    rename_i fields
    simp at fields
    have := Option.some.inj h
    subst b
    exact ⟨rfl,rfl,rfl,fields.1,fields.2,by simp⟩

-- A fresh transition has empty slots. The check either fills exactly
-- one slot or returns without assigning either. The data record has
-- no value member; its debit comes from the fixed reserve.
def stored : Kind → Nat → Option Nat
  | .coinV2,v => some v
  | .dataV2,_ => none

theorem noAssignment (to w a g limit) :
    goInstall to w a g limit = none ↔ goState to w a g limit ≠ .ok := by
  unfold goInstall
  split <;> simp_all
  split <;> simp

theorem assignment {k w v g limit}
    (h : goState (some (destination k)) w (some (v : Int)) g limit = .ok) :
    goInstall (some (destination k)) w (some (v : Int)) g limit =
      some (k,goFields w,stored k v.toNat) := by
  rw [goInstall,h,if_pos rfl]
  cases k <;> rfl

theorem debitGuard {k v} (ok : Allowed k v) (balance : Nat) :
    goInsufficient k balance v = true ↔ balance < v := by
  cases k with
  | coinV2 => simp [goInsufficient]
  | dataV2 =>
    change v = nodeReserve at ok
    simp [goInsufficient,ok,nodeReserve,goReserve]

theorem preparedHandoff {k p v b cost limit} (size : Sized p)
    (built : rustPrepare k p v = some b) (gas : cost ≤ limit) :
    fits rustSize (rustCopies p) ∧ goWrite p = some b.wire ∧
    goPool (some b.to) b.wire (some (b.value : Int)) = .ok ∧
    goState (some b.to) b.wire (some (b.value : Int)) (some cost) limit = .ok ∧
    goInstall (some b.to) b.wire (some (b.value : Int)) (some cost) limit =
      some (k,p,stored k b.value) ∧ rustNote b.wire = p.note ∧
    (∀ balance, goInsufficient k balance b.value = true ↔ balance < b.value) := by
  obtain ⟨to,wire,amount,f,t,_⟩ := prepareResult built
  rw [to,wire,poolRoute,gatesAgree _ _ _ gas,poolRoute]
  have parse := (preparedParse size k (some (b.value : Int))).mpr ⟨f,t,b.value,rfl,amount⟩
  have state : goState (some (destination k)) (rustPayload p) (some (b.value : Int))
      (some cost) limit = .ok := by rw [gatesAgree _ _ _ gas, poolRoute, parse]
  refine ⟨rustCopiesFit size, ?_, parse, parse, ?_, noteRoundTrip size, debitGuard amount⟩
  · rw [goEncoder size, t, if_pos rfl]
  · rw [assignment state, roundTrip size]
    simp

theorem preparedDeposit {k p v b} (size : Sized p) (bytes : Octets (rustPayload p))
    (built : rustPrepare k p v = some b) :
    ∃ d, Represents k b.wire (some (b.value : Int)) d ∧ body d = b ∧ fields d = p := by
  obtain ⟨to,wire,amount,f,t,_⟩ := prepareResult built
  have parse := (preparedParse size k (some (b.value : Int))).mpr ⟨f,t,b.value,rfl,amount⟩
  obtain ⟨d,r⟩ := (acceptedIff bytes k _).mp parse
  have entry : d.entry = b.to := by
    rw [to,← r.1]
    unfold Deposit.entry
    cases d.kind <;> rfl
  have value : d.value = b.value := by
    have z := r.2.2.1
    simpa only [Option.some.injEq, Int.ofNat_inj] using (Eq.symm z)
  exact ⟨d,by rw [wire]; exact r,
    by rw [body,entry,value,r.2.1,← wire],
    by rw [← decodeDeposit, r.2.1,roundTrip size]⟩

#print axioms prepareResult
#print axioms noAssignment
#print axioms assignment
#print axioms debitGuard
#print axioms preparedHandoff
#print axioms preparedDeposit

end Ghost.CommitBody
