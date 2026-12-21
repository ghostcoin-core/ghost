import CommitCost

namespace Ghost.Approval

-- Byte strings model the immutable snapshot owned by the page. Connector
-- edits operate on a different copy.
abbrev Bytes := List UInt8

structure Payment where
  chain : Nat
  nonce : Nat
  priority : Nat
  maxPrice : Nat
  gasLimit : Nat
  destination : Option Bytes
  value : Nat
  data : Bytes
  accessList : List (Bytes × List Bytes)
  deriving DecidableEq

structure Intent where
  terms : Offer
  chain : Nat
  genesis : Bytes
  account : Bytes
  to : Bytes
  data : Bytes
  deriving DecidableEq

def expected (r : Intent) : Payment :=
  ⟨r.chain,r.terms.nonce,tip r.terms,price r.terms,gas r.terms,
   some r.to,r.terms.amount,r.data,[]⟩

-- The verifier's successful public output. Its cryptographic correctness
-- and binding to the given chain, genesis and bytes are assumptions.
structure Checked where
  sender : Bytes
  tx : Payment
  hash : Bytes
  deriving DecidableEq

abbrev Verify := Nat → Bytes → Bytes → Option Checked

structure Response where
  sender : Bytes
  reported : Bytes
  snapshot : Bytes
  deriving DecidableEq

def Shape (r : Intent) :=
  r.chain < 2^64 ∧ r.genesis.length = 32 ∧ r.to.length = 20 ∧
  r.data.length = dataLength ∧ r.data.take 2 = [0,3]

def Metadata (r : Intent) (s : Response) :=
  s.sender.length = 20 ∧ s.sender = r.account ∧ s.reported.length = 32 ∧
  0 < s.snapshot.length ∧ s.snapshot.length ≤ envelopeCap

instance (r : Intent) : Decidable (Shape r) := by unfold Shape; infer_instance
instance (r : Intent) (s : Response) : Decidable (Metadata r s) := by unfold Metadata; infer_instance

def checkPayment (v : Verify) (r : Intent) (envelope : Bytes) : Option Bytes := do
  let tx := expected r
  if tx.destination.isNone || tx.value == 0 || decide (maxAmount < tx.value) ||
      decide (tx.data.length ≠ dataLength) || decide (tx.data.take 2 ≠ [0,3]) then none
  else
    let c ← v r.chain r.genesis envelope
    if c.sender ≠ r.account ∨ c.tx ≠ tx then none else some c.hash

variable {v : Verify} {r : Intent} {s : Response} {h b : Bytes}

theorem exactPayment (ok : checkPayment v r b = some h) :
    v r.chain r.genesis b = some ⟨r.account,expected r,h⟩ := by
  simp only [checkPayment] at ok
  split at ok
  · contradiction
  · cases source : v r.chain r.genesis b with
    | none => simp [source] at ok
    | some c =>
      rw [source] at ok
      change (if c.sender ≠ r.account ∨ c.tx ≠ expected r then none else some c.hash) = some h at ok
      split at ok
      · contradiction
      · rename_i comparison
        simp at comparison
        cases c
        simp_all

theorem acceptedPayment (shape : Shape r) (ok : Allowed r.terms)
    (same : v r.chain r.genesis b = some ⟨r.account,expected r,h⟩) :
    checkPayment v r b = some h := by
  have valid : (expected r).destination.isNone = false := rfl
  have nonzero : (expected r).value ≠ 0 := Nat.ne_of_gt ok.1
  have fit : ¬maxAmount < (expected r).value := Nat.not_lt.mpr ok.2.1
  have len : (expected r).data.length = dataLength := shape.2.2.2.1
  have tag : (expected r).data.take 2 = [0,3] := shape.2.2.2.2
  simp [checkPayment,same,valid,nonzero,fit,len,tag]

def approve (v : Verify) (r : Intent) (s : Response) : Option (Bytes × Bytes) := do
  if ¬Metadata r s then none
  else
    let checked ← checkPayment v r s.snapshot
    if checked.length ≠ 32 ∨ checked ≠ s.reported then none
    else some (s.snapshot,s.reported)

theorem authentic (sent : approve v r s = some (b,h)) :
    Metadata r s ∧ b = s.snapshot ∧ h = s.reported ∧
    v r.chain r.genesis b = some ⟨r.account,expected r,h⟩ := by
  simp only [approve] at sent
  split at sent
  · contradiction
  · rename_i shape
    cases verified : checkPayment v r s.snapshot with
    | none => simp [verified] at sent
    | some k =>
      rw [verified] at sent
      change (if k.length ≠ 32 ∨ k ≠ s.reported then none else some (s.snapshot,s.reported)) =
        some (b,h) at sent
      split at sent
      · contradiction
      · rename_i same
        simp at same
        cases Option.some.inj sent
        rw [same.2] at verified
        exact ⟨by simpa using shape,rfl,rfl,exactPayment verified⟩

theorem honest (shape : Shape r) (allowed : Allowed r.terms) (size : Metadata r s)
    (ok : v r.chain r.genesis s.snapshot = some ⟨r.account,expected r,s.reported⟩) :
    approve v r s = some (s.snapshot,s.reported) := by
  simp [approve,size,acceptedPayment shape allowed ok,size.2.2.1]

theorem equalFields {c : Checked} (sent : approve v r s = some (b,h))
    (result : v r.chain r.genesis b = some c) :
    c.sender = r.account ∧ c.hash = h ∧ c.tx.chain = r.chain ∧
    c.tx.nonce = r.terms.nonce ∧ c.tx.priority = tip r.terms ∧
    c.tx.maxPrice = price r.terms ∧ c.tx.gasLimit = gas r.terms ∧
    c.tx.destination = some r.to ∧ c.tx.value = r.terms.amount ∧
    c.tx.data = r.data ∧ c.tx.accessList = [] := by
  have same := (authentic sent).2.2.2
  rw [result] at same
  cases Option.some.inj same
  simp [expected]

theorem changedRequest {other : Intent} (first : approve v r s = some (b,h))
    (second : approve v other s = some (b,h)) (chain : r.chain = other.chain)
    (genesis : r.genesis = other.genesis) :
    r.account = other.account ∧ expected r = expected other := by
  have left := (authentic first).2.2.2
  rw [chain,genesis,(authentic second).2.2.2] at left
  simpa using left.symm

end Ghost.Approval

#print axioms Ghost.Approval.exactPayment
#print axioms Ghost.Approval.acceptedPayment
#print axioms Ghost.Approval.authentic
#print axioms Ghost.Approval.honest
#print axioms Ghost.Approval.equalFields
#print axioms Ghost.Approval.changedRequest
