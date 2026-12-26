import RevealAgreement

namespace Ghost.Confirmation

abbrev reserve : Nat := 250000000000000000
abbrev maxAmount : Nat := 79228162514264337593543950335
abbrev maxEnvelope : Nat := 9902

structure AccountTx where
  chain : Nat
  destination : Tree
  value : Nat
  dataSize : Nat
  version : Nat
  fingerprint : Nat
  note : Nat
  salt : Nat
  otherFields : Nat -- all remaining transaction bytes
  deriving DecidableEq

structure Request where
  genesis : Nat
  tx : AccountTx
  sender : Nat
  scheme : Nat
  deriving DecidableEq

structure Signed where
  tx : AccountTx
  sender : Nat
  scheme : Nat
  digest : Nat
  deriving DecidableEq

structure Operations where
  codec : Codec
  logs : Logs
  verifyEnvelope : Blob → Nat → Nat → Option Signed
  coinLeaf : Nat → Nat → Nat
  dataLeaf : Nat → Nat

def fundingCheck (o : Operations) (request : Request) (p : Pair) : Verdict Nat :=
  pass (decide (p.tx.size ≤ maxEnvelope)) .funding <|
  need (o.verifyEnvelope p.tx request.tx.chain request.genesis) .funding fun signed =>
  pass (decide (signed.sender = request.sender ∧ signed.scheme = request.scheme ∧
      signed.tx = request.tx)) .funding (.ok signed.digest)

theorem fundingIff (o : Operations) (r : Request) (p : Pair) (sent : Nat) :
    fundingCheck o r p = .ok sent ↔ p.tx.size ≤ maxEnvelope ∧
      o.verifyEnvelope p.tx r.tx.chain r.genesis = some ⟨r.tx,r.sender,r.scheme,sent⟩ := by
  simp only [fundingCheck,passIff,decide_eq_true_eq,needIff,Verdict.ok.injEq]
  constructor
  · rintro ⟨limit,⟨tx,sender,scheme,digest⟩,signed,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨limit,signed⟩
  · rintro ⟨limit,signed⟩
    exact ⟨limit,_,signed,⟨rfl,rfl,rfl⟩,rfl⟩

structure Target where
  account : Tree
  tag : Nat
  leaf : Nat
  amount : Option Nat
  deriving DecidableEq

def coinTarget (o : Operations) (tx : AccountTx) : Target :=
  ⟨.coin,o.logs.tags.commitCoin,o.coinLeaf tx.fingerprint tx.value,some tx.value⟩

def dataTarget (o : Operations) (tx : AccountTx) : Target :=
  ⟨.data,o.logs.tags.commitData,o.dataLeaf tx.fingerprint,none⟩

def expected (o : Operations) (tx : AccountTx) : Option Target :=
  if tx.dataSize = 446 ∧ tx.version = 3 ∧ tx.value ≤ maxAmount then
    match tx.destination with
    | .coin => if tx.value ≠ 0 then some (coinTarget o tx) else none
    | .data => if tx.value = reserve then some (dataTarget o tx) else none
    | .other => none
  else none

theorem targetIff (o : Operations) (tx : AccountTx) (target : Target) :
    expected o tx = some target ↔
      tx.dataSize = 446 ∧ tx.version = 3 ∧ tx.value ≤ maxAmount ∧
        ((tx.destination = .coin ∧ tx.value ≠ 0 ∧ coinTarget o tx = target) ∨
         (tx.destination = .data ∧ tx.value = reserve ∧ dataTarget o tx = target)) := by
  unfold expected
  split
  · rename_i good
    cases e : tx.destination <;> simp [good.1,good.2.1,good.2.2]
  · simp
    grind

def compareCommit (target : Target) (tx : AccountTx) : Payload → Verdict Append
  | .stored item amount =>
    pass (decide (item.leaf = target.leaf ∧ amount = target.amount ∧
      item.note = tx.note ∧ item.salt = some tx.salt)) .effect (.ok item)
  | _ => .failed .effect

def commit (o : Operations) (p : Pair) (tx : AccountTx) :=
  need (expected o tx) .effect fun target =>
  thenCheck (effect o.logs.read p accountType target.account [target.tag])
    (compareCommit target tx)

theorem compareCommitIff (target : Target) (tx : AccountTx) (d : Payload) (item : Append) :
    compareCommit target tx d = .ok item ↔ d = .stored item target.amount ∧
      item.leaf = target.leaf ∧ item.note = tx.note ∧ item.salt = some tx.salt := by
  cases d <;> simp [compareCommit,passIff]
  grind

def commitAgrees (o : Operations) (p : Pair) (tx : AccountTx) (item : Append) : Prop :=
  ∃ target, expected o tx = some target ∧
    exactEffect o.logs.read p accountType target.account [target.tag] (.stored item target.amount) ∧
    item.leaf = target.leaf ∧ item.note = tx.note ∧ item.salt = some tx.salt

theorem commitIff (o : Operations) (p : Pair) (tx : AccountTx) (item : Append) :
    commit o p tx = .ok item ↔ commitAgrees o p tx item := by
  simp only [commit,needIff,thenIff,effectIff,compareCommitIff,commitAgrees]
  constructor
  · rintro ⟨t,expectedHere,_,accepted,rfl,fields⟩
    exact ⟨t,expectedHere,accepted,fields⟩
  · rintro ⟨t,expectedHere,accepted,fields⟩
    exact ⟨t,expectedHere,_,accepted,rfl,fields⟩

theorem routeValues {o : Operations} {p : Pair} {tx : AccountTx} {item : Append}
    (ok : commit o p tx = .ok item) :
    (tx.destination = .coin ∧ 0 < tx.value ∧ tx.value ≤ maxAmount ∧
      item.leaf = o.coinLeaf tx.fingerprint tx.value) ∨
    (tx.destination = .data ∧ tx.value = reserve ∧ item.leaf = o.dataLeaf tx.fingerprint) := by
  obtain ⟨t,rule,_,leaf,_⟩ := (commitIff ..).mp ok
  obtain ⟨_,_,limit,coin | data⟩ := (targetIff ..).mp rule
  · obtain ⟨route,nz,rfl⟩ := coin
    exact Or.inl ⟨route,by omega,limit,leaf⟩
  · obtain ⟨route,value,rfl⟩ := data
    exact Or.inr ⟨route,value,leaf⟩

end Ghost.Confirmation

#print axioms Ghost.Confirmation.fundingIff
#print axioms Ghost.Confirmation.targetIff
#print axioms Ghost.Confirmation.compareCommitIff
#print axioms Ghost.Confirmation.commitIff
#print axioms Ghost.Confirmation.routeValues
