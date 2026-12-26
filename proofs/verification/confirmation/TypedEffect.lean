import PairedLists

namespace Ghost.Confirmation

inductive Tree where
  | coin | data | other
  deriving DecidableEq

structure Append where
  tree : Nat
  position : Nat
  leaf : Nat
  note : Nat
  salt : Option Nat
  deriving DecidableEq

-- Each constructor denotes the exact decoded layout. Nonmatching or
-- extra data can be represented by other. All byte strings use equality
-- tokens, including the note and the 32-byte amounts.
inductive Payload where
  | remainder (item : Append) (recipient out length : Nat)
  | decision (purpose party : Nat)
  | stored (item : Append) (amount : Option Nat)
  | other
  deriving DecidableEq

structure Log where
  account : Tree
  topics : List Nat
  data : Payload
  deriving DecidableEq

structure Receipt where
  success : Bool
  logs : List Log
  deriving DecidableEq

abbrev ReadReceipt := Nat → Blob → Option Receipt

def candidate (success : Bool) (account : Tree) (topics : List Nat) (log : Log) :=
  if success ∧ log.account = account ∧ log.topics = topics then some log.data else none

-- read_receipt visits the selected account but counts every log. The
-- callback keeps the last match, then Pair.effect requires count == 1.
def visit (success : Bool) (account : Tree) (topics : List Nat) :
    List Log → Nat × Option Payload
  | [] => (0,none)
  | row :: rest =>
    let tail := visit success account topics rest
    (tail.1+1,tail.2.or (candidate success account topics row))

theorem countAll (success : Bool) (account : Tree) (topics : List Nat) (logs : List Log) :
    (visit success account topics logs).1 = logs.length := by
  induction logs with
  | nil => rfl
  | cons row rest ih => simp [visit,ih]

def fromLogs (account : Tree) (topics : List Nat) (r : Receipt) : Verdict Payload :=
  let found := visit r.success account topics r.logs
  pass (found.1 == 1) .effect <| need found.2 .effect Verdict.ok

theorem logIff (account : Tree) (topics : List Nat) (r : Receipt) (d : Payload) :
    fromLogs account topics r = .ok d ↔ r.success = true ∧ r.logs = [⟨account,topics,d⟩] := by
  cases r with
  | mk success logs =>
    simp only [fromLogs,passIff,countAll,beq_iff_eq,needIff,Verdict.ok.injEq]
    cases logs with
    | nil => simp
    | cons first rest =>
      cases rest with
      | cons => simp
      | nil =>
        cases first
        simp [visit,candidate,and_assoc]

def effect (read : ReadReceipt) (p : Pair) (kind : Nat) (account : Tree) (topics : List Nat) :=
  pass (p.tx.kind == kind && p.receipt.kind == kind && decide (p.receipt.size ≤ 1024)) .effect <|
  need (read p.index p.receipt) .receipt (fromLogs account topics)

def exactEffect (read : ReadReceipt) (p : Pair) (kind : Nat)
    (account : Tree) (topics : List Nat) (d : Payload) : Prop :=
  p.tx.kind = kind ∧ p.receipt.kind = kind ∧ p.receipt.size ≤ 1024 ∧
    read p.index p.receipt = some ⟨true,[⟨account,topics,d⟩]⟩

theorem effectIff (read : ReadReceipt) (p : Pair) (kind : Nat)
    (account : Tree) (topics : List Nat) (d : Payload) :
    effect read p kind account topics = .ok d ↔ exactEffect read p kind account topics d := by
  simp only [effect,passIff,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,needIff,logIff,exactEffect]
  constructor
  · rintro ⟨⟨⟨a,b⟩,limit⟩,⟨ok,logs⟩,decoded,rfl,rfl⟩
    exact ⟨a,b,limit,decoded⟩
  · rintro ⟨a,b,limit,decoded⟩
    exact ⟨⟨⟨a,b⟩,limit⟩,_,decoded,rfl,rfl⟩

theorem extraRefused {read : ReadReceipt} {p : Pair} {kind : Nat} {account : Tree}
    {topics : List Nat} {d : Payload} {r : Receipt}
    (parsed : read p.index p.receipt = some r) (extra : r.logs.length > 1) :
    effect read p kind account topics ≠ .ok d := by
  intro ok
  have accepted := ((effectIff ..).mp ok).2.2.2
  rw [parsed] at accepted
  cases accepted
  simp at extra

theorem typedFirst {read : ReadReceipt} {p : Pair} {kind : Nat}
    (bad : p.tx.kind ≠ kind ∨ p.receipt.kind ≠ kind ∨ p.receipt.size > 1024)
    (account : Tree) (topics : List Nat) : effect read p kind account topics = .failed .effect := by
  have no : (p.tx.kind == kind && p.receipt.kind == kind && decide (p.receipt.size ≤ 1024)) = false := by
    simp
    grind
  rw [effect,no]
  rfl

end Ghost.Confirmation

#print axioms Ghost.Confirmation.countAll
#print axioms Ghost.Confirmation.logIff
#print axioms Ghost.Confirmation.effectIff
#print axioms Ghost.Confirmation.extraRefused
#print axioms Ghost.Confirmation.typedFirst
