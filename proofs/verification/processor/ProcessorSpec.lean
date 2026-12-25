import TypeGate

/-!
A transaction carries observations at its position in one execution.
The labels for receipts, log entries and complete bindings preserve equality.
In particular the binding computed on the root's state can differ from the
one computed later. Gas is the value observed after the handler returns.
-/
namespace Ghost.Processor
open Ghost.TxGate

structure Tx where
  kind : Nat
  receipt : Nat := 0
  logs : List Nat := []
  gasAfter : Nat := 0
  messageOK : Bool := true
  handlerOK : Bool := true
  claimed : List Nat := []
  atRoot : Nat := 0
  current : Nat := 0
deriving DecidableEq, Repr

structure Block where
  chain : Bool := true
  withdrawals : Nat := 0
  byTime : Bool := false
  byHeight : Bool := false
deriving DecidableEq, Repr

-- Each preparation ends by setting the transaction context. The scan
-- happens after that write, unlike account conversion, which precedes it.
inductive Preparation where
  | chain
  | chainAndScan
  | account
deriving DecidableEq, Repr

structure Plan where
  handler : ProcessorHandler
  prepare : Preparation
  copyLogs : Bool
deriving DecidableEq, Repr

inductive Cursor where
  | empty
  | loaded (bindings : List Nat) (next : Nat)
deriving DecidableEq, Repr

structure Output where
  receipts : List Nat := []
  logs : List Nat := []
  gas : Nat := 0
deriving DecidableEq, Repr

inductive Failure where
  | transaction (index : Nat)
  | unfinished
  | withdrawals
deriving DecidableEq, Repr

-- Checks and contexts trace the processor loop. The latter excludes
-- type refusal, a missing chain and failed account conversion.
structure Report where
  failure : Option Failure := none
  out : Output := {}
  checks : List Nat := []
  contexts : List Nat := []
  handlers : List ProcessorHandler := []
  finalized : Nat := 0
deriving DecidableEq, Repr

end Ghost.Processor
