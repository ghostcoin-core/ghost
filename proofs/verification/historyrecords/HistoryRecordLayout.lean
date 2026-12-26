-- Generated from the typed Go history record projection.
import Std

namespace Ghost.HistoryRecords

inductive Account where
  | coin | data | other
  deriving DecidableEq

inductive Topic where
  | commit | reveal | policy | dataCommit | dataReveal | other
  deriving DecidableEq

structure Header where
  account : Account
  topic : Topic
  topics : Nat
  size : Nat
  deriving DecidableEq

inductive Kind where
  | coin | data | coinMarkers | dataMarkers
  deriving DecidableEq

structure Part where
  kind : Kind
  offset : Nat
  width : Nat
  salted : Bool
  deriving DecidableEq

def noteSize : Nat := 380
def saltSize : Nat := 16

def ignored (h : Header) := decide (h.account ≠ .coin ∧ h.account ≠ .data)

def route (h : Header) : Option (List Part) :=
  if ignored h then some []
  else if h.account = .coin ∧ h.topic = .commit ∧ h.topics = 1 ∧ h.size = 452 then
    some [⟨.coin,72,380,false⟩]
  else if h.account = .coin ∧ h.topic = .commit ∧ h.topics = 1 ∧ h.size = 468 then
    some [⟨.coin,72,380,true⟩]
  else if h.account = .coin ∧ h.topic = .commit ∧ h.topics = 1 ∧ h.size = 244 then
    some [⟨.coin,72,156,true⟩]
  else if h.account = .coin ∧ h.topic = .reveal ∧ h.topics = 2 ∧ h.size = 472 then
    some [⟨.coin,40,380,false⟩,⟨.coinMarkers,0,0,false⟩]
  else if h.account = .coin ∧ h.topic = .reveal ∧ h.topics = 2 ∧ h.size = 248 then
    some [⟨.coin,40,156,false⟩,⟨.coinMarkers,0,0,false⟩]
  else if h.account = .coin ∧ h.topic = .policy ∧ h.topics = 2 ∧ h.size = 504 then
    some [⟨.coin,40,380,false⟩,⟨.coinMarkers,0,0,false⟩]
  else if h.account = .data ∧ h.topic = .dataCommit ∧ h.topics = 1 ∧ h.size = 420 then
    some [⟨.data,40,380,false⟩]
  else if h.account = .data ∧ h.topic = .dataCommit ∧ h.topics = 1 ∧ h.size = 436 then
    some [⟨.data,40,380,true⟩]
  else if h.account = .data ∧ h.topic = .dataReveal ∧ h.topics = 2 ∧ h.size = 21 then
    some [⟨.dataMarkers,0,0,false⟩]
  else none

def weight (h : Header) : Nat :=
  if h.account = .coin then 1 + if h.topics = 2 then 1 else 0
  else if h.account = .data then 1
  else 0

def stop (needed skipped : Nat) := decide (skipped > needed)
def plan (used reserved : Nat) := decide (used ≠ 0 ∧ used = reserved)
def grow (more : Nat) := decide (more > 1)
def chunk (used reserved : Nat) := max 1 (min 16 (reserved-used))

structure Entry where
  receipt : Nat
  index : Nat
  header : Header
  deriving DecidableEq

-- Both missing pointers and rejected log shapes return ErrReceiptLog.
-- Only a missing receipt has no log position.
structure Fault where
  receipt : Nat
  index : Option Nat
  deriving DecidableEq

inductive Event where
  | gap
  | item (x : Entry)
  | missing (whereAt : Fault)
  deriving DecidableEq

abbrev Input := List (Option (List (Option Header)))

def events (rs : Input) : List Event :=
  (rs.mapIdx fun i receipt =>
    match receipt with
    | none => [Event.missing ⟨i,none⟩]
    | some [] => [.gap]
    | some logs => logs.mapIdx fun j log =>
      match log with
      | none => .missing ⟨i,some j⟩
      | some h => .item ⟨i,j,h⟩).flatten

end Ghost.HistoryRecords
