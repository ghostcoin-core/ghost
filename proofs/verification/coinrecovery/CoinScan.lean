import CoinStream

namespace Ghost.CoinRecovery
open Ghost.Recovery

-- Track opening indices, abstracting the sibling bytes. Full trees freeze
-- once. A current tree freezes after saving a copy of the pending indices.
structure Local where
  book : Matches := {}
  pending : List Nat := []
  frozen : List Nat := []
  deriving DecidableEq

def opening (cut h : Nat) (data : Local) (r : Record) : Local :=
  let d := inspectNote h r
  let prior := if rollover r then [] else data.pending
  { data with book := observe data.book d,
              pending := prior ++ (tracked data.book cut d).toList }

def openRows (cut h : Nat) (data : Local) (rows : List Record) :=
  rows.foldl (opening cut h) data

def Local.freeze (d : Local) : Local :=
  { d with frozen := d.frozen ++ d.pending, pending := [] }

theorem openedHeight {h : Nat} {r : Record} {c : Coin} (kept : inspectNote h r = .keep c) :
    c.height = h := by
  obtain ⟨n,key,_,_,_,_,rfl⟩ := (openedIff ..).mp kept
  rfl

theorem openingStable {h a b : Nat} (early : h ≤ a) (later : h ≤ b)
    (d : Local) (r : Record) :
    opening a h d r = opening b h d r := by
  cases e : inspectNote h r with
  | skip | discard => simp [opening,e,tracked]
  | keep c => simp [opening,e,tracked,openedHeight e,early,later]

theorem openedStable {h a b : Nat} (early : h ≤ a) (later : h ≤ b)
    (d : Local) (rows : List Record) :
    openRows a h d rows = openRows b h d rows := by
  unfold openRows
  rw [show opening a h = opening b h from funext fun l => funext (openingStable early later l)]

theorem rowsBook (cut h : Nat) (d : Local) (rows : List Record) :
    (openRows cut h d rows).book = collect d.book (rows.map (inspectNote h)) := by
  induction rows generalizing d with
  | nil => rfl
  | cons r rs ih =>
    change (openRows cut h (opening cut h d r) rs).book = _
    rw [ih]
    rfl

structure Cursor where
  progress : Progress := {}
  data : Local := {}
  deriving DecidableEq

def Cursor.freeze (s : Cursor) := { s with data := s.data.freeze }

def applyPacket (cut : Nat) (s : Cursor) (b : Packet) : Cursor :=
  let p := applyRecords b.atBlock.height s.progress b.records
  let d := openRows cut b.atBlock.height s.data b.records
  ⟨publish p b, if justFilled p then d.freeze else d⟩

theorem applyStable {a b : Nat} {p : Packet} (early : p.atBlock.height ≤ a)
    (later : p.atBlock.height ≤ b) (s : Cursor) :
    applyPacket a s p = applyPacket b s p := by
  simp only [applyPacket,openedStable early later]

structure Saved where
  last : Boundary
  snapshot : Cursor
  settled : Option Anchor
  deriving DecidableEq

structure Trial where
  live : Cursor
  staged : Saved
  deriving DecidableEq

def activate (cut : Nat) (old : Saved) : Trial :=
  ⟨if cut = old.last.height then old.snapshot.freeze else old.snapshot, old⟩

def stage (cut : Nat) (s : Trial) (b : Packet) : Trial :=
  let ready := applyPacket cut s.live b
  if b.atBlock.height = cut then ⟨ready.freeze, ⟨b.atBlock,ready,some b.anchor⟩⟩
  else ⟨ready,s.staged⟩

def continueScan (cut : Nat) (t : Trial) (bs : List Packet) := bs.foldl (stage cut) t

def execute (cut : Nat) (old : Saved) (bs : List Packet) :=
  continueScan cut (activate cut old) bs

theorem suspendedPaths {cut : Nat} {b : Packet} (atCut : b.atBlock.height = cut)
    (s : Trial) :
    let ready := applyPacket cut s.live b
    (stage cut s b).staged.snapshot = ready ∧
    (stage cut s b).live.data.pending = [] ∧
    (stage cut s b).live.data.frozen = ready.data.frozen ++ ready.data.pending := by
  simp [stage,atCut,Cursor.freeze,Local.freeze]

theorem stageProjection (cut : Nat) (s : Trial) (b : Packet) :
    (stage cut s b).live.progress = nextProgress s.live.progress b ∧
      (stage cut s b).live.data.book = collect s.live.data.book b.decisions := by
  unfold stage
  split <;> simp [applyPacket,Cursor.freeze,nextProgress,Packet.decisions]
  all_goals split <;> simp [Local.freeze,rowsBook]

theorem projections (cut : Nat) (t : Trial) (bs : List Packet) :
    (continueScan cut t bs).live.progress = through t.live.progress bs ∧
    (continueScan cut t bs).live.data.book = collect t.live.data.book (bs.flatMap Packet.decisions) := by
  induction bs generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    change (continueScan cut (stage cut t b) bs).live.progress = _ ∧
      (continueScan cut (stage cut t b) bs).live.data.book = _
    rw [(ih _).1,(ih _).2,(stageProjection ..).1,(stageProjection ..).2]
    simp [collect,through]

theorem scanProjections (cut : Nat) (old : Saved) (bs : List Packet) :
    (execute cut old bs).live.progress = through old.snapshot.progress bs ∧
    (execute cut old bs).live.data.book =
      collect old.snapshot.data.book (bs.flatMap Packet.decisions) := by
  unfold execute
  rw [(projections ..).1,(projections ..).2]
  unfold activate
  split <;> exact ⟨rfl,rfl⟩

theorem discardedHistory (cut : Nat) (old : Saved) (bs : List Packet) :
    (execute cut old bs).live.data.book.discarded =
      old.snapshot.data.book.discarded ++ (bs.flatMap Packet.decisions).filterMap discardedOnly := by
  rw [(scanProjections ..).2,discardOrder]

theorem markerHistory (cut : Nat) (old : Saved) (bs : List Packet) :
    (execute cut old bs).live.progress.log =
      old.snapshot.progress.log ++ logs (bs.map Packet.block) := by
  rw [(scanProjections ..).1,allSpends]

theorem noRepeatAuthorities (cut : Nat) (old : Saved) (bs : List Packet)
    (start : (old.snapshot.data.book.coins.map Coin.marker).Nodup) :
    ((execute cut old bs).live.data.book.coins.map Coin.marker).Nodup := by
  rw [(scanProjections ..).2]
  exact distinctAll _ _ start

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.openedHeight
#print axioms Ghost.CoinRecovery.openingStable
#print axioms Ghost.CoinRecovery.openedStable
#print axioms Ghost.CoinRecovery.rowsBook
#print axioms Ghost.CoinRecovery.applyStable
#print axioms Ghost.CoinRecovery.suspendedPaths
#print axioms Ghost.CoinRecovery.stageProjection
#print axioms Ghost.CoinRecovery.projections
#print axioms Ghost.CoinRecovery.scanProjections
#print axioms Ghost.CoinRecovery.discardedHistory
#print axioms Ghost.CoinRecovery.markerHistory
#print axioms Ghost.CoinRecovery.noRepeatAuthorities
