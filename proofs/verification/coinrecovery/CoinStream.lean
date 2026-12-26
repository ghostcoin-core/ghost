import CoinRecords

namespace Ghost.CoinRecovery
open Ghost.Recovery

abbrev maxHeight : Nat := 18446744073709551615

structure Packet where
  atBlock : Boundary
  parent : Nat
  root : Nat
  records : List Record
  header : Bool := true
  recovered : Bool := true
  receipts : Bool := true
  coinOK : Bool := true
  markerOK : Bool := true
  deriving DecidableEq

def Packet.block (b : Packet) : Block :=
  ⟨b.atBlock,b.parent,b.records.flatMap addition⟩

def Packet.anchor (b : Packet) : Anchor := ⟨b.atBlock.height,b.root⟩

def Packet.decisions (b : Packet) := b.records.map (inspectNote b.atBlock.height)

structure Chain where
  network : Nat
  tip : Boundary
  hashAt : Nat → Option Nat
  genesis : Option (Bool × Bool)

def Chain.selection (c : Chain) : Selection := ⟨c.tip,c.hashAt,fun _ => true⟩

structure Failure where
  reason : Problem
  height : Nat
  consumed : Nat
  deriving DecidableEq

def Failure.later (e : Failure) : Failure := { e with consumed := e.consumed+1 }

def ensure (good : Bool) (why : Problem) : Option Problem :=
  if good then none else some why

def checkRoots (coin marker : Bool) := (ensure coin .coinRoot).or (ensure marker .markerRoot)

def checkGenesis (c : Chain) : Option Problem :=
  if c.tip.height = 0 then
    match c.genesis with
    | none => some .chain
    | some (coin,marker) => checkRoots coin marker
  else none

def justFilled (s : Progress) := s.width == capacity && s.full.isNone

def publish (s : Progress) (b : Packet) : Progress :=
  if justFilled s then { s with full := some b.anchor } else s

def nextProgress (s : Progress) (b : Packet) : Progress :=
  publish (applyRecords b.atBlock.height s b.records) b

-- Keep the caller's order, including the header decode before linkage,
-- the post-record root comparisons, and the exact tip after exhaustion.
def gate (c : Chain) (fromBlock : Boundary) (s : Progress) (b : Packet) : Option Problem :=
  let linked := b.atBlock.height == fromBlock.height + 1 && b.parent == fromBlock.hash &&
                compatible c.selection b.atBlock
  (ensure (decide (fromBlock.height < maxHeight)) .chain)
    |>.or (ensure b.header .header)
    |>.or (ensure linked .chain)
    |>.or (ensure b.recovered .header)
    |>.or (ensure b.receipts .receipts)
    |>.or (recordsCheck b.atBlock.height s b.records)
    |>.or (checkRoots b.coinOK b.markerOK)

def diagnose (c : Chain) (prev : Boundary) (s : Progress) : List Packet → Option Failure
  | [] =>
    if prev == c.tip then none else some ⟨.chain,min (prev.height+1) maxHeight,0⟩
  | b :: bs =>
    ((gate c prev s b).map (fun why => ⟨why, min (prev.height+1) maxHeight,1⟩)).or
      ((diagnose c b.atBlock (nextProgress s b) bs).map Failure.later)

def publicCheck (c : Chain) (prev : Boundary) (s : Progress) (bs : List Packet) :=
  ((checkGenesis c).map (fun why => Failure.mk why 0 0))
    |>.or ((ensure (compatible c.selection prev) .chain).map (fun why => ⟨why,prev.height,0⟩))
    |>.or (diagnose c prev s bs)

def verified (s : Progress) (b : Packet) : Prop :=
  b.header = true ∧ b.recovered = true ∧ b.receipts = true ∧
    recordsCheck b.atBlock.height s b.records = none ∧ b.coinOK = true ∧ b.markerOK = true

def evidence (s : Progress) : List Packet → Prop
  | [] => True
  | b :: bs => verified s b ∧ evidence (nextProgress s b) bs

theorem orNone (x y : Option α) : x.or y = none ↔ x = none ∧ y = none := by
  cases x <;> simp

theorem ensureIff (b : Bool) (e : Problem) : ensure b e = none ↔ b = true := by
  cases b <;> simp [ensure]

theorem genesisIff (c : Chain) :
    checkGenesis c = none ↔ (c.tip.height = 0 → c.genesis = some (true,true)) := by
  by_cases z : c.tip.height = 0
  · cases e : c.genesis <;> simp [checkGenesis,z,e,checkRoots,ensureIff,Prod.ext_iff]
  · simp [checkGenesis,z]

theorem gateIff (c : Chain) (prev : Boundary) (s : Progress) (b : Packet)
    (bounded : c.tip.height ≤ maxHeight) :
    gate c prev s b = none ↔
      next prev b.block ∧ compatible c.selection b.atBlock = true ∧ verified s b := by
  simp only [gate,checkRoots,orNone,ensureIff,decide_eq_true_eq,Bool.and_eq_true,
    beq_iff_eq,next,Packet.block,verified]
  have room : b.atBlock.height = prev.height + 1 → compatible c.selection b.atBlock = true →
      prev.height < maxHeight := by
    intro height linked
    have le : b.atBlock.height ≤ c.tip.height := (compatIff.mp linked).1
    omega
  grind

theorem streamIff (c : Chain) (prev : Boundary) (s : Progress) (bs : List Packet)
    (bounded : c.tip.height ≤ maxHeight) :
    diagnose c prev s bs = none ↔ visit c.selection prev (bs.map Packet.block) = true ∧
      evidence s bs := by
  induction bs generalizing prev s with
  | nil => simp [diagnose,visit,evidence,Chain.selection]
  | cons b bs ih =>
    simp only [diagnose,orNone,Option.map_eq_none_iff,gateIff _ _ _ _ bounded,
      ih,List.map_cons,visit,Bool.and_eq_true,beq_iff_eq,evidence,next,Packet.block]
    have valid (x : Block) : c.selection.valid x = true := rfl
    simp only [valid]
    grind

theorem publicIff (c : Chain) (prev : Boundary) (s : Progress) (bs : List Packet)
    (bounded : c.tip.height ≤ maxHeight) :
    publicCheck c prev s bs = none ↔
      (c.tip.height = 0 → c.genesis = some (true,true)) ∧
      consistent c.selection prev ∧ Linked prev (bs.map Packet.block) c.tip ∧
      (∀ b ∈ bs, consistent c.selection b.atBlock) ∧ evidence s bs := by
  rw [publicCheck,orNone,orNone,Option.map_eq_none_iff,Option.map_eq_none_iff,
      genesisIff,ensureIff,streamIff _ _ _ _ bounded]
  have valid (x : Block) : c.selection.valid x = true := rfl
  rw [compatIff,visitIff]
  simp only [List.forall_mem_map,valid,and_true,Packet.block,and_assoc]
  rfl

theorem rejectionPoint (c : Chain) (prev : Boundary) (s : Progress)
    (b : Packet) (bs : List Packet) (why : Problem) (bad : gate c prev s b = some why) :
    diagnose c prev s (b :: bs) = some ⟨why,min (prev.height+1) maxHeight,1⟩ := by
  simp [diagnose,bad]

theorem rootOrder (c : Chain) (prev : Boundary) (s : Progress) (b : Packet)
    (ok : gate c prev s b = none) :
    gate c prev s { b with coinOK := false, markerOK := false } = some .coinRoot := by
  simp only [gate,checkRoots,orNone,ensureIff] at ok
  simp [gate,checkRoots,ensure,ok]

def through (s : Progress) (bs : List Packet) := bs.foldl nextProgress s

theorem publication (s : Progress) (b : Packet) :
    (nextProgress s b).log = s.log ++ b.block.entries ∧
    (nextProgress s b).count = s.count + b.records.length := by
  unfold nextProgress publish
  split <;> exact (recordsExact _ _ _).symm

theorem allSpends (s : Progress) (bs : List Packet) :
    (through s bs).log = s.log ++ logs (bs.map Packet.block) := by
  induction bs generalizing s with
  | nil => simp [through,logs]
  | cons b bs ih =>
    change (through (nextProgress s b) bs).log = _
    rw [ih,(publication s b).1]
    simp [logs]

theorem uniqueSpends (s : Progress) (bs : List Packet)
    (start : (s.log.map Prod.fst).Nodup) (ok : evidence s bs) :
    ((through s bs).log.map Prod.fst).Nodup := by
  induction bs generalizing s with
  | nil => exact start
  | cons b bs ih =>
    obtain ⟨valid,rest⟩ := ok
    apply ih _ _ rest
    have fresh := distinctSpends b.atBlock.height s b.records start valid.2.2.2.1
    unfold nextProgress publish
    split <;> exact fresh

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.orNone
#print axioms Ghost.CoinRecovery.ensureIff
#print axioms Ghost.CoinRecovery.genesisIff
#print axioms Ghost.CoinRecovery.gateIff
#print axioms Ghost.CoinRecovery.streamIff
#print axioms Ghost.CoinRecovery.publicIff
#print axioms Ghost.CoinRecovery.rejectionPoint
#print axioms Ghost.CoinRecovery.rootOrder
#print axioms Ghost.CoinRecovery.publication
#print axioms Ghost.CoinRecovery.allSpends
#print axioms Ghost.CoinRecovery.uniqueSpends
