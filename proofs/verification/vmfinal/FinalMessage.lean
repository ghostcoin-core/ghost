import FinalViews

namespace Ghost.VMFinal

open Ghost.VMFlow (Program Context publicFrame prewarmed initialCost accountEntry supported supportExact
  usage receipt)
open Ghost.GasFees (Offer buy gate Eligible prepay charged returnGas returnValue reward burned refund)
open Ghost.VMSiblings (Env Batch initial firstPeer)
open Ghost.Intrinsic (Access measure payload accountLimit)
open Ghost.StateFinal (Backend)

-- Both account identities and both code images are fixed. Messages can
-- change the data, access list, declared gas and fees. No message supplies
-- a storage baseline, child outcome, step price or status.
structure Layout where
  context : Context
  code : List UInt8
  peer : Nat
  guest : List UInt8
  funds : Nat

structure Message where
  data : List UInt8
  access : List Access
  limit : Nat
  cap : Nat
  tip : Nat
  cuts : List (Nat × Nat)
  stop : Nat
  boundary : Boundary

structure Cursor where
  images : Images
  payer : Nat
  beneficiary : Nat
  pool : Nat
  used : Nat := 0
  index : Nat := 0
  logs : Nat := 0

def offer (p : Layout) (x : Message) : Offer :=
  ⟨x.limit,x.cap,x.tip,p.context.baseFee,0⟩

def frame (p : Layout) (s : Cursor) (x : Message) : Program :=
  let c := {p.context with transaction := s.index+1,txIndex := s.index,firstLog := s.logs}
  let q : Program := {
    code := p.code,context := c,data := x.data,initial := s.images.parent,
    peers := [(p.peer,{code := p.guest,balance := p.funds})]}
  publicFrame q (offer p x) c.sender c.address c.balance c.gasLimit x.access

def env (p : Layout) (s : Cursor) (x : Message) : Env :=
  ⟨frame p s x,⟨s.images.peer,prewarmed p.peer x.access⟩,p.peer⟩

theorem baseline (p : Layout) (s : Cursor) (x : Message) :
    inputs (env p s x) = s.images := rfl

-- The supported ordinary public account scheme.
def extra := 62744

theorem accountPrice : Intrinsic.extra .account 1 = some extra := by decide

def entry (p : Layout) (s : Cursor) (x : Message) :=
  accountEntry (frame p s x) x.access extra (offer p x) s.payer s.pool

def intrinsic (p : Layout) (s : Cursor) (x : Message) :=
  initialCost (frame p s x) x.access extra

def budget (p : Layout) (s : Cursor) (x : Message) := (entry p s x).purchase.left

def accepts (p : Layout) (s : Cursor) (x : Message) :=
  decide (payload (measure x.data x.access) ≤ accountLimit) &&
  decide (gate (offer p x) s.payer s.pool = .ok) && decide ((entry p s x).verdict = .ready) &&
  decide (p.code.length + 32 < 2^63) && supported (frame p s x)

-- Transaction index and cumulative gas share the same initial block.
-- Both contracts have deployed code. The payer and beneficiary observe
-- their own balances, separately from the contracts and from each other.
structure Within (p : Layout) (s : Cursor) : Prop where
  distinct : p.context.address ≠ p.peer
  identities : [p.context.sender,p.context.coinbase,p.context.address,p.peer].Nodup
  ordinary : p.context.address ∉ p.context.natives ∧ p.peer ∉ p.context.natives
  code : p.code ≠ [] ∧ p.guest ≠ []
  index : 66996 * s.index ≤ s.used
  bounded : p.context.gasLimit < 2^63
  block : s.used + s.pool = p.context.gasLimit
  funds : s.payer + s.beneficiary < 2^256

structure Admitted (p : Layout) (s : Cursor) (x : Message) : Prop where
  profile : VMStateful.Profile (frame p s x)
  paid : Eligible (offer p x) s.payer s.pool
  accepted : (entry p s x).verdict = .ready
  split : intrinsic p s x + budget p s x = (offer p x).limit
  small : budget p s x < 2^63

variable {p : Layout} {s : Cursor} {x : Message} {tr : Batch}

theorem purchase {q : Program} {access : List Access} {o : Offer} {balance pool fee scheme : Nat}
    (amount : Intrinsic.extra .account scheme = some fee)
    (room : payload (measure q.data access) ≤ accountLimit)
    (paid : Eligible o balance pool)
    (ready : (accountEntry q access fee o balance pool).verdict = .ready) :
    initialCost q access fee + (accountEntry q access fee o balance pool).purchase.left = o.limit := by
  have sized := Intrinsic.envelope (Intrinsic.counts q.data access).1 room
    Intrinsic.schedule.2.2.2.1
  have gas := (Intrinsic.entryExact sized amount paid (d := .call) ready).2.1
  rw [Intrinsic.listPrice] at gas
  simp only [Intrinsic.fixed,Intrinsic.code,Intrinsic.surcharge,Intrinsic.Destination.commit,
    Nat.add_zero,show (Intrinsic.Destination.call == .coin) = false by rfl,
    show (Intrinsic.Destination.call == .data) = false by rfl,Bool.or_self,Bool.false_eq_true,
    show Intrinsic.Destination.call ≠ .create by decide,↓reduceIte] at gas
  rw [Nat.add_comm]
  exact gas

theorem admitted (limits : Within p s) (passed : accepts p s x) : Admitted p s x := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at passed
  obtain ⟨⟨⟨⟨room,funded⟩,ready⟩,width⟩,profile⟩ := passed
  have paid := GasFees.accepted.mp funded
  have split : intrinsic p s x + budget p s x = (offer p x).limit :=
    purchase (q := frame p s x) (access := x.access) accountPrice room paid ready
  have enough : s.pool ≤ p.context.gasLimit := Nat.le_of_add_left_le (Nat.le_of_eq limits.block)
  have bounded := Nat.le_trans (Nat.le_of_add_left_le (Nat.le_of_eq split)) paid.gasRoom
  exact ⟨⟨width,(supportExact _).mp profile⟩,paid,ready,split,
    Nat.lt_of_le_of_lt (Nat.le_trans bounded enough) limits.bounded⟩

def evaluate (p : Layout) (s : Cursor) (x : Message) : Option Batch :=
  let e := env p s x
  if accepts p s x then
    VMSiblings.replay e x.stop x.cuts (initial e (budget p s x)) (firstPeer e)
  else none

theorem played (limits : Within p s) (ran : evaluate p s x = some tr) :
    Admitted p s x ∧ Ran (env p s x) (budget p s x) tr := by
  unfold evaluate at ran
  dsimp only at ran
  split at ran
  next ok =>
    have accepted := admitted limits ok
    exact ⟨accepted,VMSiblings.replayed accepted.profile
      (VMSiblings.firstReady _ _ accepted.small) ran⟩
  · contradiction

def proceed (p : Layout) (s : Cursor) (x : Message) (tr : Batch) : Cursor :=
  let e := env p s x
  let u := usage tr.tail.halt
  let o := offer p x
  let initial := buy o s.payer s.pool
  let bill := receipt o s.used tr.tail.halt
  {images := advance e tr,payer := initial.balance + returnValue o u,
   beneficiary := s.beneficiary + reward o u,pool := returnGas o u initial.pool,
   used := bill.cumulative,index := s.index + 1,logs := s.logs + (tr.logs e).length}

structure Paid (p : Layout) (s : Cursor) (x : Message) (tr : Batch) : Prop where
  units : charged (offer p x) (usage tr.tail.halt) + refund (offer p x) (usage tr.tail.halt) =
    intrinsic p s x + (tr.costs (env p s x)).sum
  cap : refund (offer p x) (usage tr.tail.halt) =
    min (usage tr.tail.halt).counter ((intrinsic p s x + (tr.costs (env p s x)).sum)/5)
  minimum : 66996 ≤ charged (offer p x) (usage tr.tail.halt)
  cash : (proceed p s x tr).payer + (proceed p s x tr).beneficiary +
    burned (offer p x) (usage tr.tail.halt) = s.payer + s.beneficiary
  bounded : Within p (proceed p s x tr)

theorem chargedOnce (limits : Within p s) (admission : Admitted p s x)
    (ran : Ran (env p s x) (budget p s x) tr) : Paid p s x tr := by
  have enough : p.context.gasLimit < 2^64 := Nat.lt_trans limits.bounded (by decide)
  obtain ⟨cap,spent,price,_,block⟩ :=
    VMSiblings.settle ran admission.paid admission.split limits.block enough
  have debit := (GasFees.buyExact admission.paid).2.1
  have cash : (proceed p s x tr).payer + (proceed p s x tr).beneficiary +
      burned (offer p x) (usage tr.tail.halt) = s.payer + s.beneficiary := by
    dsimp only [proceed]
    omega
  have bound := limits.funds
  have floor : 83744 ≤ intrinsic p s x := by
    unfold intrinsic initialCost extra
    omega
  change charged (offer p x) (usage tr.tail.halt) + refund (offer p x) (usage tr.tail.halt) =
    intrinsic p s x + (tr.costs (env p s x)).sum at spent
  have minimum : 66996 ≤ charged (offer p x) (usage tr.tail.halt) := by omega
  have index : 66996 * (proceed p s x tr).index ≤ (proceed p s x tr).used := by
    change 66996 * (s.index + 1) ≤ s.used + charged (offer p x) (usage tr.tail.halt)
    have before := limits.index
    omega
  exact ⟨spent,cap,minimum,cash,limits.distinct,limits.identities,limits.ordinary,limits.code,
    index,limits.bounded,block,by omega⟩

end Ghost.VMFinal

#print axioms Ghost.VMFinal.baseline
#print axioms Ghost.VMFinal.accountPrice
#print axioms Ghost.VMFinal.purchase
#print axioms Ghost.VMFinal.admitted
#print axioms Ghost.VMFinal.played
#print axioms Ghost.VMFinal.chargedOnce
