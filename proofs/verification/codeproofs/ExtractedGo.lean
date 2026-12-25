/- Mechanically generated from production Go ASTs by extract_go.go.
   Do not edit by hand; regenerate via project.py. -/

namespace Ghost.CodeProofs.Go

def U256_MOD : Nat := 2^256
def GO_U64_MAX : Nat := 2^64 - 1

def u256Add (a b : Nat) : Nat := (a + b) % U256_MOD
def u256Sub (a b : Nat) : Nat := (a % U256_MOD + U256_MOD - b % U256_MOD) % U256_MOD
def u256Mul (a b : Nat) : Nat := (a * b) % U256_MOD
def u256Div (a b : Nat) : Nat := if b == 0 then 0 else a / b
def u256Mod (a b : Nat) : Nat := if b == 0 then 0 else a % b
def u256Lsh (a s : Nat) : Nat := if s >= 256 then 0 else (a * 2^s) % U256_MOD
def u256Rsh (a s : Nat) : Nat := if s >= 256 then 0 else a / 2^s

def u256AddOverflow (a b : Nat) : Nat × Bool :=
  if a + b >= U256_MOD then ((a + b) % U256_MOD, true) else (a + b, false)

def u256MulOverflow (a b : Nat) : Nat × Bool :=
  if a * b >= U256_MOD then ((a * b) % U256_MOD, true) else (a * b, false)

structure GoParams where
  blockTime : Nat
  halfLife : Nat
  futureDrift : Nat
  firstReward : Nat
  tailReward : Nat
  deriving Repr, DecidableEq

inductive TimestampResult where
  | ok
  | errOverflow
  | errNotAfterParent
  | errTooFarAhead
  deriving Repr, DecidableEq

structure GoFee where
  price : Nat
  basePart : Nat
  burn : Nat
  tip : Nat
  total : Nat
  deriving Repr, DecidableEq

inductive FeeError where
  | baseFee
  | revealCover
  deriving Repr, DecidableEq

structure GoRevealMeta where
  version : Nat
  deriving Repr, DecidableEq

inductive RevealDispatchError where
  | length
  | version
  | zeroTag
  deriving Repr, DecidableEq

structure GoEscrowSlot where
  openFlag : Bool
  actionNonce : Nat
  remaining : Nat
  out : Nat
  paid : Nat
  recommitted : Nat
  actionDebits : Nat
  forfeited : Nat
  deriving Repr, DecidableEq

inductive EscrowError where
  | closed
  | amount
  | nonce
  deriving Repr, DecidableEq

-- From consensus/ghostrules/params.go and reward.go
def EmissionHalfLife : Nat := 63072000
def fixedBits : Nat := 128
def hornerTerms : Nat := 24
def maxHalvings : Nat := 255
def ln2Fixed : Nat := 0xb17217f7d1cf79abc9e3b39803f2f6af

def Launch30s : GoParams :=
  { blockTime := 30, halfLife := 3600, futureDrift := 30, firstReward := 6923560000000000000, tailReward := 200000000000000000 }

def Launch60s : GoParams :=
  { blockTime := 60, halfLife := 3600, futureDrift := 30, firstReward := 13847120000000000000, tailReward := 400000000000000000 }

def go_BlockReward_loop (u one : Nat) : Nat → Nat → Nat
  | 0, s => s
  | kPrev + 1, s =>
    let k := kPrev + 1
    let t := (u256Mul u s)
    let t := (u256Rsh t fixedBits)
    let t := (u256Div t k)
    let s := (u256Sub one t)
    go_BlockReward_loop u one kPrev s

def go_BlockReward (p : GoParams) (height : Nat) : Nat :=
  if (height == 0) then 0
  else
    let halfLife := (EmissionHalfLife / p.blockTime)
    let e := (height - 1)
    let q := (Nat.min (e / halfLife) maxHalvings)
    let r := (e % halfLife)
    let u := (u256Mul r ln2Fixed)
    let u := (u256Div u halfLife)
    let one := (u256Lsh 1 fixedBits)
    let s := one
    let s := go_BlockReward_loop u one hornerTerms s
    let decayed := (u256Mul p.firstReward s)
    let decayed := (u256Rsh decayed (fixedBits + q))
    if (decayed > p.tailReward) then decayed
    else p.tailReward

-- From consensus/ghostrules/timestamp.go
def maxTimestamp : Nat := (1 <<< 63)

def go_CheckTimestamp (p : GoParams) (parentTime blockTime now : Nat) : TimestampResult :=
  if (blockTime >= maxTimestamp) then TimestampResult.errOverflow
  else if (blockTime <= parentTime) then TimestampResult.errNotAfterParent
  else if ((blockTime > p.futureDrift) && ((blockTime - p.futureDrift) > now)) then TimestampResult.errTooFarAhead
  else TimestampResult.ok

-- From core/types/tx_ghost_private.go
def GhostRevealTxType : Nat := 80
def GhostRevealPayloadSize : Nat := 1638986
def GhostRevealEnvelopeSize : Nat := (1 + GhostRevealPayloadSize)
def GhostRevealGas : Nat := 26614792
def GhostRevealV1PayloadSize : Nat := 1638746
def GhostRevealV1EnvelopeSize : Nat := (1 + GhostRevealV1PayloadSize)
def GhostRevealV1Gas : Nat := 26333252

-- From core/ghostpriv/ghostpriv.go and reveal.go
def RevealVersion : Nat := 2
def RevealVersionV1 : Nat := 1
def GasPriv : Nat := GhostRevealGas
def GasPrivV1 : Nat := GhostRevealV1Gas
def FeeSteps : Nat := 1
def EnvelopeSize : Nat := GhostRevealEnvelopeSize
def EnvelopeSizeV1 : Nat := GhostRevealV1EnvelopeSize
def VMax : Nat := (u256Sub (u256Lsh 1 96) 1)

def go_readAmount_ok (w : List Nat) : Bool :=
  if (w.length != 32) then false
  else ((w.take 20)).all (fun b => !(b != 0))

def go_CoverGas (f : GoFee) (beta : Int) (gas : Nat) : Except FeeError GoFee :=
  if beta < 0 then Except.error FeeError.baseFee
  else
    let bNat := beta.toNat
    if bNat >= U256_MOD then Except.error FeeError.revealCover
    else
      let b := if (bNat < f.price) then f.price else bNat
      let (burn, overflow) := u256MulOverflow gas b
      if (overflow || (burn > f.total)) then Except.error FeeError.revealCover
      else Except.ok { f with burn := burn, tip := (u256Sub f.total burn) }

def go_WindowFeeStep (u : Nat) : Option Nat :=
  let (next, o1) := u256AddOverflow u (u256Div u 8)
  let (next, o2) := u256AddOverflow next (u256Div u 20000)
  let (next, o3) := u256AddOverflow next 1
  if o1 || o2 || o3 then none else some next

def go_WindowFeeSteps : Nat → Nat → Option Nat
  | 0, u => some u
  | n + 1, u => go_WindowFeeStep u >>= go_WindowFeeSteps n

def go_WindowFeeGas (bRef : Int) (gas : Nat) : Except FeeError GoFee :=
  if bRef < 0 then Except.error FeeError.baseFee
  else
    let u0 := bRef.toNat
    if u0 >= U256_MOD then Except.error FeeError.baseFee
    else
      match go_WindowFeeSteps FeeSteps u0 with
      | none => Except.error FeeError.baseFee
      | some u =>
        let (base, overflow) := u256MulOverflow gas u
        if overflow then Except.error FeeError.baseFee
        else
          let tip := (u256Div base 10)
          let tip := if (!((u256Mod base 10) == 0)) then (u256Add tip 1) else tip
          let (total, overflow) := u256AddOverflow base tip
          if overflow then Except.error FeeError.baseFee
          else Except.ok { price := u, basePart := base, burn := base, tip := tip, total := total }

def go_WindowStart (h : Nat) : Nat :=
  ((h / 4) * 4)

def go_Reveal_IsV1 (r : GoRevealMeta) : Bool :=
  (r.version == RevealVersionV1)

def go_Reveal_Gas (r : GoRevealMeta) : Nat :=
  if (go_Reveal_IsV1 r) then GasPrivV1 else GasPriv

def go_DecodeRevealDispatch (txType envLen version : Nat) (tagZero : Bool) :
    Except RevealDispatchError (Nat × Nat) :=
  if envLen == 0 || txType != GhostRevealTxType then Except.error RevealDispatchError.length
  else
    let want :=
      if envLen == EnvelopeSize then some RevealVersion
      else if envLen == EnvelopeSizeV1 then some RevealVersionV1
      else none
    match want with
    | none => Except.error RevealDispatchError.length
    | some want =>
      let r : GoRevealMeta := { version := version }
      if (r.version != want) then Except.error RevealDispatchError.version
      else if (!(go_Reveal_IsV1 r)) && tagZero then Except.error RevealDispatchError.zeroTag
      else Except.ok (want, go_Reveal_Gas r)

-- From core/ghostpriv/escrow.go
def go_EscrowSlot_Balanced (s : GoEscrowSlot) : Bool :=
  let (sum, ok) := [s.remaining, s.paid, s.recommitted, s.actionDebits, s.forfeited].foldl
    (fun (acc, ok) v =>
      let (next, ov) := u256AddOverflow acc v
      (next, ok && !ov))
    (0, true)
  ok && (sum == s.out)

def go_EscrowSlot_close (s : GoEscrowSlot) : GoEscrowSlot :=
  { s with openFlag := false }

def go_EscrowSlot_closeIfEmpty (s : GoEscrowSlot) : GoEscrowSlot :=
  if (!(s.remaining == 0)) then s else go_EscrowSlot_close s

def go_EscrowSlot_take (s : GoEscrowSlot) (amount minVal counter : Nat) :
    Except EscrowError (Nat × Nat) :=
  if (amount < minVal) || (amount > s.remaining) then Except.error EscrowError.amount
  else Except.ok ((u256Sub s.remaining amount), (u256Add counter amount))

def go_OpenEscrowSlot (out : Nat) : Except EscrowError GoEscrowSlot :=
  if (out == 0) || (out > VMax) then Except.error EscrowError.amount
  else Except.ok {
    openFlag := true,
    actionNonce := 0,
    remaining := out,
    out := out,
    paid := 0,
    recommitted := 0,
    actionDebits := 0,
    forfeited := 0
  }

def go_PayEscrowSlot (s : GoEscrowSlot) (amount : Nat) : Except EscrowError GoEscrowSlot :=
  if !s.openFlag then Except.error EscrowError.closed
  else
    match go_EscrowSlot_take s amount 1 s.paid with
    | Except.error e => Except.error e
    | Except.ok (rem', paid') =>
      Except.ok (go_EscrowSlot_closeIfEmpty { s with remaining := rem', paid := paid' })

def go_RecommitEscrowSlot (s : GoEscrowSlot) (amount : Nat) : Except EscrowError GoEscrowSlot :=
  if !s.openFlag then Except.error EscrowError.closed
  else
    match go_EscrowSlot_take s amount 1 s.recommitted with
    | Except.error e => Except.error e
    | Except.ok (rem', rec') =>
      Except.ok (go_EscrowSlot_closeIfEmpty { s with remaining := rem', recommitted := rec' })

def go_DebitEscrowSlot (s : GoEscrowSlot) (debit : Nat) : Except EscrowError GoEscrowSlot :=
  if !s.openFlag then Except.error EscrowError.closed
  else if (s.actionNonce == GO_U64_MAX) then Except.error EscrowError.nonce
  else
    match go_EscrowSlot_take s debit 0 s.actionDebits with
    | Except.error e => Except.error e
    | Except.ok (rem', deb') =>
      Except.ok (go_EscrowSlot_closeIfEmpty { s with remaining := rem', actionDebits := deb', actionNonce := s.actionNonce + 1 })

def go_CloseEscrowSlot (s : GoEscrowSlot) : Except EscrowError GoEscrowSlot :=
  if !s.openFlag then Except.error EscrowError.closed
  else
    let forfeited := s.remaining
    Except.ok (go_EscrowSlot_close { s with forfeited := (u256Add s.forfeited forfeited), remaining := 0 })

end Ghost.CodeProofs.Go
