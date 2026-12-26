import PayHistory

namespace Ghost.CoinAdmission

structure Retry where
  error : Option RevealEncoding.Fault
  calls : List RevealEncoding.Call
  deriving DecidableEq

structure Row where
  id : Nat
  approval : Result
  input : Option Request
  after : Option Error
  submitted : Option Retry
  deriving DecidableEq

namespace Fixture

def chain (id : Nat) :=
  match id with
  | 64 => 0
  | 65 => 18446744073709551615
  | _ => 0x0102030405060708

def maximum : Nat := 79228162514264337593543950335

def balance (id : Nat) :=
  match id with
  | 2 => 12
  | 3 | 4 => 11
  | 9 | 37 | 38 => 10
  | 10 => 9
  | 12 => 0
  | 31 | 32 | 33 => maximum
  | 62 => 66364
  | _ => 1000

def fee (id : Nat) :=
  match id with
  | 31 => 1
  | 32 | 63 => 0
  | 33 => maximum
  | 62 => 66051
  | _ => 10

def initialQuote (id : Nat) : Except RevealEncoding.QuoteFault Nat :=
  match id with
  | 26 => .error .amount
  | 27 => .error .header
  | 28 => .error .range
  | 29 => .error .window
  | 30 | 35 | 36 => .error .cover
  | _ => .ok (fee id)

def proposed (id : Nat) : Terms :=
  let recipient := if [22,37,38,39].contains id then 0 else if id = 65 then 2^160-1 else 77
  let cap := if [11,37].contains id then fee id - 1 else if id = 1 then maximum else fee id
  let payment := match id with
    | 1 | 3 | 9 | 32 | 33 | 61 | 62 => none
    | 2 | 4 => some 1
    | 5 | 39 | 40 => some 0
    | 6 => some 990
    | 7 => some 989
    | 8 => some 991
    | 31 => some (maximum-2)
    | _ => some 40
  ⟨if id = 17 then chain id + 1 else chain id,cap,recipient,payment⟩

def made (id : Nat) : Snapshot :=
  let marker := if id = 21 then 0 else 15
  let serial := match id with
    | 23 | 39 | 40 | 41 => 18446744073709551615
    | 24 => 18446744073709551614
    | _ => 2
  let opening := if [18,34,35].contains id then none else
    some (if id = 19 then 12 else 11,if [20,36].contains id then 16 else marker)
  let state : CoinRecovery.Status := match id with
    | 12 => .empty
    | 13 | 34 | 35 => .spent
    | 14 => .waiting
    | _ => .settled ⟨98,21⟩
  { now := ⟨⟨3,pack 32 9⟩,100,fun _ => none,fun _ _ => .error .header⟩
    recordTip := ⟨if id = 15 then 4 else 3,pack 32 (if [16,34].contains id then 7 else 9)⟩
    recordChain := chain id
    coin := ⟨serial,balance id,1,2,11,marker,91⟩
    state, path := if [25,41].contains id then none else some 0
    domain := pack 32 123, opening, price := initialQuote id }

def reply (id : Nat) : Reply :=
  ⟨id != 42,pack 32 33,List.replicate 380 77,List.replicate 16 (if id = 43 then 0 else 79),
    pack 32 (if id = 44 then 0 else 81)⟩

def now (id : Nat) : Snapshot :=
  let network := if id = 51 then 4 else 3
  let height := if id = 49 then 99 else 101
  let roots := match id with
    | 46 | 49 | 61 => some (pack 32 21)
    | 48 => some (pack 32 5)
    | _ => none
  let price := match id with
    | 58 => Except.error RevealEncoding.QuoteFault.window
    | 59 => .ok (amount (fee id + 1))
    | _ => .ok (amount (fee id))
  let updated := if [46,47,48,49,61].contains id then 20 else 21
  let s := made id
  { s with
    now := ⟨⟨network,pack 32 16⟩,height,fun _ => roots,fun _ _ => price⟩
    recordTip := ⟨network,pack 32 (if id = 52 then 17 else 16)⟩
    recordChain := if id = 53 then chain id + 1 else chain id
    state := if id = 50 then .spent else .settled ⟨height-2,updated⟩
    coin := {s.coin with
      marker := if id = 54 then 16 else s.coin.marker
      leaf := if id = 55 then 12 else 11
      position := if id = 56 then 3 else 2
      tree := if id = 57 then 2 else 1} }

def expect (id : Nat) : Row :=
  let s := made id
  let t := proposed id
  let r := reply id
  let guard := run (approval s t)
  if guard.error.isSome then ⟨id,guard,none,none,none⟩ else
  let x := handoff s (now id) t r
  let size := if id = 60 then 1638401 else 3
  let retry : Option Retry := if (post r).isSome then none else
    some ⟨RevealEncoding.first (x.checks size),x.calls size⟩
  ⟨id,guard,some (request s t),post r,retry⟩

end Fixture
end Ghost.CoinAdmission
