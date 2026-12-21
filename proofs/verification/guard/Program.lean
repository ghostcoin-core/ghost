import Std

namespace Ghost.Guard

inductive Op where
  | push (width imm : Nat)
  | add | lt | gt | eq | zero | band | shl | shr | data | size | copy
  | time | number | pop | load | store | gas | dest | dup | swap | call | query

def be (width n : Nat) : List Nat :=
  match width with
  | 0 => []
  | k+1 => be k (n / 256) ++ [n % 256]

def encode : Op → List Nat
  | .push w n => (95 + w) :: be w n
  | .add => [0x01]
  | .lt => [0x10]
  | .gt => [0x11]
  | .eq => [0x14]
  | .zero => [0x15]
  | .band => [0x16]
  | .shl => [0x1b]
  | .shr => [0x1c]
  | .data => [0x35]
  | .size => [0x36]
  | .copy => [0x37]
  | .time => [0x42]
  | .number => [0x43]
  | .pop => [0x50]
  | .load => [0x51]
  | .store => [0x52]
  | .gas => [0x5a]
  | .dest => [0x5b]
  | .dup => [0x80]
  | .swap => [0x91]
  | .call => [0xf1]
  | .query => [0xfa]

structure Block where
  body : List Op
  tailByte : Nat

def emit (b : Block) : List Nat := b.body.flatMap encode ++ [b.tailByte]

def releaseSelector : Block :=
  ⟨[.push 1 0, .data, .push 1 224, .shr, .dup, .push 4 1741957771, .eq, .size, .push 1 36,
    .eq, .band, .push 2 43], 0x57⟩

def cancelSelector : Block :=
  ⟨[.push 4 3585260519, .eq, .size, .push 2 516, .eq, .band, .push 2 185], 0x57⟩

def failStop : Block :=
  ⟨[.dest, .push 1 0, .dup], 0xfd⟩

def slotQuery : Block :=
  ⟨[.dest, .pop, .push 4 3030820362, .push 1 224, .shl, .push 1 0, .store, .push 1 4,
    .data, .push 1 4, .store, .push 2 480, .push 2 256, .push 1 36, .push 1 0, .push 1 96,
    .gas, .query, .zero, .push 2 38], 0x57⟩

def addHeight : Block :=
  ⟨[.push 2 416, .load, .dup, .push 2 8640, .add, .dup, .swap, .gt, .push 2 38], 0x57⟩

def heightGate : Block :=
  ⟨[.number, .lt, .push 2 38], 0x57⟩

def addTime : Block :=
  ⟨[.push 2 448, .load, .dup, .push 3 259200, .add, .dup, .swap, .gt, .push 2 38], 0x57⟩

def timeGate : Block :=
  ⟨[.time, .lt, .push 2 38], 0x57⟩

def addressGate : Block :=
  ⟨[.push 2 704, .load, .dup, .push 1 160, .shr, .push 2 38], 0x57⟩

def payCall : Block :=
  ⟨[.push 4 2547310439, .push 1 224, .shl, .push 1 0, .store, .push 1 4, .data, .push 1 4,
    .store, .push 1 36, .store, .push 2 352, .load, .push 1 68, .store, .push 1 0,
    .push 1 0, .push 1 100, .push 1 0, .push 1 0, .push 1 96, .gas, .call, .zero,
    .push 2 38], 0x57⟩

def released : Block :=
  ⟨[], 0x00⟩

def cancelOffset : Block :=
  ⟨[.dest, .push 1 68, .data, .push 1 96, .eq, .zero, .push 2 38], 0x57⟩

def cancelLength : Block :=
  ⟨[.push 1 100, .data, .push 2 380, .eq, .zero, .push 2 38], 0x57⟩

def markerQuery : Block :=
  ⟨[.push 4 3620013541, .push 1 224, .shl, .push 2 768, .store, .push 1 32, .push 2 800,
    .push 1 4, .push 2 768, .push 1 96, .gas, .query, .zero, .push 2 38], 0x57⟩

def settlementQuery : Block :=
  ⟨[.push 4 1665374234, .push 1 224, .shl, .push 2 768, .store, .push 1 64, .push 2 832,
    .push 1 4, .push 2 768, .push 1 96, .gas, .query, .zero, .push 2 38], 0x57⟩

def recommitCall : Block :=
  ⟨[.push 4 1554544104, .push 1 224, .shl, .push 1 0, .store, .push 2 800, .load,
    .push 1 4, .store, .push 1 4, .data, .push 1 36, .store, .push 1 36, .data, .push 1 68,
    .store, .push 2 864, .load, .push 1 100, .store, .push 1 160, .push 1 132, .store,
    .push 2 380, .push 1 164, .store, .push 2 384, .push 1 132, .push 1 196, .copy,
    .push 1 0, .push 1 0, .push 2 580, .push 1 0, .push 1 0, .push 1 96, .gas, .call,
    .zero, .push 2 38], 0x57⟩

def canceled : Block :=
  ⟨[], 0x00⟩

end Ghost.Guard
