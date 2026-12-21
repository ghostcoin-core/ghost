import ReceiptEncoding

-- Projected from the selected node index encoding and block limit.
namespace Ghost.Opening

def blockCeiling : Nat := 30000000

def positionWidth (n : Nat) : Nat :=
  if n < 2^8 then 1 else
  if n < 2^16 then 2 else
  if n < 2^24 then 3 else
  if n < 2^32 then 4 else
  if n < 2^40 then 5 else
  if n < 2^48 then 6 else
  if n < 2^56 then 7 else 8

def encodePosition (n : Nat) :=
  if n = 0 then [128] else
  if n < 128 then [n] else
  (128 + positionWidth n) :: fixed (positionWidth n) n

def pathKey : List Nat → List Nat
  | [] => [16]
  | b :: bs => b / 16 :: b % 16 :: pathKey bs

end Ghost.Opening
