-- Extracted by the hint evaluator test in both libraries.
import HintValues

namespace Ghost.Hint

def q : Int := 8380417
def half : Int := 95232

def read (r : Row) : Values where
  high := packed r 0 6
  room := packed r 6 6
  last := r 12
  inv := r 13
  shifted := packed r 14 18
  slack := packed r 32 18
  pos := r 50
  distance := packed r 51 17
  hint := r 68
  wrap := r 69
  result := packed r 70 6
  remaining := packed r 76 6

def bitCells (r : Row) := ∀ i < 82, i ≠ 13 → i ≠ 69 →
  (r i * (r i - 1)) % (modulus : Int) = 0

def resultBits (r : Row) : Row := fun i => r (82*(i/6)+70+i%6)
def limb (r : Row) (k : Nat) := packed (resultBits r) (16*k) 16
def bitCount (r : Row) : Nat → Int
  | 0 => 0
  | j+1 => bitCount r j + r (82*j+68)

def incoming (d : Values) : Int := (((d.high * 190464) + d.shifted) - 95231)

structure Enabled (d : Values) : Prop where
  cap : ((d.high + d.room) - 44) % (modulus : Int) = 0
  edge : ((d.high - 44) * d.last) % (modulus : Int) = 0
  edgeInv : ((d.last - 1) + ((d.high - 44) * d.inv)) % (modulus : Int) = 0
  centered : ((d.shifted + d.slack) - 190463) % (modulus : Int) = 0
  sign : ((d.distance - (d.pos * (((d.shifted - 95231) - d.last) - 1))) - ((1 - d.pos) * (-((d.shifted - 95231) - d.last)))) % (modulus : Int) = 0
  carry : ((d.wrap * (d.wrap - 1)) * (d.wrap + 1)) % (modulus : Int) = 0
  adjusted : ((d.result - ((d.high - (d.last * 44)) + (d.hint * ((d.pos * 2) - 1)))) - (d.wrap * 44)) % (modulus : Int) = 0
  limit : ((d.result + d.remaining) - 43) % (modulus : Int) = 0

def auxiliaries : List Int := [
  1875997790, 1545064544, 1198372572, 1669537593, 50331648, 516222031,
  1218555689, 1305902219, 1398101334, 632740718, 532923332, 1159153106,
  62914560, 1948321859, 67108864, 1666151107, 1797558858, 1864135112,
  1780966007, 483183821, 83886080, 962866310, 1738729659, 383479223,
  100663296, 423845457, 782936747, 1065846664, 125829120, 134217728,
  1581851795, 1548666093, 167772160, 1464193397, 201326592, 1565873494,
  251658240, 1150437669, 335544320, 402653184, 503316480, 671088640,
  1006632960, 2013265920, 0]

end Ghost.Hint
