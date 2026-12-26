import TotalState

namespace Ghost.TotalWords

def totals (s : Store) : Counter × Counter :=
  (load s (slot totalIn), load s (slot totalOut))

def held (s : Store) : Counter := load s (slot totalEscrow)

def hidden (s : Store) : Option Counter :=
  let pair := totals s
  if (gtFlag pair.2 pair.1).val ≠ 0 then none else some (sub pair.1 pair.2)

def created (s : Store) : Store := if s.isNone then some empty else s

def activated (s : Store) : Account :=
  let a := atAccount (created s)
  if a.nonce = 0 then {a with nonce := 1} else a

def addTotal (s : Store) (i : Limb) (v : Counter) : Option Account :=
  let key := slot i
  let cur := load s key
  let sum := addOverflow cur v
  if sum.2.val ≠ 0 then none
  else some (write (activated s) key (bytes32 sum.1))

def subTotal (s : Store) (i : Limb) (v : Counter) : Option Account :=
  let key := slot i
  let cur := load s key
  if (gtFlag v cur).val ≠ 0 then none
  else some (write (atAccount s) key (bytes32 (sub cur v)))

end Ghost.TotalWords
