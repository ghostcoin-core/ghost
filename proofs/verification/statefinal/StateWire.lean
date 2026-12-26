import StateOrigin
import SlotBytes

namespace Ghost.StateFinal

structure OriginTrial where
  path : Bool
  cleared : Bool
  base : Word
  first : Option Word
  incomplete : Bool
  after : Option Word

structure WireTrial where
  value : Bytes
  trimmed : Bytes
  encoded : Option Bytes
  after : Bytes

def originCheck (r : OriginTrial) : Bool :=
  decide (nodeOrigin r.path r.cleared false {base := r.base,first := r.first} =
    (r.incomplete,r.after))

def wireCheck (r : WireTrial) : Bool :=
  decide (r.value.length = width ∧ trim r.value = r.trimmed ∧
    encodeWord r.value = r.encoded ∧ decodeWord r.encoded = some r.after ∧ r.after = r.value)

end Ghost.StateFinal
