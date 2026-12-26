-- Generated from the selected handlers and EVM trace callbacks.
import CallRules

namespace Ghost.VMShared

def handlers : List Nat := [242,244]

def inherited (k : VMCalls.Kind) : Bool := if k = .delegate then true else false

end Ghost.VMShared
