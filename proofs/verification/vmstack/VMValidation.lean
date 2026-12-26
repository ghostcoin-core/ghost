import VMEffects

namespace Ghost.VMStack

def layout (r : Row) : Bool :=
  match r.handler with
  | .push n => decide (n ≤ 32 ∧ r.code = 95+n ∧ r.accesses = [.push])
  | .dup n => decide (1 ≤ n ∧ n ≤ 16 ∧ r.code = 127+n ∧ r.accesses = [.dup n])
  | .swap n => decide (1 ≤ n ∧ n ≤ 16 ∧ r.code = 143+n ∧ r.accesses = [.swap (n+1)])
  | .jump => decide (r.code = 86 ∧ r.accesses = [.pop])
  | .jumpi => decide (r.code = 87 ∧ r.accesses = [.pop,.pop])
  | .invalid => decide (r.accesses = [] ∧ (r.code < 95 ∨ 159 < r.code))
  | .halt => decide (r.code = 0 ∨ r.code = 243 ∨ r.code = 255)
  | .revert => decide (r.code = 253 ∧ r.accesses = [.pop,.pop])
  | .next => decide (r.code ≠ 86 ∧ r.code ≠ 87 ∧ (r.code < 95 ∨ 159 < r.code))

def check (r : Row) : Bool :=
  decide (summarize r.accesses = r.declared ∧ r.declared.take ≤ limit ∧
    r.declared.give ≤ limit ∧ (r.external = true → 0 < r.declared.take)) &&
  shaped r.accesses && r.reads.all (fun i => decide (i < r.declared.take)) && layout r

end Ghost.VMStack
