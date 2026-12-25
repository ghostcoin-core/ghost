-- Generated from the selected Go AST by project.go.
import BlockGasSpec

namespace Ghost.BlockGas
open Ghost.TxGate

def nodeReserve (pool amount : Nat) : Option Nat :=
  if pool < amount then none else some (pool - amount)

def nodeReturn (pool amount : Nat) : Option Nat :=
  if pool > cap - 1 - amount then none else some (pool + amount)

def nodeCost (x : Input) (h : ProcessorHandler) : Cost :=
  match h with
  | .accountMsg | .binding => ⟨x.limit, x.returned, !x.reverted⟩
  | .reveal | .bundle | .policyAction => ⟨x.limit, 0, true⟩
  | .publicRoot => ⟨0, 0, true⟩

def nodeReceipt (kind used : Nat) (c : Cost) : Receipt :=
  ⟨kind, c.success, c.net, (used + c.net) % cap⟩

end Ghost.BlockGas
