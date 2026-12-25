-- Projected by project.go from the selected BlockChain.insertChain loop.
import ImportSpec

namespace Ghost.Import

def nodeImport (c : Candidate) : Decision :=
  match c.inspect.error with
  | some e => .stop e
  | none =>
    if c.stop then .stop .interrupted else
    if c.banned then .stop .banned else
    if !c.opens then .stop .parent else
    let p := c.process
    match p.failure with
    | some why => .stop (.processor why)
    | none =>
      let post := c.post { p.out with receipts := p.out.receipts, gas := p.out.gas }
      match Validation.validateState post with
      | some why => .stop (.post why)
      | none => .write (c.setHead) p.out

end Ghost.Import
