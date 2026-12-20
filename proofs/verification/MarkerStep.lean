/- Projected by project-spend.go from the pinned ordinary reveal paths. -/
namespace Ghost.Spend

abbrev Address := BitVec 160
abbrev Word := BitVec 256
abbrev Slot := Address × Word
abbrev Store := Slot → Word

def coinAccount : Address := 0x67686f7374000000000000000000000000000003
def dataAccount : Address := 0x67686f7374000000000000000000000000000004

inductive Action where
  | coin
  | release
  | revoke

def account : Action → Address
  | .coin => coinAccount
  | .release => dataAccount
  | .revoke => dataAccount

def markSpent (s : Store) (slot : Slot) : Option Store :=
  if s slot ≠ 0 then none
  else if slot.2 = 0 then none
  else some (fun p => if p = slot then 1 else s p)

end Ghost.Spend
