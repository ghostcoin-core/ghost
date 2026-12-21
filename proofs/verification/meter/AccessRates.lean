-- Compared with the pinned VM's storage gas calculator.
namespace Ghost.Meter

def firstDebitWord : Nat := 22100
def coldRepeat : Nat := 2200
def warmRepeat : Nat := 100
def actionLogBytes : Nat := 160
def callBytes : Nat := 580
def coldAccount : Nat := 2600
def debitSlots : Nat := 8

def fullCharge : Nat := 260000

end Ghost.Meter
