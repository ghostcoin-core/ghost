-- Checked positions and message prefixes for ordinary input rules.
namespace Ghost.Rule

def ruleStart : Nat := 0
def ruleEnd : Nat := 47
def ruleTag : List Nat := [22, 103, 104, 111, 115, 116, 47, 114, 101, 118, 101, 97, 108, 45, 112, 111, 108, 105, 99, 121, 47, 118, 50]
def overrideStart : Nat := 48
def overrideEnd : Nat := 71
def overrideTag : List Nat := [24, 103, 104, 111, 115, 116, 47, 112, 111, 108, 105, 99, 121, 45, 111, 118, 101, 114, 114, 105, 100, 101, 47, 118, 49]
def useBit : Nat := 3824
def ruleBase : Nat := 3825
def overrideBase : Nat := 3857
def inverse : Nat := 3889

end Ghost.Rule
