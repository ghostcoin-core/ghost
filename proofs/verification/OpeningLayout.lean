-- Extracted from the expanded schedules and checked evaluator selectors.
namespace Ghost.Opening

structure Plan where
  height : Nat
  width : Nat
  publicSize : Nat
  fingerprintRow : Nat
  fingerprintStart : Nat
  commitmentRow : Nat
  markerRow : Nat
  markerStart : Nat
  markerOutput : Option Nat
  rootOutput : Nat
  markerTag : List Nat
  typeTag : List Nat
  fingerprintTag : List Nat
  commitmentTag : List Nat
  treeTag : List Nat
  treeRow : Nat

inductive Port where
  | parameter (i : Nat)
  | argument (i : Nat)
  | constant (v : Nat)
  | binding (i : Nat)
  deriving DecidableEq

def digestCols : List Nat := [2629, 2630, 2631, 2632, 2469, 2470, 2471, 2472, 2473, 2474, 2475, 2476, 2477, 2478, 2479, 2480]
def carryBase : Nat := 3722
def blockBase : Nat := 2633
def blockBytes : Nat := 136
def rounds : Nat := 24
def reserve : Nat := 250000000000000000
def reserveWord : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 120, 45, 172, 233, 217, 0, 0]
def directionColumn : Nat := 3721
def treeDepth : Nat := 32
def intervalDepth : Nat := 40

def coinBindingTag : List Nat := [28, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 50]
def coinBindingRow : Nat := 1008
def coinBindingLength : Nat := 623
def coinBindingEnd : Nat := 1127

def coin : Plan where
  height := 2048
  width := 3890
  publicSize := 655
  fingerprintRow := 72
  fingerprintStart := 26
  commitmentRow := 120
  markerRow := 912
  markerStart := 21
  markerOutput := some 79
  rootOutput := 47
  markerTag := [20, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 109, 97, 114, 107, 101, 114, 47, 118, 50]
  typeTag := [2, 1]
  fingerprintTag := [25, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 102, 105, 110, 103, 101, 114, 112, 114, 105, 110, 116, 47, 118, 50]
  commitmentTag := [24, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 99, 111, 109, 109, 105, 116, 109, 101, 110, 116, 47, 118, 49]
  treeTag := [23, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 116, 114, 101, 101, 45, 110, 111, 100, 101, 47, 118, 49]
  treeRow := 144

def changeFingerprint : Nat := 936
def changeCommitment : Nat := 984
def changeOutput : Nat := 111

def coinPort (i : Nat) : Port :=
  if i < 42 then .parameter (0 + (i - 0)) else
  if i < 43 then .constant 1 else
  if i < 45 then .constant 2 else
  if i < 47 then .constant 1 else
  if i < 143 then .argument (0 + (i - 47)) else
  if i < 227 then .argument (476 + (i - 143)) else
  if i < 607 then .argument (96 + (i - 227)) else
  if i < 623 then .argument (560 + (i - 607)) else
  .binding (i - 623)

def dataBindingTag : List Nat := [28, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49]
def dataBindingRow : Nat := 864
def dataBindingLength : Nat := 239
def dataBindingEnd : Nat := 911
def dataContent : Nat := 207
def dataRule : Nat := 175

def data : Plan where
  height := 1024
  width := 3802
  publicSize := 271
  fingerprintRow := 0
  fingerprintStart := 26
  commitmentRow := 48
  markerRow := 840
  markerStart := 21
  markerOutput := some 79
  rootOutput := 47
  markerTag := [20, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 109, 97, 114, 107, 101, 114, 47, 118, 50]
  typeTag := [2, 2]
  fingerprintTag := [25, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 102, 105, 110, 103, 101, 114, 112, 114, 105, 110, 116, 47, 118, 50]
  commitmentTag := [24, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 99, 111, 109, 109, 105, 116, 109, 101, 110, 116, 47, 118, 49]
  treeTag := [23, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 116, 114, 101, 101, 45, 110, 111, 100, 101, 47, 118, 49]
  treeRow := 72

def dataPort (i : Nat) : Port :=
  if i < 42 then .parameter (0 + (i - 0)) else
  if i < 43 then .constant 2 else
  if i < 44 then .constant 1 else
  if i < 46 then .constant 2 else
  if i < 239 then .argument (0 + (i - 46)) else
  .binding (i - 239)

def holdBindingTag : List Nat := [21, 103, 104, 111, 115, 116, 47, 104, 111, 108, 100, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49]
def holdBindingRow : Nat := 1848
def holdBindingLength : Nat := 207
def holdBindingEnd : Nat := 1895
def holdContent : Nat := 175

def hold : Plan where
  height := 2048
  width := 3802
  publicSize := 239
  fingerprintRow := 0
  fingerprintStart := 26
  commitmentRow := 48
  markerRow := 840
  markerStart := 21
  markerOutput := none
  rootOutput := 47
  markerTag := [20, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 109, 97, 114, 107, 101, 114, 47, 118, 50]
  typeTag := [2, 2]
  fingerprintTag := [25, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 102, 105, 110, 103, 101, 114, 112, 114, 105, 110, 116, 47, 118, 50]
  commitmentTag := [24, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 99, 111, 109, 109, 105, 116, 109, 101, 110, 116, 47, 118, 49]
  treeTag := [23, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 116, 114, 101, 101, 45, 110, 111, 100, 101, 47, 118, 49]
  treeRow := 72

def absenceRow : Nat := 864
def absenceTag : List Nat := [29, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 109, 97, 114, 107, 101, 114, 45, 115, 101, 116, 45, 108, 101, 97, 102, 47, 118, 49]
def intervalNodeTag : List Nat := [29, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 109, 97, 114, 107, 101, 114, 45, 115, 101, 116, 45, 110, 111, 100, 101, 47, 118, 49]
def absenceOutput : Nat := 79
def intervalRow : Nat := 863
def markerByte : Nat := 0
def lowDifference : Nat := 32
def highDifference : Nat := 68
def lowBorrow : Nat := 3145
def highBorrow : Nat := 3433
def zeroNext : Nat := 3465
def lowValue : Nat := 30
def highValue : Nat := 62

def holdPort (i : Nat) : Port :=
  if i < 42 then .parameter (0 + (i - 0)) else
  if i < 43 then .constant 3 else
  if i < 44 then .constant 1 else
  if i < 46 then .constant 2 else
  if i < 47 then .constant 4 else
  if i < 207 then .argument (2 + (i - 47)) else
  .binding (i - 207)

end Ghost.Opening
