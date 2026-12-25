import RecoveredDecision
import CheckedRange
import RecoveryObserved

namespace Ghost.Recovery

theorem readerFrames :
    readFrames.length = 7 ∧ readFrames.all (fun (n, count, bytes) =>
      requestBytes n == count && ((label.length :: label) ++ RootWire.idBytes n) == bytes) =
      true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem readerCases :
    readRows.length = 40 ∧ readRows.all (fun (n, steps, result) =>
      decide (streamedInput n steps = result)) = true := by decide +kernel

def sizeResult (n : Nat) :=
  if n/64 < 2^32-1 ∧ copyBytes n < 2^64 then copyBytes n else 0

theorem memoryLimit (n z : Nat) :
    readable (2^64-1) n z ↔ z ≠ 0 ∧ sizeResult n = z := by
  unfold readable sizeResult copyBytes
  split <;> omega

set_option maxHeartbeats 5000000 in
theorem refreshCases :
    intervals.length = 192 ∧ intervals.all (fun (h,t,n) =>
      t == h+n && n == 2 + extension (h+2) t && decide (t < 2^64)) = true := by
  decide +kernel

theorem associatedBytes : domains.length = 4 ∧
    domains.all (fun (n,wire) => associated n == wire) = true := by decide +kernel

theorem storedLengths : sizesChecked.length = 13 ∧
    sizesChecked.all (fun (n,total) => sizeResult n == total) = true := by decide +kernel

def purposes (n : Nat) := (List.range n).map fun i => 1 + i%2

set_option maxHeartbeats 3000000 in
theorem purposeCases : marks.length = 77 ∧ marks.all (fun (n,i,p) =>
    purpose (.spent i) (some (purposes n)) == some p) = true := by decide +kernel

def validNote : Decoded := ⟨⟨true,0,0,true,7,3⟩,42,20⟩
def validLeaf : Leaf := ⟨some 7,42⟩
def absent : Prior := fun _ => none

theorem noteCases :
    scan absent validLeaf (some validNote) = .found ∧
    scan (fun _ => some (42,3)) validLeaf (some validNote) = .skip ∧
    scan (fun _ => some (42,4)) validLeaf (some validNote) = .conflict ∧
    scan absent ⟨some 6,42⟩ (some validNote) = .mismatch ∧
    scan absent validLeaf none = .skip := by decide

def code : Decision → Nat
  | .malformed => 0
  | .mismatch => 1
  | .conflict => 2
  | .skip => 3
  | .found => 4

def trial (i : Nat) :=
  let prior : Prior := fun _ =>
    match i / 64 with
    | 1 => some (42,3)
    | 2 => some (42,4)
    | 3 => some (43,3)
    | _ => none
  let n : Note := ⟨decide (i%2=0),i/2%2,i/4%2,decide (i/8%2=0),7+i/16%2,3⟩
  code (scan prior validLeaf (some ⟨n,42+i/32%2,20⟩))

set_option maxHeartbeats 4000000 in
theorem fieldChecks : (List.range 256).map trial = noteResults := by decide +kernel

def start : Boundary := ⟨5256000,7⟩
def branch (k : Nat) : List Block :=
  [⟨⟨5256001,8⟩,7,[]⟩,⟨⟨5256002,k⟩,8,[(4,if k = 9 then 1 else 2)]⟩]
def chosen (k : Nat) : Selection := ⟨⟨5256002,k⟩,fun _ => none,fun _ => true⟩

theorem changedPurpose :
    accept (chosen 9) start (branch 9) = true ∧ accept (chosen 10) start (branch 9) = false ∧
    accept (chosen 10) start (branch 10) = true ∧
    logs (branch 9) = [(4,1)] ∧ logs (branch 10) = [(4,2)] ∧
    rewind [] (branch 9) 0 ++ logs (branch 10) = [(4,2)] := by decide

end Ghost.Recovery

#print axioms Ghost.Recovery.readerFrames
#print axioms Ghost.Recovery.readerCases
#print axioms Ghost.Recovery.memoryLimit
#print axioms Ghost.Recovery.refreshCases
#print axioms Ghost.Recovery.associatedBytes
#print axioms Ghost.Recovery.storedLengths
#print axioms Ghost.Recovery.purposeCases
#print axioms Ghost.Recovery.noteCases
#print axioms Ghost.Recovery.fieldChecks
#print axioms Ghost.Recovery.changedPurpose
