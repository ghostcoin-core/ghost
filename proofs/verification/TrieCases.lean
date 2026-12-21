import TrieDecode
import ReceiptCases

namespace Ghost.Opening
namespace Samples

def rootAt17 := Sample.packed path0Hash

def top := unpacked path0Bytes 115
def middle := unpacked path1Bytes 115
def terminal := unpacked path2Bytes 391
def path17 : TrieProof := [top,middle,terminal]

def mixed : Issued where
  item := act false
  location := ⟨0,0⟩
  earlierGas := 17 * 83744
  bloom := fun i => Sample.byteAt revokeCaseReceipt.bloom i.val
  topic := Sample.packed revokeCaseReceipt.topic

-- Evaluate only at the three inputs whose digests both libraries check.
def hashesAt17 (H : Hash) :=
  H top = rootAt17 ∧ H middle = Sample.packed path1Hash ∧ H terminal = Sample.packed path2Hash

def observedNodes : Hash := fun n =>
  if n = top then rootAt17 else
  if n = middle then Sample.packed path1Hash else
  if n = terminal then Sample.packed path2Hash else
  fun _ => 0

set_option maxRecDepth 8192 in
theorem observedDigests : hashesAt17 observedNodes := by
  unfold hashesAt17
  refine ⟨?_,?_,?_⟩ <;> funext i <;> revert i <;> decide +kernel

set_option maxRecDepth 8192 in
theorem firstTwoSteps :
    decodePath top (route 17) = some (.child [1,16] (rawBytes (Sample.packed path1Hash))) ∧
    decodePath middle [1,16] = some (.child [16] (rawBytes (Sample.packed path2Hash))) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem mixedTerminal : decodePath terminal [16] = some (.value mixed.bytes) := by
  decide +kernel

theorem mixedProof {H} (ok : hashesAt17 H) :
    authentic H decodePath rootAt17 17 path17 (some mixed.bytes) := by
  unfold authentic path17
  rw [walk,ok.1,if_pos rfl,firstTwoSteps.1]
  simp only
  rw [walk,ok.2.1,if_pos rfl,firstTwoSteps.2]
  simp only
  rw [walk,ok.2.2,if_pos rfl,mixedTerminal]
  rfl

theorem mixedReached : ∃ K H, mixed.valid K ∧
    authentic H decodePath rootAt17 17 path17 (some mixed.bytes) := by
  obtain ⟨K,_,d⟩ := allReachable
  refine ⟨K,observedNodes,⟨d false,?_,by decide⟩,mixedProof observedDigests⟩
  intro wrong
  contradiction

-- The same proof is insufficient for the preceding transfer. The
-- missing key after the final transfer has a shorter proof of absence.
set_option maxRecDepth 8192 in
theorem differentPosition :
    walk observedNodes decodePath (rawBytes rootAt17) (route 16) path17 = none ∧
    walk observedNodes decodePath (rawBytes rootAt17) (route 17) [top,middle] = none ∧
    walk observedNodes decodePath (rawBytes rootAt17) (route 19) [top,middle] = some none := by
  decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.observedDigests
#print axioms Ghost.Opening.Samples.firstTwoSteps
#print axioms Ghost.Opening.Samples.mixedTerminal
#print axioms Ghost.Opening.Samples.mixedProof
#print axioms Ghost.Opening.Samples.mixedReached
#print axioms Ghost.Opening.Samples.differentPosition
