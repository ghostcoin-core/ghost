import VMBytes

namespace Ghost.VMStack

def FitScan (code : List UInt8) : Nat → Nat → Prop
  | 0,_ => True
  | fuel+1,pc =>
    pc < code.length →
      FitGroups (code.length/8+1+4) (pc+1) (groups (width (getOp code pc))) ∧
        FitScan code fuel (advance code pc)

theorem fillExact (code : List UInt8) (fuel pc : Nat) {bits : Bytes}
    (empty : Clear bits pc) (bound : Bounded bits) :
    FitScan code fuel pc ∧ Bounded (fillBitmap code fuel pc bits) ∧
      ∀ i, bitAt (fillBitmap code fuel pc bits) i = (bitAt bits i || nodeBitmap code i fuel pc) := by
  induction fuel generalizing pc bits with
  | zero => simp [FitScan,fillBitmap,bound,nodeBitmap]
  | succ fuel ih =>
    by_cases inside : pc < code.length
    · have room : pc+1+(groups (width (getOp code pc))).sum ≤ code.length+32 := by
        rw [groupWidth]
        have widthBound := skipRange (getOp code pc)
        omega
      have fresh : Clear bits (pc+1) := fun i yes => empty i (by omega)
      obtain ⟨fit,small,clear,read⟩ := chunks (supported _) fresh bound room
      rw [groupWidth] at clear
      obtain ⟨rest,cap,after⟩ := ih (advance code pc) clear small
      rw [FitScan,fillBitmap,if_neg (Nat.not_le_of_gt inside)]
      refine ⟨fun _ => ⟨fit,rest⟩,cap,?_⟩
      intro i
      rw [after,read,nodeBitmap,if_neg (Nat.not_le_of_gt inside),Bool.or_assoc]
    · simp [FitScan,inside,fillBitmap,nodeBitmap,Nat.le_of_not_lt inside,bound]

theorem filled (code : List UInt8) :
    FitScan code code.length 0 ∧ Bounded (fillBitmap code code.length 0 (fun _ => 0)) ∧
      packed code = isInstruction code := by
  have empty : Clear (fun _ => 0) 0 := by intro i hi; simp [bitAt]
  have small : Bounded (fun _ => 0) := by intro i; exact Nat.zero_lt_succ _
  obtain ⟨fit,bound,read⟩ := fillExact code code.length 0 empty small
  refine ⟨fit,bound,?_⟩
  funext target
  rw [packed,segment,read,empty _ (Nat.zero_le _),Bool.false_or]
  rfl

theorem packedRead {code : List UInt8} {target : Nat} (inside : target < code.length) :
    target/8 < code.length/8+1+4 ∧
      (packed code target = true ↔ Boundary code 0 target) := by
  rw [(filled code).2.2]
  exact ⟨by omega,boundaryExact inside⟩

end Ghost.VMStack

#print axioms Ghost.VMStack.fillExact
#print axioms Ghost.VMStack.filled
#print axioms Ghost.VMStack.packedRead
