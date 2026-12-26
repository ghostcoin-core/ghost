import VMPacked

namespace Ghost.VMStack

variable {code : List UInt8} {start pc dest : Nat}

theorem appendBoundary (path : Boundary code start pc) (next : Boundary code pc dest) :
    Boundary code start dest := by
  induction path with
  | here => exact next
  | step inside _ ih => exact .step inside (ih next)

theorem separated (path : Boundary code start pc) (other : Boundary code start dest)
    (before : pc < dest) : advance code pc ≤ dest := by
  induction path with
  | here => exact forward ((pastImmediate before).mp other).2
  | @step a _ _ tail ih =>
    have pos := forward tail
    have next := (progresses code a).1
    exact ih ((pastImmediate (by omega : a < dest)).mp other).2 before

theorem destination (code : List UInt8) (dest : Nat) :
    validDest code (isInstruction code) dest = true ↔
      dest < 2^64 ∧ dest < code.length ∧ getOp code dest = 91 ∧ Boundary code 0 dest := by
  by_cases fit : dest < 2^64
  · by_cases inside : dest < code.length
    · by_cases tag : getOp code dest = 91
      · simp [validDest,Nat.not_le_of_gt fit,Nat.not_le_of_gt inside,fit,inside,tag,boundaryExact inside]
      · simp [validDest,tag]
    · simp [validDest,Nat.le_of_not_lt inside,inside]
  · simp [validDest,Nat.le_of_not_lt fit,fit]

theorem packedJump (code : List UInt8) (dest : Nat) :
    validDest code (packed code) dest = true ↔
      dest < 2^64 ∧ dest < code.length ∧ getOp code dest = 91 ∧ Boundary code 0 dest := by
  rw [(filled code).2.2,destination]

theorem packedBranch (code : List UInt8) (pc dest : Nat) (jump : Bool) :
    branch code (packed code) pc dest jump = branch code (isInstruction code) pc dest jump := by
  rw [(filled code).2.2]

theorem noPayload (path : Boundary code 0 pc) (later : pc < dest)
    (payload : dest < advance code pc) :
    validDest code (isInstruction code) dest = false := by
  have no : ¬Boundary code 0 dest := fun other =>
    (Nat.not_le_of_gt payload) (separated path other later)
  cases eq : validDest code (isInstruction code) dest with
  | false => rfl
  | true => exact False.elim (no ((destination _ _).mp eq).2.2.2)

-- The JUMP handler stores destination-1 in a uint64. The loop then
-- increments it, including the wrap from the maximum word at index 0.
theorem jumpBack (dest : Nat) (fits : dest < 2^64) :
    ((if dest = 0 then 2^64-1 else dest-1) + 1) % 2^64 = dest := by
  by_cases z : dest = 0
  · subst dest
    decide
  · rw [if_neg z,show dest-1+1 = dest by omega,Nat.mod_eq_of_lt fits]

theorem jumpTaken (code : List UInt8) (pc dest : Nat) :
    branch code (isInstruction code) pc dest true =
      if validDest code (isInstruction code) dest then some dest else none := by
  cases ok : validDest code (isInstruction code) dest with
  | true => simp [branch,ok,jumpBack _ ((destination _ _).mp ok).1]
  | false => simp [branch,ok]

theorem notTaken (code : List UInt8) (pc dest : Nat) (fits : pc+1 < 2^64) :
    branch code (isInstruction code) pc dest false = some (pc+1) := by
  simp [branch,Nat.mod_eq_of_lt fits]

def widthOf : Handler → Nat
  | .push n => n
  | _ => 0

theorem handlerWidth {r : Row} (ok : Verified r) : widthOf r.handler = width r.code := by
  have shape := ok.kind
  cases kind : r.handler <;>
    simp only [layout,kind,decide_eq_true_eq] at shape <;>
    simp only [widthOf,width] <;> split <;> simp_all <;> omega

def nextPC (r : Row) (code : List UInt8) (pc : Nat) (stack : Data) : Option Nat :=
  let pos := stack[stack.length-1]?.getD 0
  match r.handler with
  | .jump => branch code (packed code) pc pos true
  | .jumpi => branch code (packed code) pc pos (decide (stack[stack.length-2]?.getD 0 ≠ 0))
  | .halt | .invalid | .revert => none
  | other => some ((pc+widthOf other+1) % 2^64)

theorem takenOnly (pc : Nat) (dest out : Nat)
    (ok : branch code (isInstruction code) pc dest true = some out) :
    out = dest ∧ dest < code.length ∧ getOp code dest = 91 ∧ Boundary code 0 dest := by
  rw [jumpTaken] at ok
  split at ok
  next valid =>
    exact ⟨(Option.some.inj ok).symm,((destination _ _).mp valid).2⟩
  · contradiction

theorem stepKind {r : Row} (row : Verified r) (same : r.code = getOp code pc)
    (inside : pc < code.length) (size : code.length+32 < 2^63) (stack : Data) {out : Nat}
    (step : nextPC r code pc stack = some out) :
    out = advance code pc ∨
      (out < code.length ∧ getOp code out = 91 ∧ Boundary code 0 out) := by
  have move := (handlerWidth row).trans (congrArg width same)
  have fit := (signedRoom code pc inside size).2
  have linear {handler : Handler} (w : widthOf handler = width (getOp code pc))
      (ok : some ((pc+widthOf handler+1) % 2^64) = some out) : out = advance code pc := by
    have sum : pc+widthOf handler+1 = advance code pc := by unfold advance; omega
    rw [sum,fit] at ok
    exact (Option.some.inj ok).symm
  have taken {d : Nat} (ok : branch code (isInstruction code) pc d true = some out) :
      out < code.length ∧ getOp code out = 91 ∧ Boundary code 0 out := by
    obtain ⟨rfl,result⟩ := takenOnly _ _ _ ok
    exact result
  cases kind : r.handler <;> rw [kind] at move <;> simp only [nextPC,kind,packedBranch] at step <;>
    try contradiction
  all_goals try exact .inl (linear move step)
  · exact .inr (taken step)
  · cases cond : decide (stack[stack.length-2]?.getD 0 ≠ 0) with
    | false =>
      rw [cond,notTaken _ _ _ (by omega)] at step
      left
      simp only [widthOf] at move
      have eq := Option.some.inj step
      unfold advance
      omega
    | true => rw [cond] at step; exact .inr (taken step)

theorem aligned {r : Row} (lookup : table[getOp code pc]? = some r)
    (inside : pc < code.length) (size : code.length+32 < 2^63)
    (path : Boundary code 0 pc) (stack : Data) {out : Nat}
    (step : nextPC r code pc stack = some out) :
    Boundary code 0 out ∧ out ≤ code.length+32 ∧ (code.length ≤ out → getOp code out = 0) := by
  obtain ⟨same,ok⟩ := selected lookup
  refine ⟨?_,?_,outsideStop _ _⟩
  · rcases stepKind ok same inside size stack step with rfl | jump
    · exact appendBoundary path (.step inside (.here _))
    · exact jump.2.2
  · have progress := progresses code pc
    rcases stepKind ok same inside size stack step with rfl | jump <;> omega

end Ghost.VMStack

#print axioms Ghost.VMStack.appendBoundary
#print axioms Ghost.VMStack.separated
#print axioms Ghost.VMStack.destination
#print axioms Ghost.VMStack.packedJump
#print axioms Ghost.VMStack.packedBranch
#print axioms Ghost.VMStack.noPayload
#print axioms Ghost.VMStack.jumpBack
#print axioms Ghost.VMStack.jumpTaken
#print axioms Ghost.VMStack.notTaken
#print axioms Ghost.VMStack.handlerWidth
#print axioms Ghost.VMStack.takenOnly
#print axioms Ghost.VMStack.stepKind
#print axioms Ghost.VMStack.aligned
