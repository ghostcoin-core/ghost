import VMPush

namespace Ghost.VMStack

def maskCheck : Bool :=
  [1,2,3,4,5,6,7,8,16].all (fun n => (List.range 8).all (fun off =>
    decide (bitGroup n off = (2^n-1)*2^off)))

theorem maskValues : maskCheck = true := by decide

theorem masksExact (n off : Nat) (count : n ∈ [1,2,3,4,5,6,7,8,16]) (offset : off < 8) :
    bitGroup n off = (2^n-1)*2^off := by
  have ok := List.all_eq_true.mp maskValues n count
  exact of_decide_eq_true (List.all_eq_true.mp ok off (List.mem_range.mpr offset))

theorem supported (n k : Nat) (member : k ∈ groups n) : k ∈ [1,2,3,4,5,6,7,8,16] := by
  unfold groups at member
  simp only [List.mem_append,List.mem_replicate] at member
  rcases member with (h|h)|h
  · simp [h.2]
  · simp [h.2]
  · split at h
    · contradiction
    · simp at h ⊢
      omega

theorem groupWidth (n : Nat) : (groups n).sum = n := by
  unfold groups
  split <;> simp <;> omega

theorem continuous (target start : Nat) (ns : List Nat) :
    marked target start ns = true ↔ start ≤ target ∧ target < start + ns.sum := by
  induction ns generalizing start with
  | nil => simp [marked]
  | cons n ns ih =>
    simp only [marked,Bool.or_eq_true,decide_eq_true_eq,ih,List.sum_cons]
    omega

theorem span (code : List UInt8) (pc target : Nat) :
    marked target (pc+1) (groups (width (getOp code pc))) = true ↔
      pc < target ∧ target < advance code pc := by
  rw [continuous,groupWidth]
  rfl

theorem skipRange (op : Nat) : width op ≤ 32 := by
  unfold width
  split <;> simp_all <;> omega

theorem progresses (code : List UInt8) (pc : Nat) :
    pc < advance code pc ∧ advance code pc ≤ pc+33 := by
  have bound := skipRange (getOp code pc)
  unfold advance
  omega

theorem allocation (code : List UInt8) (pc : Nat) (inside : pc < code.length) :
    (advance code pc - 1) / 8 < code.length/8 + 1 + 4 := by
  have room := progresses code pc
  omega

theorem signedRoom (code : List UInt8) (pc : Nat) (inside : pc < code.length)
    (size : code.length + 32 < 2^63) :
    advance code pc < 2^63 ∧ (advance code pc) % 2^64 = advance code pc := by
  have room := progresses code pc
  exact ⟨by omega,Nat.mod_eq_of_lt (by omega)⟩

theorem nothingBehind (code : List UInt8) (target fuel pc : Nat) (behind : target ≤ pc) :
    nodeBitmap code target fuel pc = false := by
  induction fuel generalizing pc with
  | zero => rfl
  | succ fuel ih =>
    simp only [nodeBitmap]
    split
    · rfl
    · have early := (progresses code pc).1
      rw [ih _ (by omega)]
      have no := (not_congr (span code pc target)).mpr (by omega)
      simp [show marked target (pc+1) (groups (width (getOp code pc))) = false by simpa using no]

-- A declarative sequential decoding. A PUSH payload does not get
-- another instruction start before its full declared width.
inductive Boundary (code : List UInt8) : Nat → Nat → Prop
  | here (pc : Nat) : Boundary code pc pc
  | step {pc target : Nat} (inside : pc < code.length)
      (next : Boundary code (advance code pc) target) : Boundary code pc target

variable {code : List UInt8} {pc target : Nat}

theorem forward (b : Boundary code pc target) : pc ≤ target := by
  induction b with
  | here => exact Nat.le_refl _
  | @step pc _ _ _ ih => exact Nat.le_trans (Nat.le_of_lt (progresses _ pc).1) ih

theorem pastImmediate (later : pc < target) :
    Boundary code pc target ↔ pc < code.length ∧ Boundary code (advance code pc) target := by
  constructor
  · intro h
    cases h with
    | here => omega
    | step inside next => exact ⟨inside,next⟩
  · exact fun h => .step h.1 h.2

theorem scanExact (fuel : Nat) (enough : code.length ≤ pc + fuel)
    (lower : pc ≤ target) (inside : target < code.length) :
    nodeBitmap code target fuel pc = false ↔ Boundary code pc target := by
  induction fuel generalizing pc with
  | zero => omega
  | succ fuel ih =>
    by_cases same : pc = target
    · subst pc
      rw [nothingBehind _ _ _ _ (Nat.le_refl _)]
      exact ⟨fun _ => .here _,fun _ => rfl⟩
    have next := (progresses code pc).1
    have later : pc < target := by omega
    have low : pc < code.length := by omega
    rw [pastImmediate later,nodeBitmap,if_neg (by omega : ¬pc ≥ code.length)]
    by_cases data : target < advance code pc
    · have markedHere := (span code pc target).mpr ⟨later,data⟩
      have no : ¬Boundary code (advance code pc) target := fun h => by
        have forwardToTarget := forward h
        omega
      simp [markedHere,no]
    · have no := (not_congr (span code pc target)).mpr (by omega)
      have clear : marked target (pc+1) (groups (width (getOp code pc))) = false :=
        by simpa using no
      simp only [clear,Bool.false_or,low,true_and]
      exact ih (by omega) (by omega)

theorem boundaryExact (inside : target < code.length) :
    isInstruction code target = true ↔ Boundary code 0 target := by
  simp only [isInstruction,Bool.not_eq_true']
  exact scanExact _ (by omega) (Nat.zero_le _) inside

end Ghost.VMStack

#print axioms Ghost.VMStack.maskValues
#print axioms Ghost.VMStack.masksExact
#print axioms Ghost.VMStack.supported
#print axioms Ghost.VMStack.groupWidth
#print axioms Ghost.VMStack.continuous
#print axioms Ghost.VMStack.span
#print axioms Ghost.VMStack.skipRange
#print axioms Ghost.VMStack.progresses
#print axioms Ghost.VMStack.allocation
#print axioms Ghost.VMStack.signedRoom
#print axioms Ghost.VMStack.nothingBehind
#print axioms Ghost.VMStack.forward
#print axioms Ghost.VMStack.pastImmediate
#print axioms Ghost.VMStack.scanExact
#print axioms Ghost.VMStack.boundaryExact
