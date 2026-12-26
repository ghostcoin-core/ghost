import FlowWorld

namespace Ghost.VMFlow

def opcode (p : Program) (s : Machine) := VMStack.getOp p.code s.vm.pc

def admitted (p : Program) (s : Machine) :=
  VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length = .execute

def branches (p : Program) (s : Machine) :=
  let h := (row (opcode p s)).handler
  h = .jump ∨ (h = .jumpi ∧ VMMemory.back s.vm.stack 1 ≠ 0)

def destination (p : Program) (d : Nat) :=
  d < 2^64 ∧ d < p.code.length ∧ VMStack.getOp p.code d = 91 ∧ VMStack.Boundary p.code 0 d

def badTarget (p : Program) (s : Machine) :=
  branches p s ∧ ¬destination p (VMMemory.back s.vm.stack 0)

variable {p : Program} {s : Machine} {value : Nat}

theorem index (p : Program) (s : Machine) : opcode p s < 256 :=
  VMStack.byteFetched p.code s.vm.pc

theorem resumed (inside : s.vm.pc < p.code.length) (gate : admitted p s) (v : Nat) :
    VMStack.resume p.code {} s.vm v =
      (VMStack.nextPC (row (opcode p s)) p.code s.vm.pc s.vm.stack).map fun pc =>
        ⟨pc,VMStack.execute s.vm.stack (VMStack.word (row (opcode p s)) p.code s.vm v)
          (row (opcode p s)).accesses⟩ := by
  have found := (handler (index p s)).2
  unfold admitted opcode at *
  simp [VMStack.resume,Nat.not_le_of_gt inside,found,gate]

theorem taken (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (branch : branches p s) (v : Nat) :
    let d := VMMemory.back s.vm.stack 0
    let r := row (opcode p s)
    VMStack.resume p.code {} s.vm v =
      if VMStack.validDest p.code (VMStack.isInstruction p.code) d then
        some ⟨d,VMStack.execute s.vm.stack (VMStack.word r p.code s.vm v) r.accesses⟩ else none := by
  rw [resumed inside gate]
  rcases branch with jump | ⟨jump,nonzero⟩
  · simp only [VMStack.nextPC,jump,VMStack.packedBranch,VMStack.jumpTaken,VMMemory.back,Nat.sub_zero]
    split <;> rfl
  · simp only [VMMemory.back,show s.vm.stack.length-1-1 = s.vm.stack.length-2 by omega] at nonzero
    simp only [VMStack.nextPC,jump,decide_eq_true nonzero,
      VMStack.packedBranch,VMStack.jumpTaken,VMMemory.back,Nat.sub_zero]
    split <;> rfl

theorem rejectedJump (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (normal : proceeds (row (opcode p s)).handler) (v : Nat) :
    VMStack.resume p.code {} s.vm v = none ↔ badTarget p s := by
  by_cases branch : branches p s
  · rw [taken inside gate branch]
    rw [badTarget,and_iff_right branch,destination,← VMStack.destination]
    split <;> simp_all
  · simp only [badTarget,branch,false_and,iff_false]
    rw [resumed inside gate]
    unfold branches at branch
    cases h : (row (opcode p s)).handler <;> simp [proceeds,linear,h] at normal branch <;>
      simp [VMStack.nextPC,h]
    simp only [VMMemory.back,show s.vm.stack.length-1-1 = s.vm.stack.length-2 by omega] at branch
    simp [VMStack.branch,branch]

theorem targetExact (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (branch : branches p s) {next : VMStack.State}
    (progress : VMStack.resume p.code {} s.vm value = some next) :
    next.pc = VMMemory.back s.vm.stack 0 ∧ destination p next.pc := by
  rw [taken inside gate branch] at progress
  split at progress
  next ok =>
    cases Option.some.inj progress
    exact ⟨rfl,(VMStack.destination _ _).mp ok⟩
  · contradiction

theorem skipTarget (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (size : p.code.length+32 < 2^63) (op : opcode p s = 87)
    (zero : VMMemory.back s.vm.stack 1 = 0) (v : Nat) :
    VMStack.resume p.code {} s.vm v =
      some ⟨s.vm.pc+1,s.vm.stack.take (s.vm.stack.length-2)⟩ := by
  have kind := jumps.2.2.2.2.1
  have access := jumps.2.2.2.2.2.1
  simp only [VMMemory.back,show s.vm.stack.length-1-1 = s.vm.stack.length-2 by omega] at zero
  rw [resumed inside gate]
  simp [VMStack.nextPC,op,kind,zero,VMStack.packedBranch,
    VMStack.notTaken p.code s.vm.pc _ (show s.vm.pc+1 < 2^64 by omega),
    access,VMStack.execute,VMStack.nodeAccess,List.take_take]
  congr 1 <;> omega

theorem jumpPayload {pos : Nat} (start : VMStack.Boundary p.code 0 pos)
    (later : pos < VMMemory.back s.vm.stack 0)
    (payload : VMMemory.back s.vm.stack 0 < VMStack.advance p.code pos)
    (inside : s.vm.pc < p.code.length) (gate : admitted p s)
    (branch : branches p s) (v : Nat) :
    VMStack.resume p.code {} s.vm v = none := by
  rw [taken inside gate branch]
  simp [VMStack.noPayload start later payload]

-- List the operands with the top first. The VM stores the reversed
-- operand segment above the unchanged lower part of the stack.
def accesses (n : Nat) : List VMStack.Access :=
  if n = 0 then [.push] else List.replicate (n-1) .pop ++ [.peek]

theorem popOne (tail : List Nat) (x v : Nat) :
    VMStack.nodeAccess (tail ++ [x]) v .pop = tail := by
  simp [VMStack.nodeAccess]

theorem peekOne (tail : List Nat) (x v : Nat) :
    VMStack.nodeAccess (tail ++ [x]) v .peek = tail ++ [v] := by
  simp [VMStack.nodeAccess,List.set_append_right]

theorem replaceArgs (args tail : List Nat) (v : Nat) :
    VMStack.execute (tail ++ args.reverse) v (accesses args.length) = tail ++ [v] := by
  induction args with
  | nil => simp [VMStack.execute,accesses,VMStack.nodeAccess]
  | cons x xs ih =>
    rw [List.reverse_cons,← List.append_assoc]
    cases xs with
    | nil =>
      rw [List.reverse_nil,List.append_nil]
      exact peekOne tail x v
    | cons y ys =>
      have next : accesses (x::y::ys).length = .pop :: accesses (y::ys).length := by
        simp [accesses,List.replicate_succ]
      rw [next,VMStack.execute,List.foldl_cons,popOne]
      exact ih

theorem argument (args tail : List Nat) {i : Nat} (hit : i < args.length) :
    VMMemory.back (tail ++ args.reverse) i = args[i] := by
  simp only [VMMemory.back,List.length_append,List.length_reverse]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)]
  simp only [Option.getD_some,List.getElem_reverse]
  congr 1
  omega

def fixedEnd (s : Machine) (fee : Nat) (tail : List Nat) (v : Nat) :=
  if s.gas < fee then endFrame s .noGas
  else Step.next {s with gas := s.gas-fee, vm := ⟨s.vm.pc+1,tail++[v]⟩}

theorem fixedStep {n count fee : Nat} {op : Flat} (rule : fixedRow n count fee op)
    (stateless : op ≠ .tstore) (inside : s.vm.pc < p.code.length) (width : s.vm.pc+1 < 2^64)
    (found : opcode p s = n) (args tail : List Nat) (arity : args.length = count)
    (shape : s.vm.stack = tail ++ args.reverse) (room : tail.length < 1024) :
    step p s = fixedEnd s fee tail (flatWord p s (s.gas-fee) op) := by
  obtain ⟨decoded,inRange,code,notPC,next,declared,actions⟩ := rule
  have legal := plainCost inRange decoded
  have noJump : op ≠ .jump := fun h => by
    have impossible := legal.2.2.1.mpr h
    rw [next] at impossible
    contradiction
  have noJumpi : op ≠ .jumpi := fun h => by
    have impossible := legal.2.2.2.1.mpr h
    rw [next] at impossible
    contradiction
  have clear : interrupted p s op = false := by simp [interrupted,noJump,noJumpi]
  have gate : admitted p s := by
    rw [admitted,found]
    simp only [VMStack.nodeGate,VMStack.blocked,Bool.false_and,Bool.false_eq_true,↓reduceIte,
      declared,VMStack.maximum,VMStack.limit,shape,List.length_append,List.length_reverse,arity]
    split
    · omega
    split
    · omega
    rfl
  have selected : step p s = ordinary p s op fee := by
    have equal : VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length = .execute := gate
    simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,equal]
    rw [found,decoded]
    rfl
  rw [selected,ordinary,VMMemory.useGas,fixedEnd]
  by_cases short : s.gas < fee
  · simp only [if_pos short]
  · simp only [if_neg short]
    have advancePC : VMStack.nextPC (row n) p.code s.vm.pc s.vm.stack = some (s.vm.pc+1) := by
      simp [VMStack.nextPC,next,VMStack.widthOf,Nat.mod_eq_of_lt width]
    let v := flatWord p s (s.gas-fee) op
    have fresh : VMStack.word (row n) p.code s.vm v = v := by
      simp [VMStack.word,next,code,notPC]
    have progress : VMStack.resume p.code {} s.vm v =
        some ⟨s.vm.pc+1,tail++[v]⟩ := by
      rw [resumed inside gate,found,advancePC,fresh,actions,shape,← arity]
      exact congrArg (fun d => some (VMStack.State.mk (s.vm.pc+1) d)) (replaceArgs args tail v)
    unfold v at progress
    simp only [clear,Bool.false_eq_true,↓reduceIte,advance,flatWorld,if_neg stateless,progress]

theorem readOperand (args tail : List Nat) (shape : s.vm.stack = tail ++ args.reverse)
    {i : Nat} (hit : i < args.length) : VMMemory.back s.vm.stack i = args[i]?.getD 0 := by
  rw [shape,argument args tail hit,List.getElem?_eq_getElem hit]
  rfl

theorem scalarStep (op : Scalar) (inside : s.vm.pc < p.code.length) (width : s.vm.pc+1 < 2^64)
    (found : opcode p s = op.code) (args tail : List Nat) (arity : args.length = op.arity)
    (shape : s.vm.stack = tail ++ args.reverse) (room : tail.length < 1024) :
    step p s = fixedEnd s op.gas tail
      (scalarWord op (args[0]?.getD 0) (args[1]?.getD 0) (args[2]?.getD 0)) := by
  rw [fixedStep (scalarRows op) (by simp) inside width found args tail arity shape room]
  have two : 2 ≤ args.length := by rw [arity]; cases op <;> decide
  rw [flatWord,readOperand args tail shape (show 0 < args.length by omega),
    readOperand args tail shape (show 1 < args.length by omega)]
  by_cases third : 2 < args.length
  · simp only [readOperand args tail shape third]
  cases op <;> simp [Scalar.arity] at arity <;> first | rfl | omega

theorem sourceStep (field : Source) (inside : s.vm.pc < p.code.length) (width : s.vm.pc+1 < 2^64)
    (found : opcode p s = field.code) (args tail : List Nat) (arity : args.length = field.arity)
    (shape : s.vm.stack = tail ++ args.reverse) (room : tail.length < 1024) :
    step p s = fixedEnd s field.gas tail (sourceAt p s (args[0]?.getD 0) field) := by
  rw [fixedStep (sourceRows field) (by simp) inside width found args tail arity shape room]
  by_cases first : 0 < args.length
  · simp only [flatWord,readOperand args tail shape first]
  cases field <;> simp [Source.arity] at arity <;> first | rfl | omega

-- The block context supplies previous header values, nearest parent first.
-- No hash computation or chain lookup is part of these arithmetic claims.
theorem requestedRange {height : Nat} (small : height < 2^64) (index : Nat) :
    requested height index ↔ index < height ∧ height-index ≤ 256 := by
  rw [requested]
  split <;> simp only [decide_eq_true_eq] <;> omega

theorem previousWindow (c : Context) (index : Nat) :
    previous c index =
      (if index < VMMemory.low c.number ∧ VMMemory.low c.number-index ≤ 256
       then c.history[VMMemory.low c.number-index-1]?.getD 0 else 0) := by
  simp only [previous,requestedRange (VMMemory.lowBound c.number)]

theorem previousIndex (c : Context) {index : Nat} (read : previous c index ≠ 0) :
    index < VMMemory.low c.number ∧ VMMemory.low c.number - index - 1 < 256 ∧
    VMMemory.low c.number - index - 1 < c.history.length := by
  rw [previousWindow] at read
  split at read
  next inside =>
    by_cases enough : VMMemory.low c.number - index - 1 < c.history.length
    · exact ⟨inside.1,by omega,enough⟩
    rw [List.getElem?_eq_none (by omega)] at read
    contradiction
  · contradiction

theorem previousParent {c : Context} {parent : Nat} {tail : List Nat}
    (positive : 0 < c.number) (small : c.number < 2^64) (history : c.history = parent::tail) :
    previous c (c.number-1) = parent := by
  rw [previousWindow,VMMemory.lowSmall small,if_pos (by omega),history,
    show c.number - (c.number-1) - 1 = 0 by omega]
  rfl

theorem windowEdges :
    requested 256 0 = true ∧ requested 257 0 = false ∧ requested 257 1 = true ∧
    requested 257 257 = false ∧ requested 257 (2^64 + 1) = false := by decide

theorem queryStep (q : Query) (inside : s.vm.pc < p.code.length) (width : s.vm.pc+1 < 2^64)
    (found : opcode p s = q.code) (tail : List Nat) (x : Nat)
    (shape : s.vm.stack = tail ++ [x]) (room : tail.length < 1024) :
    let addr := lowAddress x
    let fee := addressPrice s.world addr
    step p s = if s.gas < fee then endFrame s .noGas else
      .next {s with
        gas := s.gas-fee, vm := ⟨s.vm.pc+1,tail++[queryValue p addr q]⟩,
        world := mark s.world addr} := by
  obtain ⟨decoded,next,actions,declared,code,notPC⟩ := accountRow q
  have gate : admitted p s := by
    rw [admitted,found]
    simp only [VMStack.nodeGate,VMStack.blocked,Bool.false_and,Bool.false_eq_true,↓reduceIte,
      declared,VMStack.maximum,VMStack.limit,shape,List.length_append,List.length_cons,List.length_nil]
    split
    · omega
    split
    · omega
    rfl
  have selected : step p s = inspectAccount p s q := by
    have equal : VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length = .execute := gate
    simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,equal]
    rw [found,decoded]
    rfl
  have top : owner s = lowAddress x := by
    rw [owner,readOperand [x] tail (by simpa using shape) (by simp : 0 < [x].length)]
    rfl
  have advancePC : VMStack.nextPC (row q.code) p.code s.vm.pc s.vm.stack = some (s.vm.pc+1) := by
    simp [VMStack.nextPC,next,VMStack.widthOf,Nat.mod_eq_of_lt width]
  let v := queryValue p (lowAddress x) q
  have fresh : VMStack.word (row q.code) p.code s.vm v = v := by
    simp [VMStack.word,next,code,notPC]
  have progress : VMStack.resume p.code {} s.vm v = some ⟨s.vm.pc+1,tail++[v]⟩ := by
    rw [resumed inside gate,found,advancePC,fresh,actions,shape]
    simp [VMStack.execute,peekOne]
  unfold v at progress
  simp only [selected,inspectAccount,top,VMMemory.useGas]
  by_cases short : s.gas < addressPrice s.world (lowAddress x)
  · simp only [if_pos short]
  · simp only [if_neg short,advance,progress]

theorem twoInputs {n : Nat} (inside : s.vm.pc < p.code.length) (width : s.vm.pc+1 < 2^64)
    (found : opcode p s = n) (tail : List Nat) (x y : Nat)
    (shape : s.vm.stack = tail ++ [y,x]) (room : tail.length+2 ≤ 1024)
    (next : (row n).handler = .next) (actions : (row n).accesses = [.pop,.peek])
    (declared : (row n).declared = ⟨2,1⟩) (notPC : (row n).code ≠ 88) :
    step p s = execute p s (decode n) ∧ VMMemory.back s.vm.stack 0 = x ∧
    VMMemory.back s.vm.stack 1 = y ∧
    ∀ v, VMStack.resume p.code {} s.vm v = some ⟨s.vm.pc+1,tail++[v]⟩ := by
  have gate : admitted p s := by
    rw [admitted,found]
    simp only [VMStack.nodeGate,VMStack.blocked,Bool.false_and,Bool.false_eq_true,↓reduceIte,
      declared,VMStack.maximum,VMStack.limit,shape,List.length_append,List.length_cons,List.length_nil]
    split
    · omega
    split
    · omega
    rfl
  have operands : s.vm.stack = tail ++ [x,y].reverse := by simpa using shape
  refine ⟨?_,readOperand [x,y] tail operands (i := 0) (by simp),
    readOperand [x,y] tail operands (i := 1) (by simp),?_⟩
  · have equal : VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length = .execute := gate
    simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,equal]
    rw [found]
  intro v
  have nextPC : VMStack.nextPC (row n) p.code s.vm.pc s.vm.stack = some (s.vm.pc+1) := by
    simp [VMStack.nextPC,next,VMStack.widthOf,Nat.mod_eq_of_lt width]
  have word : VMStack.word (row n) p.code s.vm v = v := by
    simp [VMStack.word,next,notPC]
  rw [resumed inside gate,found,nextPC,word,actions,operands]
  exact congrArg (fun d => some (VMStack.State.mk (s.vm.pc+1) d)) (replaceArgs [x,y] tail v)

theorem exponentStep (inside : s.vm.pc < p.code.length) (width : s.vm.pc+1 < 2^64)
    (found : opcode p s = 10) (tail : List Nat) (base ex : Nat)
    (shape : s.vm.stack = tail ++ [ex,base]) (room : tail.length+2 ≤ 1024) :
    step p s = fixedEnd s (expPrice ex) tail (base^(ex%modulus)%modulus) := by
  obtain ⟨decoded,next,actions,declared,code,_⟩ := exponentRow
  obtain ⟨select,top,second,resume⟩ := twoInputs inside width found tail base ex shape room
    next actions declared (by rw [code]; decide)
  simp only [select,decoded,execute,exponentiate,top,second,VMMemory.useGas,fixedEnd]
  by_cases short : s.gas < expPrice ex
  · simp only [if_pos short]
  · simp only [if_neg short,advance,resume,(exponentWord base ex).1]

theorem digestStep (inside : s.vm.pc < p.code.length) (width : s.vm.pc+1 < 2^64)
    (found : opcode p s = 32) (tail : List Nat) (offset size : Nat)
    (shape : s.vm.stack = tail ++ [size,offset]) (room : tail.length+2 ≤ 1024)
    (ready : VMMemory.Ready s.mem) (small : s.gas < VMMemory.modulus)
    (backing : s.bytes.length = s.mem.bytes)
    (entered : (VMMemory.charge (memoryOp .digest) (VMMemory.back s.vm.stack)
      (accessContext s) s.mem s.gas).status = .enter) :
    let out := VMMemory.charge (memoryOp .digest) (VMMemory.back s.vm.stack) (accessContext s) s.mem s.gas
    let bytes := VMMemory.resizeData s.bytes out.mem.bytes
    let input := (bytes.drop offset).take size
    input.length = size ∧
    step p s = .next {s with
      vm := ⟨s.vm.pc+1,tail++[digestWord p input]⟩, gas := out.gas, mem := out.mem, bytes
      world := {s.world with requests := s.world.requests ++ [input]}} := by
  obtain ⟨decoded,next,actions,declared,code,_⟩ := digestRow
  obtain ⟨select,top,second,resume⟩ := twoInputs inside width found tail offset size shape room
    next actions declared (by rw [code]; decide)
  obtain ⟨_,_,backed,_⟩ := expansion (op := .digest) ready small backing entered
  obtain ⟨input,len,_,_,after⟩ := digestExact (p := p) backed s.world
  rw [top,second] at input len after
  refine ⟨len,?_⟩
  simp only [select,decoded,execute,memory,entered]
  simp [terminal,advance,resume,writeMem,after,input]

theorem ordinaryUnchanged (none : p.cancelAt = .none) (s : Machine) (op : Flat) (fee : Nat) :
    ordinary p s op fee = match VMMemory.useGas s.gas fee with
      | Option.none => endFrame s .noGas
      | some left => advance p {s with gas := left, world := flatWorld s op} (flatWord p s left op) := by
  simp [ordinary,interrupted,flagged,none]
  cases VMMemory.useGas s.gas fee <;> rfl

theorem sameFlag (p : Program) (s : Machine) {a b : Option Nat}
    (same : flagged a s.gas = flagged b s.gas) :
    step {p with cancelAt := a} s = step {p with cancelAt := b} s := by
  have agree (i : Instruction) :
      execute {p with cancelAt := a} s i = execute {p with cancelAt := b} s i := by
    cases i with
    | plain op fee =>
      simp only [execute,ordinary,interrupted,same]
      rfl
    | _ => rfl
  simp only [step,agree]

def isJump (op : Nat) := op = 86 ∨ op = 87

def jumpPrice (op : Nat) := if op = 86 then 8 else 10

theorem interruptedJump (gate : admitted p s) (branch : isJump (opcode p s))
    (signal : flagged p.cancelAt s.gas) :
    let cost := jumpPrice (opcode p s)
    step p s = if s.gas < cost then endFrame s .noGas
      else endFrame {s with gas := s.gas-cost} .stop := by
  have equal : VMStack.nodeGate (row (opcode p s)) {} s.vm.stack.length = .execute := gate
  simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,equal]
  rcases branch with tag|tag
  · rw [tag,jumps.1]
    by_cases short : s.gas < 8 <;> simp [jumpPrice,execute,ordinary,VMMemory.useGas,short,interrupted,signal]
  · rw [tag,jumps.2.2.2.1]
    by_cases short : s.gas < 10 <;> simp [jumpPrice,execute,ordinary,VMMemory.useGas,short,interrupted,signal]

theorem noJumpAfter {t : Machine} (moved : step p s = .next t)
    (signal : flagged p.cancelAt s.gas) : ¬isJump (opcode p s) := by
  intro branch
  have gate : admitted p s := by
    unfold admitted opcode
    simp only [step] at moved
    split at moved <;> first | contradiction | assumption
  rw [interruptedJump gate branch signal] at moved
  split at moved <;> contradiction

theorem releaseQuote (p : Program) (s : Machine) :
    releasePrice p s =
      5000 + ((if owner s ∈ s.world.addresses then 0 else 2600) +
        (if (visible p (owner s)).empty p.context.emptyCode ∧ p.context.balance+p.value ≠ 0
          then 25000 else 0)) ∧
    5000 ≤ releasePrice p s ∧ releasePrice p s ≤ 32600 := by
  simp only [releasePrice,releaseBase,releaseCreate,coldPrice]
  split <;> split <;> decide

theorem releaseDebit (p : Program) (s : Machine) (funded : releaseBase ≤ s.gas) :
    VMMemory.useGas s.gas (releasePrice p s) =
      VMMemory.useGas (s.gas-releaseBase) (releasePrice p s-releaseBase) := by
  have floor : releaseBase ≤ releasePrice p s := (releaseQuote p s).2.1
  generalize releasePrice p s = price at *
  generalize releaseBase = firstFee at *
  unfold VMMemory.useGas
  by_cases short : s.gas < price
  · rw [if_pos short,if_pos (by omega)]
  · rw [if_neg short,if_neg (by omega)]
    exact congrArg some (by omega)

theorem releaseDispatch (found : opcode p s = 255) (depth : s.vm.stack.length ≤ 1024) :
    step p s =
      if s.vm.stack.length = 0 then endFrame s .underflow
      else releaseFunds p s := by
  simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,found]
  rw [releaseRow.1]
  by_cases empty : s.vm.stack.length = 0
  · rw [if_pos empty,empty]; rfl
  · have admitted : VMStack.nodeGate (row 255) {} s.vm.stack.length = .execute := by
      simp only [VMStack.nodeGate,VMStack.blocked,Bool.false_and,Bool.false_eq_true,↓reduceIte,
        VMStack.maximum,VMStack.limit,releaseRow.2.2.1]
      rw [if_neg (by omega),if_neg (by omega)]
    rw [if_neg empty,admitted]
    rfl

theorem releaseExact (found : opcode p s = 255) (has : 0 < s.vm.stack.length)
    (depth : s.vm.stack.length ≤ 1024) (funded : releasePrice p s ≤ s.gas) :
    let b := owner s
    step p s = endFrame {s with gas := s.gas-releasePrice p s, world := mark s.world b}
      (if blockedRelease p b then .policy else .released b) := by
  have base : releaseBase ≤ s.gas := Nat.le_trans (releaseQuote p s).2.1 funded
  rw [releaseDispatch found depth,if_neg (Nat.ne_of_gt has)]
  simp only [releaseFunds,VMMemory.useGas,if_neg (Nat.not_lt.mpr base),if_neg (Nat.not_lt.mpr funded)]
  split <;> rfl

theorem zeroRelease (p : Program) (s : Machine) (zero : p.context.balance+p.value = 0) :
    blockedRelease p (owner s) = false ∧
    releasePrice p s = if owner s ∈ s.world.addresses then 5000 else 7600 := by
  simp [blockedRelease,zero,(releaseQuote p s).1]
  split <;> decide

theorem invokeDispatch (k : VMCalls.Kind) (inside : s.vm.pc < p.code.length)
    (width : s.vm.pc + 1 < 2^64) (found : opcode p s = VMCalls.opcode k)
    (gate : admitted p s) (charged : (VMCalls.debit (callSite p s k)).status = .enter) :
    let site := callSite p s k
    let flag := (reply p s site).flag
    step p s = .next {resumedFrame p s site with
      vm := ⟨s.vm.pc+1,s.vm.stack.take (s.vm.stack.length-VMCalls.arity k) ++ [flag]⟩} := by
  have selected : step p s = invoke p s k := by
    unfold admitted at gate
    simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,gate]
    rw [found,(invokeRow k).1]
    rfl
  have checked : VMStack.nodeGate (VMCalls.stackRow k) {} s.vm.stack.length = .execute := by
    rw [← (invokeRow k).2.1,← found]
    exact gate
  have next := VMCalls.nextStep inside found checked (reply p s (callSite p s k)).flag
  rw [Nat.mod_eq_of_lt width] at next
  simp only [selected,invoke,charged,advance,resumedFrame,next]

end Ghost.VMFlow

#print axioms Ghost.VMFlow.index
#print axioms Ghost.VMFlow.resumed
#print axioms Ghost.VMFlow.taken
#print axioms Ghost.VMFlow.rejectedJump
#print axioms Ghost.VMFlow.targetExact
#print axioms Ghost.VMFlow.skipTarget
#print axioms Ghost.VMFlow.jumpPayload
#print axioms Ghost.VMFlow.popOne
#print axioms Ghost.VMFlow.peekOne
#print axioms Ghost.VMFlow.replaceArgs
#print axioms Ghost.VMFlow.argument
#print axioms Ghost.VMFlow.fixedStep
#print axioms Ghost.VMFlow.readOperand
#print axioms Ghost.VMFlow.scalarStep
#print axioms Ghost.VMFlow.sourceStep
#print axioms Ghost.VMFlow.requestedRange
#print axioms Ghost.VMFlow.previousWindow
#print axioms Ghost.VMFlow.previousIndex
#print axioms Ghost.VMFlow.previousParent
#print axioms Ghost.VMFlow.windowEdges
#print axioms Ghost.VMFlow.queryStep
#print axioms Ghost.VMFlow.twoInputs
#print axioms Ghost.VMFlow.exponentStep
#print axioms Ghost.VMFlow.digestStep
#print axioms Ghost.VMFlow.ordinaryUnchanged
#print axioms Ghost.VMFlow.sameFlag
#print axioms Ghost.VMFlow.interruptedJump
#print axioms Ghost.VMFlow.noJumpAfter
#print axioms Ghost.VMFlow.releaseQuote
#print axioms Ghost.VMFlow.releaseDebit
#print axioms Ghost.VMFlow.releaseDispatch
#print axioms Ghost.VMFlow.releaseExact
#print axioms Ghost.VMFlow.zeroRelease
#print axioms Ghost.VMFlow.invokeDispatch
