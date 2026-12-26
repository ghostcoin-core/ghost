import FlowProfile

namespace Ghost.VMFlow

open Ghost.VMCalls (Within readIn readRegion copyOut writeRegion)
open Ghost.VMMemory (Args low)

theorem paddedSize (xs : List UInt8) (i n : Nat) :
    (padded xs i n).length = n ∧
    (padded xs i n).take ((xs.drop i).take n).length = (xs.drop i).take n := by
  constructor
  · simp [padded]
    omega
  · simp [padded]

theorem encodeSize (n x : Nat) : (encode n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [encode,ih]

theorem bigEndian {n x : Nat} (fits : x < 256^n) :
    VMStack.numeric (encode n x) = x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero] at fits
    exact (show x = 0 by omega).symm
  | succ n ih =>
    have smaller : x/256 < 256^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
      rwa [Nat.pow_succ] at fits
    have front := ih smaller
    unfold VMStack.numeric at *
    simp only [encode,List.foldl_append,List.foldl_cons,List.foldl_nil,front,
      VMStack.appendByte]
    change (x / 256) * 256 + x % 256 = x
    omega

theorem wordRoundTrip (m : List UInt8) (i x : Nat)
    (room : i+32 ≤ m.length) (word : x < modulus) :
    let changed := copyOut m (encode 32 x) i 32
    VMStack.numeric (readIn changed i 32) = x := by
  have fits : x < 256^32 := word
  have part := VMCalls.copySegments room (encode 32 x)
  have full : (copyOut m (encode 32 x) i 32).length > i := by rw [part.1]; omega
  have copied := part.2.2.1
  rw [encodeSize,Nat.min_self,List.take_of_length_le (Nat.le_of_eq (encodeSize 32 x))] at copied
  simp [readIn,full,copied,bigEndian fits]

def Backed (op : Mem) (a : Args) (data : List UInt8) :=
  ∀ i n, (i,n) ∈ VMMemory.spans a (memoryOp op).shape → Within data i n

theorem writeLength {op : Mem} {data : List UInt8} {a : Args} (p : Program)
    (ok : Backed op a data) (response : List UInt8) : (writeMem p op a data response).length = data.length := by
  cases op with
  | load | digest | ret | revert | log0 | log1 | log2 | log3 | log4 => rfl
  | returnCopy =>
    have fit := ok (a 0) (a 2) (by simp [memoryOp,VMMemory.spans])
    simp only [writeMem,copyReturn]
    split
    · exact (writeRegion fit ((response.drop (a 1)).take (a 2))).1
    · rfl
  | store =>
    have fit := ok (a 0) 32 (by simp [memoryOp,VMMemory.spans])
    exact (writeRegion fit (encode 32 (a 1))).1
  | store8 => simp [writeMem]
  | move =>
    have fit := ok (a 0) (a 2) (by simp [memoryOp,VMMemory.spans])
    exact (writeRegion fit (readIn data (low (a 1)) (low (a 2)))).1
  | extCopy =>
    have fit := ok (a 1) (a 3) (by simp [memoryOp,VMMemory.spans])
    exact (writeRegion fit (externalBytes p a)).1
  | dataCopy =>
    have fit := ok (a 0) (a 2) (by simp [memoryOp,VMMemory.spans])
    exact (writeRegion fit (padded p.data (sourceOffset (a 1)) (low (a 2)))).1
  | codeCopy =>
    have fit := ok (a 0) (a 2) (by simp [memoryOp,VMMemory.spans])
    exact (writeRegion fit (padded p.code (sourceOffset (a 1)) (low (a 2)))).1

theorem sliceResult {op : Mem} {data : List UInt8} {a : Args}
    (ok : Backed op a data) (done : terminal op) :
    let output := readIn data (low (a 0)) (low (a 1))
    output = (data.drop (a 0)).take (a 1) ∧ output.length = a 1 := by
  have span := ok (a 0) (a 1) (by
    cases op <;> simp [terminal,memoryOp,VMMemory.spans] at done ⊢)
  obtain ⟨part,width⟩ := readRegion span
  exact ⟨part,(congrArg List.length part).trans width⟩

theorem expansion {op : Mem} {s : Machine} {c : VMMemory.Context}
    (ready : VMMemory.Ready s.mem) (width : s.gas < VMMemory.modulus) (backing : s.bytes.length = s.mem.bytes)
    (enter : (VMMemory.charge (memoryOp op) (VMMemory.back s.vm.stack) c s.mem s.gas).status = .enter) :
    let a := VMMemory.back s.vm.stack
    let charge := VMMemory.charge (memoryOp op) a c s.mem s.gas
    let data := VMMemory.resizeData s.bytes charge.mem.bytes
    VMMemory.Ready charge.mem ∧ data.length = charge.mem.bytes ∧ Backed op a data ∧
      charge.gas + VMMemory.surcharge (memoryOp op) a c ≤ s.gas := by
  let a := VMMemory.back s.vm.stack
  let out := VMMemory.charge (memoryOp op) a c s.mem s.gas
  let data := VMMemory.resizeData s.bytes out.mem.bytes
  have included := (dynamicCost op).1
  obtain ⟨valid,larger,_,cost⟩ := VMMemory.stepReady included ready width enter
  have len : data.length = out.mem.bytes :=
    (VMMemory.resizedData s.bytes out.mem.bytes).2.trans (Nat.max_eq_right (by rw [backing]; exact larger))
  refine ⟨valid,len,?_,?_⟩
  · intro i n member
    have fit := VMMemory.fitted included ready width enter member
    unfold Within
    rw [len]
    exact fit
  · omega

-- The signed interpretation is in [-2^255, 2^255). SDIV truncates
-- toward zero and wraps the exceptional minimum divided by -1. SMOD
-- uses the sign of the dividend and explicitly clears on zero divisor.
def signed (n : Nat) := (bits n).toInt

theorem readBits (b : BitVec 256) : bits b.toNat = b := by
  simp [bits]

theorem signedDiv (x y z : Nat) :
    signed (scalarWord .sdiv x y z) = ((signed x).tdiv (signed y)).bmod (2^256) := by
  rw [scalarWord,signed,readBits,BitVec.toInt_sdiv]
  rfl

theorem signedMod (x y z : Nat) :
    signed (scalarWord .smod x y z) =
      (if y = 0 then 0 else (signed x).tmod (signed y)) := by
  rw [scalarWord]
  split
  · rfl
  rw [signed,readBits,BitVec.toInt_srem]
  rfl

theorem zeroDivisors (x y z : Nat) :
    scalarWord .sdiv x 0 z = 0 ∧ scalarWord .smod x 0 z = 0 ∧
    scalarWord .addmod x y 0 = 0 ∧ scalarWord .mulmod x y 0 = 0 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change ((bits x).sdiv 0#256).toNat = 0
  rw [BitVec.sdiv_zero]
  rfl

theorem signedLimit :
    scalarWord .sdiv (2^255) (modulus-1) 0 = 2^255 ∧
    scalarWord .smod (2^255) (modulus-1) 0 = 0 := by decide +kernel

theorem modularExact (x y : Nat) {z : Nat} (positive : 0 < z) :
    scalarWord .addmod x y z < z ∧ scalarWord .mulmod x y z < z ∧
    scalarWord .addmod x y z + z*((x+y)/z) = x+y ∧
    scalarWord .mulmod x y z + z*((x*y)/z) = x*y := by
  simp only [scalarWord,if_neg (Nat.ne_of_gt positive)]
  exact ⟨Nat.mod_lt _ positive,Nat.mod_lt _ positive,Nat.mod_add_div _ _,Nat.mod_add_div _ _⟩

theorem fullWidth :
    scalarWord .addmod (modulus-1) 1 3 = 1 ∧ ((modulus-1+1)%modulus)%3 = 0 ∧
    scalarWord .mulmod (2^255) 2 3 = 1 ∧ ((2^255*2)%modulus)%3 = 0 := by decide +kernel

theorem comparisons (x y z : Nat) :
    (scalarWord .slt x y z = 1 ↔ signed x < signed y) ∧
    (scalarWord .sgt x y z = 1 ↔ signed y < signed x) ∧
    (scalarWord .slt x y z = 0 ↔ signed y ≤ signed x) ∧
    (scalarWord .sgt x y z = 0 ↔ signed x ≤ signed y) := by
  simp [scalarWord,signed,truth]

theorem signExtended (x y z : Nat) :
    signed (scalarWord .signExtend x y z) =
      (Int.ofNat ((bits y).toNat)).bmod (2^(8*(min x 31+1))) := by
  have width : signWidth x ≤ 256 := by unfold signWidth; omega
  rw [scalarWord,signed,readBits,BitVec.toInt_signExtend_of_le width,BitVec.toInt_setWidth]
  rfl

theorem fullSign {x y : Nat} (full : 31 ≤ x) (word : y < modulus) (z : Nat) :
    scalarWord .signExtend x y z = y := by
  have width : signWidth x = 256 := by unfold signWidth; omega
  rw [scalarWord,width,BitVec.setWidth_eq,BitVec.signExtend_eq]
  exact Nat.mod_eq_of_lt word

theorem signedShift (x y z : Nat) :
    signed (scalarWord .sar x y z) = signed y >>> min x 256 := by
  rw [scalarWord,signed,readBits,BitVec.toInt_sshiftRight]
  rfl

theorem wideShift {x : Nat} (wide : 256 ≤ x) (y z : Nat) :
    scalarWord .sar x y z = if (bits y).msb then modulus - 1 else 0 := by
  rw [scalarWord,Nat.min_eq_right wide]
  cases sign : (bits y).msb with
  | false =>
    rw [BitVec.sshiftRight_eq_of_msb_false sign,BitVec.ushiftRight_eq_zero (by decide)]
    rfl
  | true =>
    rw [BitVec.sshiftRight_eq_of_msb_true sign,BitVec.ushiftRight_eq_zero (by decide)]
    rfl

theorem scalarWidth (op : Scalar) (x y : Nat) {z : Nat} (word : z < modulus) :
    scalarWord op x y z < modulus := by
  cases op with
  | addmod | mulmod =>
    rw [scalarWord]
    split
    · decide
    next nz => exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero nz)) word
  | smod =>
    rw [scalarWord]
    split
    · decide
    exact BitVec.isLt _
  | slt | sgt => rw [scalarWord]; unfold truth; split <;> decide
  | _ => exact BitVec.isLt _

-- A successful memory callback bounds count, so once offset fits the
-- 64-bit conversion, the Go end calculation cannot wrap a 256-bit word.
theorem returnBounds {length count : Nat} (available : length < 2^64) (small : count < 2^64)
    (src : Nat) : returnFits length src count ↔ src + count ≤ length := by
  rw [returnFits,decide_eq_true_eq]
  by_cases fits : src < 2^64
  · have width : src+count < modulus := by unfold modulus; omega
    rw [Nat.mod_eq_of_lt width]
    omega
  omega

theorem emptyReturn {count : Nat} (small : count < 2^64) (src : Nat) :
    returnFits 0 src count ↔ src = 0 ∧ count = 0 := by
  rw [returnBounds (by decide) small]
  omega

theorem copyBounds {mem buf : List UInt8} {dst count : Nat} (target : Within mem dst count)
    (available : buf.length < 2^64) (src : Nat) :
    (copyReturn buf mem dst src count).isSome ↔ src+count ≤ buf.length := by
  have small : count < 2^64 := by unfold Within at target; omega
  simp [copyReturn,returnBounds available small]

theorem copySegments {mem buf out : List UInt8} {dst src count : Nat} (target : Within mem dst count)
    (available : buf.length < 2^64) (done : copyReturn buf mem dst src count = some out) :
    out.length = mem.length ∧ out.take dst = mem.take dst ∧
    (out.drop dst).take count = (buf.drop src).take count ∧
    out.drop (dst+count) = mem.drop (dst+count) := by
  have enough := (copyBounds target available src).mp (Option.isSome_of_eq_some done)
  have len : ((buf.drop src).take count).length = count := by
    rw [List.length_take,List.length_drop]
    omega
  unfold copyReturn at done
  split at done
  · obtain rfl := Option.some.inj done
    have regions := writeRegion target ((buf.drop src).take count)
    simpa only [len,Nat.min_self,List.take_take] using regions
  contradiction

theorem logCost {op : Mem} {n : Nat} (kind : op.topics = some n) (a : Args) (c : VMMemory.Context) (m : VMMemory.Memory) :
    VMMemory.required (memoryOp op) a c m =
      375 + 375*n + 8*a 1 + VMMemory.delta m (VMMemory.need a (.region 0 1)) := by
  have selected := (logRow kind).2.2.2.1
  rw [selected]
  simp [VMMemory.required,VMMemory.surcharge,VMMemory.upfront,VMMemory.isCall,VMMemory.additional,
    VMMemory.logBase,VMMemory.logTopic,VMMemory.logData,Nat.mul_comm]

theorem payloadExact {op : Mem} {n : Nat} {a : Args} {data : List UInt8}
    (kind : op.topics = some n) (backed : Backed op a data) :
    let out := payloadAt n a data
    out.topics.length = n ∧ (∀ i, i < n → out.topics[i]? = some (a (i+2))) ∧
    out.data = (data.drop (a 0)).take (a 1) ∧ out.data.length = a 1 := by
  have span := backed (a 0) (a 1) (by rw [(logRow kind).2.2.2.1]; simp [VMMemory.spans])
  obtain ⟨segment,width⟩ := readRegion span
  refine ⟨by simp [payloadAt],?_,segment,(congrArg List.length segment).trans width⟩
  intro i hit
  simp [payloadAt,hit]

theorem codeSegments {p : Program} {a : Args} {data : List UInt8}
    (ok : Backed .extCopy a data) :
    let out := writeMem p .extCopy a data
    let source := (visible p (lowAddress (a 0))).code
    out.length = data.length ∧ out.take (a 1) = data.take (a 1) ∧
    (out.drop (a 1)).take (a 3) = padded source (sourceOffset (a 2)) (a 3) ∧
    out.drop (a 1+a 3) = data.drop (a 1+a 3) := by
  have fit := ok (a 1) (a 3) (by simp [memoryOp,VMMemory.spans])
  have exactSize : low (a 3) = a 3 := by
    rcases VMCalls.lowRegion fit with z|⟨_,same,_⟩
    · rw [z]; rfl
    · exact same
  have width : (externalBytes p a).length = a 3 := by
    rw [externalBytes,(paddedSize _ _ _).1,exactSize]
  have parts := writeRegion fit (externalBytes p a)
  simp only [width,Nat.min_self] at parts
  obtain ⟨size,pre,bytes,post⟩ := parts
  rw [List.take_of_length_le (Nat.le_of_eq width)] at bytes
  exact ⟨size,pre,bytes.trans (by rw [externalBytes,exactSize]),post⟩

theorem codePadding (xs : List UInt8) (src count : Nat) (small : xs.length < 2^63)
    (past : xs.length ≤ src) :
    padded xs (sourceOffset src) count = List.replicate count 0 := by
  have bound : xs.length ≤ sourceOffset src := by unfold sourceOffset; split <;> omega
  simp [padded,List.drop_eq_nil_of_le bound]

theorem copyPrice (s : Machine) :
    let a := VMMemory.back s.vm.stack
    VMMemory.required (memoryOp .extCopy) a (accessContext s) s.mem =
      addressPrice s.world (owner s) + 3*VMMemory.words (a 3) +
      VMMemory.delta s.mem (VMMemory.need a (.region 1 3)) := by
  by_cases hit : owner s ∈ s.world.addresses <;>
    simp [memoryOp,VMMemory.required,VMMemory.surcharge,VMMemory.upfront,VMMemory.isCall,VMMemory.additional,
      VMMemory.coldCost,accessContext,addressPrice,hit,warmPrice,coldPrice,Nat.mul_comm] <;> omega

-- The highest nonzero byte selects the tariff bracket, including the
-- zero-exponent case. This equivalence characterizes every bracket.
theorem byteLimit (word bytes : Nat) :
    byteLength word ≤ bytes ↔ word < 2^(8*bytes) := by
  by_cases zero : word = 0
  · subst word
    simp [byteLength,Nat.two_pow_pos]
  rw [byteLength,if_neg zero,← Nat.log2_lt zero]
  omega

theorem expTariff (word : Nat) :
    let ex := word % modulus
    let n := byteLength ex
    n ≤ 32 ∧ ex < 2^(8*n) ∧ (∀ k, k < n → 2^(8*k) ≤ ex) ∧
    expPrice word = 10 + 50*n ∧ 10 ≤ expPrice word ∧
    expPrice word ≤ 1610 ∧ expPrice word < 2^64 := by
  have limit : byteLength (word%modulus) ≤ 32 :=
    (byteLimit _ 32).mpr (Nat.mod_lt word (by decide : 0 < modulus))
  refine ⟨limit,(byteLimit _ _).mp (Nat.le_refl _),?_,rfl,?_,?_,?_⟩
  · intro k smaller
    exact Nat.le_of_not_lt (fun h => Nat.not_le_of_gt smaller ((byteLimit _ _).mpr h))
  all_goals unfold expPrice expBase expByte; omega

theorem powerLoopExact {fuel ex acc : Nat} (fits : ex < 2^fuel) (small : acc < modulus)
    (base : Nat) : powerLoop fuel base ex acc = (acc * base^ex)%modulus := by
  induction fuel generalizing base ex acc with
  | zero =>
    have z : ex = 0 := by simp at fits; omega
    simp [powerLoop,z,Nat.mod_eq_of_lt small]
  | succ fuel ih =>
    rw [powerLoop]
    split
    next z => simp [z,Nat.mod_eq_of_lt small]
    have shorter : ex/2 < 2^fuel := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      rwa [Nat.pow_succ] at fits
    have join (v : Nat) :
        (v * ((base*base)%modulus)^(ex/2))%modulus =
        (v * base^(ex/2+ex/2))%modulus := by
      rw [← Nat.mul_mod_mod v _ modulus,← Nat.pow_mod,Nat.mul_mod_mod,Nat.mul_pow,Nat.pow_add]
    split
    next even =>
      rw [ih shorter small,join,show ex/2+ex/2=ex by omega]
    next odd =>
      rw [ih shorter (Nat.mod_lt _ (by decide : 0 < modulus)),join,Nat.mod_mul_mod,
        Nat.mul_assoc,Nat.mul_comm base _,← Nat.pow_succ,show (ex/2+ex/2).succ=ex by omega]

theorem exponentWord (base ex : Nat) :
    powerWord base ex = base^(ex%modulus)%modulus ∧ powerWord base ex < 2^256 := by
  have bound : ex%modulus < 2^256 := Nat.mod_lt _ (by decide)
  rw [powerWord,powerLoopExact bound (by decide),Nat.one_mul,← Nat.pow_mod]
  exact ⟨rfl,Nat.mod_lt _ (by decide)⟩

theorem digestPrice (s : Machine) :
    let a := VMMemory.back s.vm.stack
    VMMemory.required (memoryOp .digest) a (accessContext s) s.mem =
      30 + 6*VMMemory.words (a 1) + VMMemory.delta s.mem (VMMemory.need a (.region 0 1)) := by
  simp [memoryOp,VMMemory.required,VMMemory.surcharge,VMMemory.upfront,VMMemory.isCall,
    VMMemory.additional,Nat.mul_comm]

theorem digestExact {p : Program} {a : Args} {data : List UInt8}
    (backed : Backed .digest a data) (w : World) :
    let bytes := (data.drop (a 0)).take (a 1)
    digestInput a data = bytes ∧ bytes.length = a 1 ∧
    digestWord p (digestInput a data) = p.digest bytes % modulus ∧
    writeMem p .digest a data = data ∧
    afterMemory .digest a data w = {w with requests := w.requests ++ [bytes]} := by
  have fit := backed (a 0) (a 1) (by simp [memoryOp,VMMemory.spans])
  obtain ⟨slice,width⟩ := readRegion fit
  have read : digestInput a data = (data.drop (a 0)).take (a 1) := slice
  exact ⟨read,width,by rw [read]; rfl,rfl,by rw [← read]; rfl⟩

end Ghost.VMFlow

#print axioms Ghost.VMFlow.paddedSize
#print axioms Ghost.VMFlow.encodeSize
#print axioms Ghost.VMFlow.bigEndian
#print axioms Ghost.VMFlow.wordRoundTrip
#print axioms Ghost.VMFlow.writeLength
#print axioms Ghost.VMFlow.sliceResult
#print axioms Ghost.VMFlow.expansion
#print axioms Ghost.VMFlow.readBits
#print axioms Ghost.VMFlow.signedDiv
#print axioms Ghost.VMFlow.signedMod
#print axioms Ghost.VMFlow.zeroDivisors
#print axioms Ghost.VMFlow.signedLimit
#print axioms Ghost.VMFlow.modularExact
#print axioms Ghost.VMFlow.fullWidth
#print axioms Ghost.VMFlow.comparisons
#print axioms Ghost.VMFlow.signExtended
#print axioms Ghost.VMFlow.fullSign
#print axioms Ghost.VMFlow.signedShift
#print axioms Ghost.VMFlow.wideShift
#print axioms Ghost.VMFlow.scalarWidth
#print axioms Ghost.VMFlow.returnBounds
#print axioms Ghost.VMFlow.emptyReturn
#print axioms Ghost.VMFlow.copyBounds
#print axioms Ghost.VMFlow.copySegments
#print axioms Ghost.VMFlow.logCost
#print axioms Ghost.VMFlow.payloadExact
#print axioms Ghost.VMFlow.codeSegments
#print axioms Ghost.VMFlow.codePadding
#print axioms Ghost.VMFlow.copyPrice
#print axioms Ghost.VMFlow.byteLimit
#print axioms Ghost.VMFlow.expTariff
#print axioms Ghost.VMFlow.powerLoopExact
#print axioms Ghost.VMFlow.exponentWord
#print axioms Ghost.VMFlow.digestPrice
#print axioms Ghost.VMFlow.digestExact
