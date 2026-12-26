import MemRanges

namespace Ghost.VMMemory

-- Charge the entire high-water mark once. The node returns the
-- difference between this value and its previous cache.
def total (w : Nat) := 3*w + w*w/512

def Ready (m : Memory) : Prop :=
  m.bytes ≤ cap ∧ m.bytes % 32 = 0 ∧ m.cache = total (words m.bytes)

def target (m : Memory) (bytes : Nat) := max m.bytes (align bytes)

def post (m : Memory) (bytes : Nat) : Memory :=
  ⟨target m bytes,total (words (target m bytes))⟩

def delta (m : Memory) (bytes : Nat) := (post m bytes).cache - m.cache

def expected (m : Memory) (bytes : Nat) : Quote :=
  ⟨delta m bytes,(post m bytes).cache⟩

theorem newReady : Ready {} := by unfold Ready; decide

theorem totalAtCap : total (words cap) = 36028809887088637 ∧
    (words cap)^2 < modulus ∧ modulus ≤ (words (cap+1))^2 := by decide

theorem wordBound {n : Nat} (small : n ≤ cap) : words n ≤ 4294967295 :=
  (leastWords _ _).mpr small

theorem totalMonotone {x y : Nat} (order : x ≤ y) : total x ≤ total y := by
  have square := Nat.mul_le_mul order order
  unfold total
  omega

theorem totalStrict {x y : Nat} (order : x < y) : total x < total y := by
  have square := Nat.mul_le_mul (Nat.le_of_lt order) (Nat.le_of_lt order)
  unfold total
  omega

theorem totalBound {w : Nat} (small : w ≤ 4294967295) :
    w*w < modulus ∧ w*linear < modulus ∧ total w < 2^56 := by
  have upper := totalMonotone small
  have square := Nat.mul_le_mul small small
  unfold modulus linear total at *
  omega

theorem rawExact {w : Nat} (small : w ≤ 4294967295) : rawTotal w = total w := by
  obtain ⟨square,lin,totalCap⟩ := totalBound small
  rw [rawTotal,lowSmall square,lowSmall lin]
  have eq : w * linear + w*w/divisor = total w := by
    unfold linear divisor total
    omega
  rw [eq,lowSmall (Nat.lt_trans totalCap (by decide : 2^56 < modulus))]

theorem commitReady {m : Memory} {n : Nat} (ok : Ready m) (small : n ≤ cap) :
    Ready (post m n) := by
  have prev := ok.1
  have old := ok.2.1
  have new := (aligned n).2.2
  have next := (capExact n).mpr small
  refine ⟨Nat.max_le.mpr ⟨prev,next⟩,?_,rfl⟩
  change max m.bytes (align n) % 32 = 0
  rcases Nat.le_total m.bytes (align n) with h|h
  · rw [Nat.max_eq_right h,new]
  · rw [Nat.max_eq_left h,old]

theorem noShrink (m : Memory) (n : Nat) :
    m.bytes ≤ (post m n).bytes ∧ n ≤ (post m n).bytes := by
  exact ⟨Nat.le_max_left _ _,Nat.le_trans (aligned n).1 (Nat.le_max_right _ _)⟩

theorem cached {m : Memory} (ok : Ready m) (n : Nat) : m.cache ≤ (post m n).cache := by
  have le := (noShrink m n).1
  rw [ok.2.2]
  apply totalMonotone
  change words m.bytes ≤ words (post m n).bytes
  unfold words
  omega

theorem difference {m : Memory} (ok : Ready m) (n : Nat) :
    m.cache + delta m n = (post m n).cache := by
  exact Nat.add_sub_of_le (cached ok n)

theorem unchanged {m : Memory} {n : Nat} (ok : Ready m) (fits : n ≤ m.bytes) :
    post m n = m ∧ delta m n = 0 := by
  have old := ok.2.1
  have enough : align n ≤ m.bytes := by unfold align words; omega
  have same : post m n = m := by
    simp [post,target,Nat.max_eq_left enough,← ok.2.2]
  exact ⟨same,by simp [delta,same]⟩

theorem chargePositive {m : Memory} {n : Nat} (ok : Ready m) (growth : m.bytes < n) :
    0 < delta m n := by
  have large := (noShrink m n).2
  have old := ok.2.1
  have lt : words m.bytes < words (post m n).bytes := by unfold words; omega
  rw [delta,ok.2.2]
  exact Nat.sub_pos_of_lt (totalStrict lt)

theorem feeBound {m : Memory} {n : Nat} (ok : Ready m) (small : n ≤ cap) :
    delta m n < 2^56 := by
  obtain ⟨few,_,cost⟩ := commitReady ok small
  have below := (totalBound (wordBound few)).2.2
  rw [delta,cost]
  omega

theorem costExact {m : Memory} (ok : Ready m) (n : Nat) :
    memoryGas m n = if n ≤ cap then some (expected m n) else none := by
  by_cases small : n ≤ cap
  · rw [if_pos small]
    by_cases zero : n = 0
    · have fits : n ≤ m.bytes := by omega
      obtain ⟨same,free⟩ := unchanged ok fits
      simp [memoryGas,zero,expected,zero ▸ same,zero ▸ free]
    have wordBytes : wordCount n = words n := wordExact (Nat.lt_of_le_of_lt small capFit.1)
    have width := (capExact n).mpr small
    have exactWidth : low (words n * 32) = align n :=
      lowSmall (Nat.lt_of_le_of_lt width capFit.1)
    simp only [memoryGas,zero,Nat.not_lt_of_ge small,↓reduceIte,wordBytes,exactWidth]
    by_cases grow : m.bytes < align n
    · have length : target m n = align n := Nat.max_eq_right (Nat.le_of_lt grow)
      have charge : (post m n).cache = total (words n) := by
        simp only [post,length]
        have wordsEq : words (align n) = words n := by unfold align words; omega
        rw [wordsEq]
      have enough := cached ok n
      have totalFit := (totalBound (wordBound small)).2.2
      rw [if_pos grow,rawExact (wordBound small),expected,delta,charge,
          subSmall (Nat.lt_trans totalFit (by decide : 2^56 < modulus)) (charge ▸ enough)]
    · have le := (aligned n).1
      obtain ⟨same,free⟩ := unchanged ok (by omega : n ≤ m.bytes)
      rw [if_neg grow,expected,free,same]
  · have big : n > cap := by omega
    have nonzero : n ≠ 0 := by omega
    simp [memoryGas,big,nonzero,small]

end Ghost.VMMemory

#print axioms Ghost.VMMemory.newReady
#print axioms Ghost.VMMemory.totalAtCap
#print axioms Ghost.VMMemory.wordBound
#print axioms Ghost.VMMemory.totalMonotone
#print axioms Ghost.VMMemory.totalStrict
#print axioms Ghost.VMMemory.totalBound
#print axioms Ghost.VMMemory.rawExact
#print axioms Ghost.VMMemory.commitReady
#print axioms Ghost.VMMemory.noShrink
#print axioms Ghost.VMMemory.cached
#print axioms Ghost.VMMemory.difference
#print axioms Ghost.VMMemory.unchanged
#print axioms Ghost.VMMemory.chargePositive
#print axioms Ghost.VMMemory.feeBound
#print axioms Ghost.VMMemory.costExact
