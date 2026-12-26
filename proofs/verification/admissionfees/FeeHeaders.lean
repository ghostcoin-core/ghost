import ExtractedFees

namespace Ghost.AdmissionFees
open HeaderParse Quote

theorem tailIndex {t : Tail} {h raw} :
    headerAt t h = some raw ↔ t.count - t.headers.length ≤ h ∧
      t.headers[h-(t.count - t.headers.length)]? = some raw := by
  unfold headerAt
  dsimp only
  split <;> simp_all [Nat.not_lt]
  omega

theorem indexWidth {t : Tail} (small : t.headers.length < 2^32)
    {h raw} (hit : headerAt t h = some raw) :
    h - (t.count - t.headers.length) < 2^32 := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (tailIndex.mp hit).2
  exact Nat.lt_trans lt small

theorem present {t : Tail} (fits : t.headers.length ≤ t.count) (h : Nat) :
    (headerAt t h).isSome = true ↔ t.count - t.headers.length ≤ h ∧ h < t.count := by
  rw [Option.isSome_iff_exists]
  simp only [tailIndex,exists_and_left,List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨left,_,lt,_⟩
    omega
  · rintro ⟨left,right⟩
    have lt : h - (t.count - t.headers.length) < t.headers.length := by omega
    exact ⟨left,_,lt,rfl⟩

theorem readAt {t : Tail} {h raw} (atHeight : headerAt t h = some raw)
    {vs} (valid : Header raw vs) :
    (profile t).fields h = if integer (slot vs 15) < 2^128 then
      some ⟨integer (slot vs 9),integer (slot vs 10),integer (slot vs 15)⟩ else none := by
  simp only [profile,atHeight,Option.bind_some,fees_exact valid,fee_range (accepted_valid valid)]
  split <;> rfl

theorem malformedAt {t : Tail} {h raw} (atHeight : headerAt t h = some raw)
    {why} (bad : decode raw = .error why) : (profile t).fields h = none := by
  simp [profile,atHeight,feeFields,bad]

theorem missingAt {t : Tail} {h} (unavailable : headerAt t h = none) :
    (profile t).fields h = none := by simp [profile,unavailable]

theorem words {t : Tail} {h parent} (good : (profile t).fields h = some parent) :
    parent.limit < 2^64 ∧ parent.used < 2^64 ∧ parent.base < 2^128 := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp good
  obtain ⟨⟨limit,used,base⟩,fee,rfl⟩ := Option.map_eq_some_iff.mp rest
  exact fee_bounds fee

theorem arithmetic (p : Parent) :
    targetOf p = target p ∧ difference p = delta p ∧ change p = amount p ∧
      childOf p = nextBase p := ⟨rfl,rfl,rfl,rfl⟩

theorem subtraction {v : Parent} (live : 0 < target v) (low : v.used ≤ target v) :
    change v ≤ v.base := by
  have bound : delta v ≤ target v := by unfold delta; omega
  have mul := Nat.mul_le_mul_left v.base bound
  have le := Nat.div_le_div_right (c := target v) mul
  rw [Nat.mul_div_cancel _ live] at le
  exact Nat.le_trans (Nat.div_le_self _ 8) le

theorem stepFits (ref : Nat) (small : ref < 2^128) : ref / 8 + ref / 20000 + 1 < 2^128 := by
  omega

theorem bounds (k : Kind) : gas k = units k ∧ maximum k = limit k := by
  cases k <;> decide

theorem formula (k : Kind) (ref : Nat) :
    total k ref = Bundle.charge ref (units k) := by
  rw [← computed,total,(bounds k).1]
  simp only [pageFee,Nat.mul_comm _ (units k),Nat.add_assoc]

theorem checkedArithmetic (k : Kind) (ref : Nat) :
    total k ref < 2^128 ↔ Bundle.price ref < 2^128 ∧
      Bundle.basePart ref (units k) < 2^128 ∧ total k ref < 2^128 := by
  rw [formula]
  have pos := (classBounds k).1
  have a : Bundle.price ref ≤ Bundle.basePart ref (units k) := Nat.le_mul_of_pos_left _ pos
  unfold Bundle.charge
  omega

theorem currentValue (k : Kind) (p : Profile) :
    total k (currentRef p) = p.current k := formula ..

theorem priorIndex (p : Profile) :
    earlier p = previous p.height ∧ earlier p < p.height := by
  change start p.height - 4 = previous p.height ∧ start p.height - 4 < p.height
  refine ⟨rfl,?_⟩
  unfold start Profile.height
  omega

theorem priorValue (k : Kind) (p : Profile) : total k (priorRef p) = p.previous k := by
  rw [formula,Profile.previous,Profile.refs,← (priorIndex p).1,if_neg (Nat.ne_of_lt (priorIndex p).2)]
  rfl

theorem nearby (p : Profile) :
    first p ≤ p.height ∧ p.height - first p ≤ 3 ∧
      (width ≤ first p → earlier p ≤ p.tip ∧ p.height - earlier p ≤ 7) := by
  unfold earlier first width Profile.height
  omega

theorem freshIndex (p : Profile) (roll : p.height % 4 = 0) :
    first p = p.height ∧ currentRef p = p.beta := by
  have same : first p = p.height := by simp [first,width,roll]
  exact ⟨same,by rw [currentRef,if_pos same]; rfl⟩

-- Only the last seven positions can affect the result, including
-- the precise failure code. No equality of older history is needed.
theorem sevenFields {p q : Profile} (tip : p.tip = q.tip)
    (same : ∀ h, h ≤ p.tip → p.tip + 1 ≤ h + 7 → p.fields h = q.fields h)
    (k : Kind) (wanted : Option Nat) :
    quote k p wanted = quote k q wanted := by
  have h : p.height = q.height := by simp [Profile.height,tip]
  have f : first p = first q := by simp [first,h]
  have e : earlier p = earlier q := by simp [earlier,f]
  have tipFields : p.fields p.tip = q.fields q.tip := by
    rw [same p.tip (by omega) (by omega),tip]
  have v : p.parent = q.parent := by simp only [Profile.parent,tipFields]
  have priorFields : p.fields (earlier p) = q.fields (earlier q) := by
    have bounds : earlier p ≤ p.tip ∧ p.tip + 1 ≤ earlier p + 7 := by
      unfold earlier first width Profile.height
      omega
    rw [same _ bounds.1 bounds.2,e]
  have currentFields : first p ≠ p.height → p.fields (first p) = q.fields (first q) := by
    intro different
    obtain ⟨le,gap,_⟩ := nearby p
    unfold Profile.height at different le gap
    rw [same (first p) (by omega) (by omega),f]
  have both : prepare p = prepare q ∧ currentRef p = currentRef q := by
    by_cases roll : first p = p.height
    · have new : first q = q.height := f.symm.trans (roll.trans h)
      simp only [prepare,currentRef,tipFields,v,roll,new,h,ne_eq,not_true_eq_false,
        false_and,if_false,if_true,and_self]
    · simp only [prepare,currentRef,tipFields,v,currentFields roll]
      simp only [f,h,and_self]
  simp only [quote,request,prior,priorRef,both.1,both.2,priorFields,v,f]

theorem sevenHeaders {a b : Tail} (tip : a.tip = b.tip)
    (same : ∀ h, h ≤ a.tip → a.tip + 1 ≤ h + 7 → headerAt a h = headerAt b h)
    (k : Kind) (wanted : Option Nat) :
    quote k (profile a) wanted = quote k (profile b) wanted := by
  apply sevenFields tip
  intro h hi lo
  simp only [profile,same h hi lo]

#print axioms tailIndex
#print axioms indexWidth
#print axioms present
#print axioms readAt
#print axioms malformedAt
#print axioms missingAt
#print axioms words
#print axioms arithmetic
#print axioms subtraction
#print axioms stepFits
#print axioms bounds
#print axioms formula
#print axioms checkedArithmetic
#print axioms currentValue
#print axioms priorIndex
#print axioms priorValue
#print axioms nearby
#print axioms freshIndex
#print axioms sevenFields
#print axioms sevenHeaders

end Ghost.AdmissionFees
