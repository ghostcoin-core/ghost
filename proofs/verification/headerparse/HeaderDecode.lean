import HeaderScan
import HeaderRules

namespace Ghost.HeaderParse

/-- A complete outer list and complete first-level children. This permits a
    trailing suffix and nested children so framing errors take precedence. -/
structure Frame where
  outer : Part
  items : List Part
  suffix : Bytes
  deriving DecidableEq

def Framing (raw : Bytes) (f : Frame) :=
  Canonical f.outer ∧ f.outer.list = true ∧ raw = f.outer.wire ++ f.suffix ∧
  Framed f.items ∧ f.outer.value = flatten f.items

def inspect (raw : Bytes) : Option Frame := do
  let (p, tail) ← readPart raw
  if p.list then
    let items ← scan p.value.length p.value
    some ⟨p,items,tail⟩
  else none

theorem inspect_exact {raw : Bytes} {f : Frame} :
    inspect raw = some f ↔ Framing raw f := by
  constructor
  · intro h
    cases r : readPart raw with
    | none => simp [inspect,r] at h
    | some pair =>
      obtain ⟨p,suffix⟩ := pair
      cases scanned : scan p.value.length p.value with
      | none => simp [inspect,r,scanned] at h
      | some items =>
        simp [inspect,r,scanned] at h
        obtain ⟨list,rfl⟩ := h
        exact ⟨(read_sound r).1,list,(read_sound r).2,scan_exact.mp scanned⟩
  · cases f with
    | mk outer items suffix =>
      rintro ⟨h,list,rfl,all,eq⟩
      simp only at *
      have scanned := scan_exact.mpr ⟨all,eq⟩
      simp [inspect,read_complete h,list,scanned]

def Flat (items : List Part) := ∀ p ∈ items, p.list = false

def Header (raw : Bytes) (vs : List Bytes) :=
  ∃ outer items,
    Canonical outer ∧ outer.list = true ∧ raw = outer.wire ∧
    Framed items ∧ outer.value = flatten items ∧ Flat items ∧
    Valid (items.map Part.value) ∧ items.map Part.value = vs

def finish (raw : Bytes) (f : Frame) : Result (List Bytes) :=
  let s := collect f.outer.prelude.length f.items
  if trailing s.pos raw.length then .error .trailing
  else if badCount s.nested s.count then .error .itemCount
  else checkFields (s.saved.map (fun span => span.read raw))

def decode (raw : Bytes) : Result (List Bytes) :=
  match inspect raw with
  | none => .error .rlp
  | some f => finish raw f

theorem malformed {raw : Bytes} (h : ¬∃ f, Framing raw f) : decode raw = .error .rlp := by
  cases r : inspect raw with
  | none => simp [decode,r]
  | some f => exact False.elim (h ⟨f,inspect_exact.mp r⟩)

theorem complete_scan {raw : Bytes} {f : Frame} (h : Framing raw f) :
    decode raw =
      if f.suffix ≠ [] then .error .trailing
      else if f.items.any Part.list = true ∨ f.items.length ≠ fieldCount then .error .itemCount
      else checkFields (f.items.map Part.value) := by
  rw [decode,inspect_exact.mpr h]
  change finish raw f = _
  have full : raw = f.outer.prelude ++ flatten f.items ++ f.suffix := by
    rw [h.2.2.1,Part.wire,h.2.2.2.2]
  have slots := saved_values f.outer.prelude f.suffix f.items
  rw [← full] at slots
  simp only [finish,slots]
  simp only [collect_exact,trailing,badCount]
  rw [full,List.length_append,List.length_append]
  have endEq : f.outer.prelude.length + (flatten f.items).length ≠
      f.outer.prelude.length + (flatten f.items).length + f.suffix.length ↔ f.suffix ≠ [] := by
    simp
  simp only [endEq]
  split
  · rfl
  · split
    · rfl
    · next good =>
      have len : (f.items.map Part.value).length ≤ fieldCount := by simp; omega
      rw [List.take_of_length_le len]

theorem trailing_first {raw : Bytes} {f : Frame} (h : Framing raw f)
    (extra : f.suffix ≠ []) : decode raw = .error .trailing := by
  rw [complete_scan h, if_pos extra]

theorem count_first {raw : Bytes} {f : Frame} (h : Framing raw f) (endAt : f.suffix = [])
    (bad : ¬Flat f.items ∨ f.items.length ≠ fieldCount) :
    decode raw = .error .itemCount := by
  rw [complete_scan h, if_neg (by simp [endAt])]
  have flat : Flat f.items ↔ f.items.any Part.list = false := by simp [Flat,List.any_eq_false]
  simp [flat] at bad
  rw [if_pos (by simpa using bad)]

theorem decode_exact {raw : Bytes} {vs : List Bytes} :
    decode raw = .ok vs ↔ Header raw vs := by
  constructor
  · intro success
    cases r : inspect raw with
    | none => simp [decode,r] at success
    | some f =>
      have h := inspect_exact.mp r
      rw [complete_scan h] at success
      split at success
      · contradiction
      · next endAt =>
        split at success
        · contradiction
        · next good =>
          simp at endAt good
          have len : (f.items.map Part.value).length = fieldCount := by simp [good.2]
          have checked := (checked_exact len).mp success
          refine ⟨f.outer,f.items,h.1,h.2.1,?_,h.2.2.2.1,h.2.2.2.2,?_,checked⟩
          · simpa [endAt] using h.2.2.1
          · simpa [Flat,List.any_eq_false] using good.1
  · rintro ⟨outer,items,h,list,rfl,all,wire,flat,valid,rfl⟩
    have frame : Framing outer.wire ⟨outer,items,[]⟩ :=
      ⟨h,list,by simp,all,wire⟩
    have none : items.any Part.list = false := by simpa [List.any_eq_false,Flat] using flat
    have count : items.length = fieldCount := by simpa using valid.1
    rw [complete_scan frame]
    simp [none,count,(checked_exact valid.1).mpr ⟨valid,rfl⟩]

theorem flat_unique {ps qs : List Part} (hp : Framed ps) (hq : Framed qs)
    (fp : Flat ps) (fq : Flat qs) (values : ps.map Part.value = qs.map Part.value) :
    ps = qs := by
  induction ps generalizing qs with
  | nil => simpa using values
  | cons p ps ih =>
    cases qs with
    | nil => simp at values
    | cons q qs =>
      simp at values
      have eq := canonical_unique (hp p (by simp)) (hq q (by simp))
        ((fp p (by simp)).trans (fq q (by simp)).symm) values.1
      have more := ih (fun x h => hp x (by simp [h])) (fun x h => hq x (by simp [h]))
        (fun x h => fp x (by simp [h])) (fun x h => fq x (by simp [h])) values.2
      rw [eq,more]

theorem unique_wire {raw other : Bytes} {vs : List Bytes}
    (h : Header raw vs) (k : Header other vs) : raw = other := by
  obtain ⟨p,ps,hp,lp,rfl,psOk,pw,fp,_,pvals⟩ := h
  obtain ⟨q,qs,hq,lq,rfl,qsOk,qw,fq,_,qvals⟩ := k
  have parts := flat_unique psOk qsOk fp fq (pvals.trans qvals.symm)
  rw [parts] at pw
  rw [canonical_unique hp hq (lp.trans lq.symm) (pw.trans qw.symm)]

theorem unique_values {raw : Bytes} {vs ws : List Bytes}
    (h : Header raw vs) (k : Header raw ws) : vs = ws :=
  Result.ok.inj ((decode_exact.mpr h).symm.trans (decode_exact.mpr k))

theorem accepted_valid {raw : Bytes} {vs : List Bytes} (h : Header raw vs) : Valid vs := by
  obtain ⟨_,_,_,_,_,_,_,_,v,rfl⟩ := h
  exact v

theorem shape_checked {raw : Bytes} {f : Frame} (h : Framing raw f)
    (endAt : f.suffix = []) (flat : Flat f.items) (count : f.items.length = fieldCount) :
    decode raw = checkFields (f.items.map Part.value) := by
  have none : f.items.any Part.list = false := by simpa [Flat,List.any_eq_false] using flat
  rw [complete_scan h,if_neg (by simp [endAt]),if_neg (by simp [none,count])]

/-- The failing stage follows the native order of early returns.
    The first integer error is considered only if *all* size checks pass. -/
def Fails (raw : Bytes) (why : Error) :=
  (¬(∃ f, Framing raw f) ∧ why = .rlp) ∨
  ∃ f, Framing raw f ∧
    (if f.suffix ≠ [] then why = .trailing
     else if f.items.any Part.list = true ∨ f.items.length ≠ fieldCount then why = .itemCount
     else if widths (f.items.map Part.value) = false then why = .fieldSize
     else firstError (f.items.map Part.value) = some why)

theorem failure_exact {raw : Bytes} {why : Error} :
    decode raw = .error why ↔ Fails raw why := by
  cases h : inspect raw with
  | none =>
    simp [Fails,← inspect_exact,decode,h]
    exact eq_comm
  | some f =>
    rw [complete_scan (inspect_exact.mp h)]
    simp only [Fails,← inspect_exact,h,Option.some.injEq,exists_eq_left']
    have present : ∃ f' : Frame, f = f' := ⟨f,rfl⟩
    simp only [present,not_true_eq_false,false_and,false_or]
    split
    · rw [Result.error.injEq]; exact eq_comm
    · split
      · rw [Result.error.injEq]; exact eq_comm
      · unfold checkFields
        cases widths (f.items.map Part.value)
        · simp; exact eq_comm
        · cases firstError (f.items.map Part.value) <;> simp

#print axioms inspect_exact
#print axioms malformed
#print axioms complete_scan
#print axioms trailing_first
#print axioms count_first
#print axioms decode_exact
#print axioms flat_unique
#print axioms unique_wire
#print axioms unique_values
#print axioms accepted_valid
#print axioms shape_checked
#print axioms failure_exact

end Ghost.HeaderParse
