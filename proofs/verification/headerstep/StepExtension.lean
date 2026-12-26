import ExtractedStep

namespace Ghost.HeaderStep

open Ghost.HeaderParse

theorem same_id {a b : Bytes} (ha : a.length = 32) (hb : b.length = 32) :
    integer a = integer b ↔ a = b := by
  exact ⟨integer_injective (ha.trans hb.symm),congrArg integer⟩

theorem parsed_amount {d : Digest} {raw : Bytes} {h : Parsed}
    (decoded : parse d raw = .ok h) : Minimal h.fields.difficulty ∧ amount h ≤ Clock.maxValue := by
  have bounds := link_bounds decoded
  have limit : amount h < 2^256 := integer_width bounds.2.2.1
  exact ⟨bounds.2.1,by unfold Clock.maxValue; omega⟩

theorem parsed_parent {d : Digest} {raw key : Bytes} {h : Parsed}
    (decoded : parse d raw = .ok h) (width : key.length = 32) :
    parent h = integer key ↔ h.fields.parent = key :=
  same_id (link_bounds decoded).1 width

theorem parsed_name {d : Digest} {raw key : Bytes} {h : Parsed}
    (decoded : parse d raw = .ok h) (labels : (d raw).length = 32) (width : key.length = 32) :
    name h = integer key ↔ d raw = key := by
  rw [name,(input_preserved decoded).2,same_id labels width]

theorem lookup_cons (h : Held) (b : Block) (x : Nat) :
    lookup (b :: h) x = if b.id = x then some b else lookup h x := by
  by_cases eq : b.id = x <;> simp [lookup,eq]

theorem lookup_current (h : Held) (b : Block) : lookup (b :: h) b.id = some b := by
  simp [lookup_cons]

theorem lookup_id {h : Held} {b : Block} {x : Nat} (hit : lookup h x = some b) : b.id = x := by
  have : (b.id == x) = true := List.find?_some (p:=fun b : Block => b.id == x) hit
  exact beq_iff_eq.mp this

theorem retained {held : Held} {new old : Block} {id : Nat} (miss : lookup held new.id = none)
    (hit : lookup held id = some old) : lookup (new :: held) id = some old := by
  have other : new.id ≠ id := by intro eq; rw [eq,hit] at miss; contradiction
  rw [lookup_cons,if_neg other,hit]

def Extends (c : Inputs) (p : Block) (h : Parsed) (total : Nat) :=
  h.fields.number = p.number + 1 ∧ p.number + 1 < 2^64 ∧
  p.time < h.fields.timestamp ∧ h.fields.timestamp < 2^63 ∧
  amount h = threshold c h ∧ total = p.total + threshold c h ∧ total ≤ Clock.maxValue

theorem number_exact (n k : Nat) : ¬badNumber n k ↔ k = n + 1 ∧ n + 1 < 2^64 := by
  unfold badNumber
  split <;> simp <;> omega

theorem extension_errors (c : Inputs) (p : Block) (h : Parsed) :
    extension c p h =
      if p.number + 1 ≥ 2^64 ∨ h.fields.number ≠ p.number + 1 then .error .number
      else if h.fields.timestamp ≤ p.time then .error .timestampNotAfterParent
      else if h.fields.timestamp ≥ 2^63 then .error .timestampOutOfRange
      else if amount h ≠ threshold c h then .error .difficulty
      else if p.total + threshold c h > Clock.maxValue then .error .workOverflow
      else .ok (p.total + threshold c h) := by
  have n : badNumber p.number h.fields.number ↔
      p.number+1 ≥ 2^64 ∨ h.fields.number ≠ p.number+1 := by
    unfold badNumber
    split <;> simp <;> omega
  have cap : timeLimit = 2^63 := by decide
  simp only [extension,n,badTime,outOfRange,cap,wrong,Clock.checkedSum]
  by_cases k : p.total + threshold c h ≤ Clock.maxValue
  · simp [k,Nat.not_lt_of_le k]
  · simp [k,Nat.lt_of_not_ge k]

theorem extension_exact {c : Inputs} {p : Block} {h : Parsed} {total : Nat} :
    extension c p h = .ok total ↔ Extends c p h total := by
  rw [extension_errors]
  unfold Extends
  repeat' split
  all_goals simp <;> omega

theorem extension_limb {c : Inputs} {p : Block} {h : Parsed} {total : Nat}
    (prior : p.total ≤ Clock.maxValue) (ok : extension c p h = .ok total) :
    Clock.workAdd p.total (amount h) = some total := by
  obtain ⟨_,_,_,_,eq,sum,limit⟩ := extension_exact.mp ok
  rw [eq,Clock.noWrap prior (by omega),Clock.checkedSum,← sum,if_pos limit]

theorem drift_exact (c : Inputs) {t : Nat} (width : t < 2^64) :
    ¬ahead c t ↔ t ≤ c.now + c.drift := by unfold ahead; omega

#print axioms same_id
#print axioms parsed_amount
#print axioms parsed_parent
#print axioms parsed_name
#print axioms lookup_cons
#print axioms lookup_current
#print axioms lookup_id
#print axioms retained
#print axioms number_exact
#print axioms extension_errors
#print axioms extension_exact
#print axioms extension_limb
#print axioms drift_exact

end Ghost.HeaderStep
