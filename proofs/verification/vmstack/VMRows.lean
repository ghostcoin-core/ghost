import VMValidation
import VMTable

namespace Ghost.VMStack

structure Verified (r : Row) : Prop where
  exactEffect : summarize r.accesses = r.declared
  low : r.declared.take ≤ limit
  high : r.declared.give ≤ limit
  peek : r.external = true → 0 < r.declared.take
  shape : shaped r.accesses = true
  before : ∀ i ∈ r.reads, i < r.declared.take
  kind : layout r = true

theorem stackLimit : limit = 1024 := by decide

theorem fullRange : table.map Row.code = List.range 256 := by decide

theorem counts : table.length = 256 ∧ (table.filter (fun r => r.handler != .invalid)).length = 146 ∧
    (table.filter (fun r => r.handler == .invalid)).length = 110 := by decide

theorem allRows : table.all check = true := by decide

theorem verified {r : Row} (mem : r ∈ table) : Verified r := by
  have ok := List.all_eq_true.mp allRows r mem
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨value,low,high,ext⟩,shape⟩,reads⟩,kind⟩ := ok
  exact ⟨value,low,high,ext,shape,reads,kind⟩

theorem selected {code : Nat} {r : Row} (hit : table[code]? = some r) :
    r.code = code ∧ Verified r := by
  have existsCode := List.getElem?_eq_some_iff.mp hit
  obtain ⟨fits,eq⟩ := existsCode
  have bound : code < 256 := counts.1 ▸ fits
  have same := congrArg (fun xs => xs[code]?) fullRange
  simp [hit,bound] at same
  exact ⟨same,verified (List.mem_of_getElem? hit)⟩

theorem everyByte (code : Nat) (byte : code < 256) :
    ∃ r, table[code]? = some r ∧ r.code = code ∧ Verified r := by
  have inRange : code < table.length := counts.1.symm ▸ byte
  have hit := List.getElem?_eq_getElem inRange
  exact ⟨_,hit,selected hit⟩

theorem byteOutside (code : Nat) (outside : 256 ≤ code) : table[code]? = none :=
  List.getElem?_eq_none (counts.1.symm ▸ outside)

theorem pushRange {r : Row} (v : Verified r) (low : 95 ≤ r.code) (high : r.code ≤ 127) :
    r.handler = .push (r.code-95) ∧ r.accesses = [.push] := by
  have layoutOK := v.kind
  cases e : r.handler <;> simp [layout,e] at layoutOK <;> try omega
  next n =>
    have same : r.code - 95 = n := by omega
    rw [same]
    exact ⟨rfl,layoutOK.2.2⟩

theorem dupRange {r : Row} (v : Verified r) (low : 128 ≤ r.code) (high : r.code ≤ 143) :
    r.handler = .dup (r.code-127) ∧ r.accesses = [.dup (r.code-127)] := by
  have layoutOK := v.kind
  cases e : r.handler <;> simp [layout,e] at layoutOK <;> try omega
  next n =>
    have same : r.code - 127 = n := by omega
    rw [same]
    exact ⟨rfl,layoutOK.2.2.2⟩

theorem swapRange {r : Row} (v : Verified r) (low : 144 ≤ r.code) (high : r.code ≤ 159) :
    r.handler = .swap (r.code-143) ∧ r.accesses = [.swap (r.code-143+1)] := by
  have layoutOK := v.kind
  cases e : r.handler <;> simp [layout,e] at layoutOK <;> try omega
  next n =>
    have same : r.code - 143 = n := by omega
    rw [same]
    exact ⟨rfl,layoutOK.2.2.2⟩

end Ghost.VMStack

#print axioms Ghost.VMStack.stackLimit
#print axioms Ghost.VMStack.fullRange
#print axioms Ghost.VMStack.counts
#print axioms Ghost.VMStack.allRows
#print axioms Ghost.VMStack.verified
#print axioms Ghost.VMStack.selected
#print axioms Ghost.VMStack.everyByte
#print axioms Ghost.VMStack.byteOutside
#print axioms Ghost.VMStack.pushRange
#print axioms Ghost.VMStack.dupRange
#print axioms Ghost.VMStack.swapRange
