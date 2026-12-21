import DomainPacket

namespace Ghost.Frame

def pick (xs : List α) (d : α) (i : Nat) := xs[i]?.getD d

def inOrder (q : Intent) (xs : List α) (d : α) :=
  (layout q).order.map (pick xs d)

def adapterBody (p : Packet) := (inOrder p.purpose p.parts []).flatten

def wire (p : Packet) := (layout p.purpose).start ++ adapterBody p

def wireSize (q : Intent) :=
  (layout q).start.length + (inOrder q (layout q).widths 0).sum

variable {p q : Packet} {k : Intent} {xs ys : Parts}

theorem completeOrder (i : Nat) (lt : i < (layout k).widths.length) :
    i ∈ (layout k).order := by
  have all : ∀ j ∈ List.range (layout k).widths.length, j ∈ (layout k).order := by
    cases k <;> decide
  exact all i (List.mem_range.mpr lt)

theorem orderedFields (lens : xs.map List.length = (layout k).widths) :
    (inOrder k xs []).map List.length = inOrder k (layout k).widths 0 := by
  unfold inOrder
  rw [List.map_map,← lens]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,pick,List.getElem?_map]
  cases xs[i]? <;> rfl

theorem readOrder (a : xs.map List.length = (layout k).widths)
    (b : ys.map List.length = (layout k).widths)
    (eq : inOrder k xs [] = inOrder k ys []) : xs = ys := by
  have length : xs.length = (layout k).widths.length := by rw [← a,List.length_map]
  apply List.ext_getElem (by rw [length,← b,List.length_map])
  intro i hx hy
  have atIndex := List.map_inj_left.mp eq i (completeOrder i (length ▸ hx))
  simpa only [pick,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy,
    Option.getD_some] using atIndex

theorem adapterWidth (ok : Valid p) : (wire p).length = wireSize p.purpose := by
  rw [wire, List.length_append,adapterBody,List.length_flatten,orderedFields ok.2]
  rfl

theorem adapterSizes :
    [wireSize .legacy,wireSize .payment,wireSize .publish,wireSize .withdraw,
      wireSize .attest,wireSize .escrow,wireSize .call,wireSize .statement] =
    [368,576,193,193,162,720,228,116] := by decide

theorem adapterCodes (a b : Intent) (size : wireSize a = wireSize b) :
    (layout a).start.length = (layout b).start.length ∧
    ((layout a).start = (layout b).start → a = b) := by
  have h : wireSize a = wireSize b → (layout a).start.length = (layout b).start.length ∧
      ((layout a).start = (layout b).start → a = b) := by
    cases a <;> cases b <;> decide
  exact h size

theorem adapterExact (a : Valid p) (b : Valid q) (eq : wire p = wire q) :
    p.purpose = q.purpose ∧ p.parts = q.parts := by
  have sizes := adapterCodes p.purpose q.purpose (by
    rw [← adapterWidth a,← adapterWidth b,eq])
  obtain ⟨kind,data⟩ := List.append_inj eq sizes.1
  have id := sizes.2 kind
  simp only [adapterBody,id] at data
  have lens : p.parts.map List.length = (layout q.purpose).widths := by rw [a.2,id]
  exact ⟨id,readOrder lens b.2 (decodeFields ((orderedFields lens).trans
    (orderedFields b.2).symm) data)⟩

def argument (p : Packet) := p.network.bytes ++ wire p

theorem adapterUnique (a : Valid p) (b : Valid q) (eq : argument p = argument q) : p = q := by
  obtain ⟨network,bytes⟩ := List.append_inj eq ((networkWidth a.1).trans (networkWidth b.1).symm)
  have net := networkValue a.1 b.1 network
  obtain ⟨id,data⟩ := adapterExact a b bytes
  cases p
  cases q
  simp only at id data net
  rw [id,data,net]

theorem exactBytes (a : Valid p) (b : Valid q) :
    message p = message q ↔ argument p = argument q :=
  (framed a b).trans ⟨congrArg argument,adapterUnique a b⟩

end Ghost.Frame

#print axioms Ghost.Frame.completeOrder
#print axioms Ghost.Frame.orderedFields
#print axioms Ghost.Frame.readOrder
#print axioms Ghost.Frame.adapterWidth
#print axioms Ghost.Frame.adapterSizes
#print axioms Ghost.Frame.adapterCodes
#print axioms Ghost.Frame.adapterExact
#print axioms Ghost.Frame.adapterUnique
#print axioms Ghost.Frame.exactBytes
