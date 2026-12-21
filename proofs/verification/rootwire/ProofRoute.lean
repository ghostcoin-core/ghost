import NetworkOrder

namespace Ghost.RootWire
open Frame

/-- Four little-endian path bytes at the front of the pinned verifier key. -/
def keyTag (xs : Octets) :=
  xs[0]?.getD 0 + xs[1]?.getD 0 * 256 + xs[2]?.getD 0 * 65536 + xs[3]?.getD 0 * 16777216

def pathGate (p : Path) (xs : Octets) := xs.length == keyBytes && keyTag xs == code p

def request (p : Path) (key raw : Octets) :=
  if pathGate p key then parse p raw else none

theorem codeExact {p q : Path} (eq : code p = code q) : p = q := by
  cases p <;> cases q <;> first | rfl | contradiction

theorem gated {p : Path} {key raw : Octets} {d : FrameData} :
    request p key raw = some d ↔ key.length = keyBytes ∧ keyTag key = code p ∧
      ValidFrame p d ∧ serialize d = raw := by
  rw [request,←decodeIff]
  by_cases h : pathGate p key = true
  · have good := h
    simp only [pathGate,Bool.and_eq_true,beq_iff_eq] at good
    simp [h,good]
  rw [if_neg h]
  simp only [pathGate,Bool.and_eq_true,beq_iff_eq] at h
  simp
  exact fun len tag => False.elim (h ⟨len,tag⟩)

theorem selected {p q : Path} {key raw other : Octets} {x y : FrameData}
    (a : request p key raw = some x) (b : request q key other = some y) : p = q :=
  codeExact ((gated.mp a).2.1.symm.trans (gated.mp b).2.1)

theorem uniqueRoute {p q : Path} {key raw : Octets} {x y : FrameData}
    (a : request p key raw = some x) (b : request q key raw = some y) : p = q ∧ x = y := by
  have eq := selected a b
  subst q
  exact ⟨rfl,Option.some.inj (a.symm.trans b)⟩

def payment (a k m : Octets) := a ++ (k ++ m)

theorem payBytes {a k m : Octets} (addr : a.length = 20) (id : k.length = 32)
    (msg : m.length = 32) : (payment a k m).length = width .payment := by
  rw [payment,List.length_append,List.length_append,addr,id,msg]
  rfl

theorem payFields {a b k l x y : Octets}
    (addr : a.length = 20) (addr' : b.length = 20) (id : k.length = 32) (id' : l.length = 32)
    (same : payment a k x = payment b l y) : a = b ∧ k = l ∧ x = y := by
  obtain ⟨left,eq⟩ := List.append_inj same (addr.trans addr'.symm)
  exact ⟨left,List.append_inj eq (id.trans id'.symm)⟩

def coinBody (a : Packet) (d : Octets) := fields a ++ d

theorem coinBytes {p : Packet} {d : Octets} (ok : Valid p)
    (intent : p.purpose = .payment) (size : d.length = 32) :
    (coinBody p d).length = width .bundle := by
  rw [coinBody,List.length_append,fieldsWidth ok,intent,size]
  rfl

theorem coinFields {p q : Packet} {x y : Octets} (a : Valid p) (b : Valid q)
    (i : p.purpose = .payment) (j : q.purpose = .payment)
    (same : coinBody p x = coinBody q y) : p = q ∧ x = y := by
  have len : (fields p).length = (fields q).length := by rw [fieldsWidth a,fieldsWidth b,i,j]
  obtain ⟨left,right⟩ := List.append_inj same len
  exact ⟨decodePacket a b left,right⟩

end Ghost.RootWire

#print axioms Ghost.RootWire.codeExact
#print axioms Ghost.RootWire.gated
#print axioms Ghost.RootWire.selected
#print axioms Ghost.RootWire.uniqueRoute
#print axioms Ghost.RootWire.payBytes
#print axioms Ghost.RootWire.payFields
#print axioms Ghost.RootWire.coinBytes
#print axioms Ghost.RootWire.coinFields
