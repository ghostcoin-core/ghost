import ReadFields

namespace Ghost.Frame

structure Network where
  chain : Octets
  version : Octets
  domain : Octets

structure Packet where
  purpose : Intent
  network : Network
  parts : Parts

def Network.bytes (n : Network) := n.chain ++ (n.version ++ n.domain)
def Network.fits (n : Network) :=
  n.chain.length = 8 ∧ n.version.length = 2 ∧ n.domain.length = 32

def Valid (p : Packet) :=
  p.network.fits ∧ p.parts.map List.length = (layout p.purpose).widths

def fields (p : Packet) : Octets := p.network.bytes ++ (header p.purpose ++ p.parts.flatten)
def message (p : Packet) : Octets := frameTag p.purpose ++ fields p

variable {n m : Network} {p q : Packet}

theorem networkWidth (ok : n.fits) : n.bytes.length = 42 := by
  simp [Network.bytes,ok.1,ok.2.1,ok.2.2]

theorem networkValue (a : n.fits) (b : m.fits) (eq : n.bytes = m.bytes) : n = m := by
  obtain ⟨chain,rest⟩ := List.append_inj eq (a.1.trans b.1.symm)
  obtain ⟨version,domain⟩ := List.append_inj rest (a.2.1.trans b.2.1.symm)
  cases n
  cases m
  simp only at chain version domain
  rw [chain,version,domain]

theorem fieldsWidth (ok : Valid p) : (fields p).length = (layout p.purpose).size := by
  simp only [fields,List.length_append,List.length_flatten,networkWidth ok.1,ok.2]
  rw [(checkedLayouts p.purpose).1,Nat.add_assoc]

theorem decodePacket (a : Valid p) (b : Valid q) (eq : fields p = fields q) : p = q := by
  obtain ⟨n,rest⟩ := List.append_inj eq ((networkWidth a.1).trans (networkWidth b.1).symm)
  have net := networkValue a.1 b.1 n
  obtain ⟨id,body⟩ := decodeCode rest
  have widths : p.parts.map List.length = q.parts.map List.length := by rw [a.2,b.2,id]
  have parts := decodeFields widths body
  cases p
  cases q
  simp only at net id parts
  rw [net,id,parts]

theorem framed (a : Valid p) (b : Valid q) : message p = message q ↔ p = q := by
  constructor
  · intro h
    exact decodePacket a b (decodeTag h).2
  · exact congrArg message

theorem distinctIntent (a : Valid p) (b : Valid q) (different : p.purpose ≠ q.purpose) :
    fields p ≠ fields q ∧ message p ≠ message q := by
  exact ⟨fun eq => different (congrArg Packet.purpose (decodePacket a b eq)),
    fun eq => different (congrArg Packet.purpose ((framed a b).mp eq))⟩

theorem chainSpecific (a : Valid p) (b : Valid q) (different : p.network ≠ q.network) :
    message p ≠ message q :=
  fun eq => different (congrArg Packet.network ((framed a b).mp eq))

theorem dataChoice (a : Valid p) (b : Valid q) (release : p.purpose = .publish)
    (revoke : q.purpose = .withdraw) : frameTag p.purpose = frameTag q.purpose ∧
    fields p ≠ fields q ∧ message p ≠ message q := by
  exact ⟨by rw [release,revoke]; rfl, distinctIntent a b (by rw [release,revoke]; decide)⟩

theorem boundFields {Digest : Type} (K : Octets → Digest) (a : Valid p) (b : Valid q)
    (binding : K (message p) = K (message q) → message p = message q)
    (eq : K (message p) = K (message q)) : p = q := (framed a b).mp (binding eq)

end Ghost.Frame

#print axioms Ghost.Frame.networkWidth
#print axioms Ghost.Frame.networkValue
#print axioms Ghost.Frame.fieldsWidth
#print axioms Ghost.Frame.decodePacket
#print axioms Ghost.Frame.framed
#print axioms Ghost.Frame.distinctIntent
#print axioms Ghost.Frame.chainSpecific
#print axioms Ghost.Frame.dataChoice
#print axioms Ghost.Frame.boundFields
