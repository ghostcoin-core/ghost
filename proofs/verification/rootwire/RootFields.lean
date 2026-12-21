import RootLengths

namespace Ghost.RootWire
open Frame

structure FrameData where
  header : Octets
  items : Parts
deriving DecidableEq

def ValidFrame (p : Path) (d : FrameData) :=
  d.header.length = bindingBytes ∧ 0 < d.items.length ∧ d.items.length < 2^32 ∧
    d.items.map List.length = List.replicate d.items.length (width p)

def serialize (d : FrameData) : Octets := d.header ++ d.items.flatten

def parse (p : Path) (raw : Octets) : Option FrameData :=
  if fits p raw.length then
    let widths := List.replicate (entries p raw.length) (width p)
    some ⟨raw.take bindingBytes, splitParts widths (raw.drop bindingBytes)⟩
  else none

variable {p : Path} {raw : Octets} {d e : FrameData}

theorem sumWidths (n w : Nat) : (List.replicate n w).sum = n * w := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem lengthFrame (ok : ValidFrame p d) :
    (serialize d).length = byteCount p d.items.length := by
  rw [serialize,List.length_append,ok.1,List.length_flatten,ok.2.2.2,sumWidths]
  rfl

theorem uniqueFrame (x : ValidFrame p d) (y : ValidFrame p e)
    (eq : serialize d = serialize e) : d = e := by
  have n := lengthUnique ((lengthFrame x).symm.trans
    ((congrArg List.length eq).trans (lengthFrame y)))
  obtain ⟨head,body⟩ := List.append_inj eq (x.1.trans y.1.symm)
  have same := decodeFields (x.2.2.2.trans (by rw [n]; exact y.2.2.2.symm)) body
  cases d
  cases e
  congr

theorem parseOK (h : parse p raw = some d) :
    ValidFrame p d ∧ serialize d = raw ∧ d.items.length = entries p raw.length := by
  unfold parse at h
  split at h
  next yes =>
    obtain ⟨size,positive,bound⟩ := exactSize yes
    have bytes : bindingBytes ≤ raw.length := by rw [byteCount] at size;omega
    obtain ⟨lens,parts⟩ := partitionParts (List.replicate (entries p raw.length) (width p))
      (raw.drop bindingBytes) (by rw [sumWidths,List.length_drop];rw [byteCount] at size;omega)
    have n := congrArg List.length lens
    rw [List.length_map,List.length_replicate] at n
    simp only [Option.some.injEq] at h
    subst d
    exact ⟨⟨by simp [List.length_take,bytes],by simpa only [n] using positive,
      by simpa only [n] using bound,by simpa only [n] using lens⟩,
      by simp only [serialize,parts,List.take_append_drop],n⟩
  next => contradiction

theorem roundTrip (ok : ValidFrame p d) : parse p (serialize d) = some d := by
  have fits' : fits p (serialize d).length = true := by
    rw [lengthFrame ok,accepts]
    exact ⟨ok.2.1,ok.2.2.1⟩
  cases h : parse p (serialize d) with
  | none => simp [parse,fits'] at h
  | some other =>
    obtain ⟨good,eq,_⟩ := parseOK h
    exact congrArg some (uniqueFrame good ok eq)

theorem decodeIff : parse p raw = some d ↔ ValidFrame p d ∧ serialize d = raw :=
  ⟨fun h => ⟨(parseOK h).1,(parseOK h).2.1⟩,fun ⟨ok,eq⟩ => eq ▸ roundTrip ok⟩

end Ghost.RootWire

#print axioms Ghost.RootWire.sumWidths
#print axioms Ghost.RootWire.lengthFrame
#print axioms Ghost.RootWire.uniqueFrame
#print axioms Ghost.RootWire.parseOK
#print axioms Ghost.RootWire.roundTrip
#print axioms Ghost.RootWire.decodeIff
