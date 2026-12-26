import TotalGuard

namespace Ghost.TotalWords

abbrev Byte := Fin 256

def eight (b : Octets) : List Byte :=
  [b.b0,b.b1,b.b2,b.b3,b.b4,b.b5,b.b6,b.b7]

def chunk (bs : List Byte) : Octets :=
  ⟨bs[0]?.getD 0, bs[1]?.getD 0, bs[2]?.getD 0, bs[3]?.getD 0,
   bs[4]?.getD 0, bs[5]?.getD 0, bs[6]?.getD 0, bs[7]?.getD 0⟩

def wire (x : StorageWord) : List Byte :=
  eight x.first ++ (eight x.second ++ (eight x.third ++ eight x.fourth))

def group (bs : List Byte) : StorageWord :=
  ⟨chunk bs, chunk (bs.drop 8), chunk (bs.drop 16), chunk (bs.drop 24)⟩

def parse (bs : List Byte) : Option Counter :=
  if bs.length = 32 then readAmount (group bs) else none

theorem headEight (bs : List Byte) (h : 8 ≤ bs.length) :
    eight (chunk bs) ++ bs.drop 8 = bs := by
  obtain ⟨a,b,c,d,e,f,g,i,t,rfl⟩ : ∃ a b c d e f g i t, bs = a::b::c::d::e::f::g::i::t := by
    iterate 8
      cases bs
      · simp at h
      rename_i _ bs
    exact ⟨_,_,_,_,_,_,_,_,_,rfl⟩
  rfl

theorem wireLength (x : StorageWord) : (wire x).length = 32 := by
  simp [wire, eight]

theorem groupWire (x : StorageWord) : group (wire x) = x := by
  rfl

theorem wireGroup (bs : List Byte) (h : bs.length = 32) : wire (group bs) = bs := by
  have b := headEight (bs.drop 8) (by simp [h])
  have c := headEight (bs.drop 16) (by simp [h])
  have d := headEight (bs.drop 24) (by simp [h])
  have e : bs.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
  simp only [List.drop_drop, Nat.reduceAdd, e, List.append_nil] at b c d
  simp only [wire, group]
  rw [d, c, b, headEight bs (by omega)]

theorem acceptedWire (bs : List Byte) (v : Counter) :
    parse bs = some v ↔ value v < 2^96 ∧ bs = wire (bytes32 v) := by
  constructor
  · intro ok
    unfold parse at ok
    split at ok
    · rename_i len
      obtain ⟨bound,source⟩ := (readExact _ _).mp ok
      exact ⟨bound, (wireGroup bs len).symm.trans (congrArg wire source)⟩
    · cases ok
  · rintro ⟨bound,rfl⟩
    rw [parse, if_pos (wireLength _), groupWire]
    exact (readExact _ _).mpr ⟨bound,rfl⟩

theorem wrongLength (bs : List Byte) (h : bs.length ≠ 32) : parse bs = none := by
  simp [parse, h]

theorem rejectedWire (bs : List Byte) :
    parse bs = none ↔ bs.length ≠ 32 ∨ 2^96 ≤ bigValue (group bs) := by
  by_cases h : bs.length = 32
  · simp [parse, h, readLimit]
  · simp [wrongLength bs h, h]

theorem canonicalBytes {a b : List Byte} {x : Counter}
    (p : parse a = some x) (q : parse b = some x) : a = b :=
  ((acceptedWire a x).mp p).2.trans ((acceptedWire b x).mp q).2.symm

theorem acceptedCost (a f : List Byte) (out fee : Counter)
    (ao : parse a = some out) (af : parse f = some fee) :
    value (need out fee) = value out + value fee ∧ value (need out fee) < 2^97 := by
  have ow := ((acceptedWire _ _).mp ao).1
  have fw := ((acceptedWire _ _).mp af).1
  exact ⟨needExact _ _ ow fw, by rw [needExact _ _ ow fw]; omega⟩

theorem allSmall (n : Nat) (h : n < 2^96) :
    ∃ bs v, parse bs = some v ∧ value v = n := by
  have fits : n < limit := by unfold limit; omega
  have same : value (words n) = n := by
    simp [valueWords, Nat.mod_eq_of_lt fits]
  exact ⟨wire (bytes32 (words n)), words n, (acceptedWire _ _).mpr
    ⟨by rw [same]; exact h,rfl⟩, same⟩

theorem uniqueWire {a b : List Byte} {x y : Counter}
    (p : parse a = some x) (q : parse b = some y) (v : value x = value y) : a = b := by
  cases sameValue v
  exact canonicalBytes p q

#print axioms headEight
#print axioms wireLength
#print axioms groupWire
#print axioms wireGroup
#print axioms acceptedWire
#print axioms wrongLength
#print axioms rejectedWire
#print axioms canonicalBytes
#print axioms acceptedCost
#print axioms allSmall
#print axioms uniqueWire

end Ghost.TotalWords
