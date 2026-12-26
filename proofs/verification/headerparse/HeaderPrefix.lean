import HeaderInteger

namespace Ghost.HeaderParse

/-- Shape of one complete item. A list payload is a byte slice here. Only the
    outer header list gets a second pass over its children. -/
inductive Canonical : Part → Prop where
  | atom {b : UInt8} (small : b.toNat < 128) : Canonical ⟨false, [], [b]⟩
  | direct {list : Bool} {tag : UInt8} {v : Bytes}
      (len : v.length < 56) (label : tag.toNat = (if list then 192 else 128) + v.length)
      (plain : ¬(list = false ∧ v.length = 1 ∧ (v.headD 0).toNat < 128)) :
      Canonical ⟨list, [tag], v⟩
  | long {list : Bool} {tag : UInt8} {ds v : Bytes}
      (label : tag.toNat = (if list then 247 else 183) + ds.length)
      (size : 1 ≤ ds.length ∧ ds.length ≤ 4) (first : Minimal ds)
      (wide : 56 ≤ v.length) (length : integer ds = v.length) :
      Canonical ⟨list, tag :: ds, v⟩

def splitN (n : Nat) (xs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

theorem split_exact {n : Nat} {xs value rest : Bytes} :
    splitN n xs = some (value, rest) ↔ xs = value ++ rest ∧ value.length = n := by
  unfold splitN
  constructor
  · split
    · next h =>
      simp only [Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      simp [Nat.min_eq_left h]
    · simp
  · rintro ⟨rfl, rfl⟩
    simp

def readPart : Bytes → Option (Part × Bytes)
  | [] => none
  | b :: tail =>
    let tag := b.toNat
    let k := isList tag
    if literal tag then some (⟨false, [], [b]⟩, tail)
    else if short k tag then do
      let (v, rest) ← splitN (tag - base k) tail
      if redundant k v.length (v.headD 0).toNat then none
      else some (⟨k, [b], v⟩, rest)
    else do
      let (ds, more) ← splitN (tag - longTag k) tail
      if invalidLength (ds.headD 0).toNat ds.length then none
      else if tooSmall (integer ds) then none
      else
        let (v, rest) ← splitN (integer ds) more
        some (⟨k, b :: ds, v⟩, rest)

theorem digit_nonzero {ds : Bytes} (h : 1 ≤ ds.length) :
    Minimal ds ↔ (ds.headD 0).toNat ≠ 0 := by
  cases ds with
  | nil => simp at h
  | cons x xs =>
    have z : x.toNat = 0 ↔ x = 0 := @UInt8.toNat_inj x 0
    simp [Minimal, z]

theorem short_shape {b : UInt8} {v : Bytes} (notAtom : ¬literal b.toNat)
    (direct : short (isList b.toNat) b.toNat)
    (len : v.length = b.toNat - base (isList b.toNat)) :
    v.length < 56 ∧ b.toNat = (if isList b.toNat then 192 else 128) + v.length := by
  simp only [literal, short, base, longTag, isList, decide_eq_true_eq] at *
  by_cases test : 191 < b.toNat
  · simp only [if_pos test] at *; omega
  · simp only [if_neg test] at *; omega

theorem long_shape {b : UInt8} {ds : Bytes} (large : ¬short (isList b.toNat) b.toNat)
    (len : ds.length = b.toNat - longTag (isList b.toNat)) :
    1 ≤ ds.length ∧ ds.length ≤ 8 ∧
      b.toNat = (if isList b.toNat then 247 else 183) + ds.length := by
  have := b.toNat_lt
  simp only [short, longTag, isList, decide_eq_true_eq] at *
  by_cases test : 191 < b.toNat
  · simp only [if_pos test] at *; omega
  · simp only [if_neg test] at *; omega

theorem read_sound {xs rest : Bytes} {p : Part} (h : readPart xs = some (p, rest)) :
    Canonical p ∧ xs = p.wire ++ rest := by
  cases xs with
  | nil => simp [readPart] at h
  | cons b tail =>
    simp only [readPart] at h
    split at h
    · next atom =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨.atom (by unfold literal at atom; omega), rfl⟩
    · next notAtom =>
      split at h
      · next small =>
        cases eq : splitN (b.toNat - base (isList b.toNat)) tail with
        | none => simp [eq] at h
        | some pair =>
          obtain ⟨v, r⟩ := pair
          simp [eq] at h
          obtain ⟨plain,rfl,rfl⟩ := h
          obtain ⟨rfl,len⟩ := split_exact.mp eq
          have sh := short_shape notAtom small len
          exact ⟨.direct sh.1 sh.2 (by simpa using plain), rfl⟩
      · next large =>
        cases eq : splitN (b.toNat - longTag (isList b.toNat)) tail with
        | none => simp [eq] at h
        | some pair =>
          obtain ⟨ds, more⟩ := pair
          cases e : splitN (integer ds) more with
          | none => simp [eq, e] at h
          | some pair =>
            obtain ⟨v, r⟩ := pair
            simp [eq, e] at h
            obtain ⟨ok,wide,rfl,rfl⟩ := h
            obtain ⟨rfl,digits⟩ := split_exact.mp eq
            obtain ⟨rfl,len⟩ := split_exact.mp e
            have sh := long_shape large digits
            refine ⟨.long sh.2.2 ⟨sh.1,ok.2⟩ ((digit_nonzero sh.1).mpr (by simpa using ok.1)) ?_ len.symm, ?_⟩
            · omega
            · simp [Part.wire]

theorem direct_label {k : Bool} {n tag : Nat} (h : n < 56)
    (eq : tag = (if k then 192 else 128) + n) :
    ¬literal tag ∧ isList tag = k ∧ short k tag ∧ n = tag - base k := by
  cases k <;> simp [literal, isList, short, longTag, base] at * <;> omega

theorem long_label {k : Bool} {n tag : Nat} (h : 1 ≤ n ∧ n ≤ 4)
    (eq : tag = (if k then 247 else 183) + n) :
    ¬literal tag ∧ isList tag = k ∧ ¬short k tag ∧ n = tag - longTag k := by
  cases k <;> simp [literal, isList, short, longTag] at * <;> omega

theorem read_complete {p : Part} (h : Canonical p) (rest : Bytes) :
    readPart (p.wire ++ rest) = some (p, rest) := by
  cases h with
  | atom small =>
    simp only [Part.wire, List.nil_append, List.cons_append, readPart]
    rw [if_pos (by unfold literal; omega)]
  | @direct k b v len label plain =>
    obtain ⟨notAtom,kind,direct,size⟩ := direct_label len label
    have found : splitN (b.toNat - base k) (v ++ rest) = some (v, rest) :=
      split_exact.mpr ⟨rfl,size⟩
    simp only [Part.wire, List.cons_append, List.nil_append, readPart, if_neg notAtom,
      kind, if_pos direct, found, bind, Option.bind, redundant, if_neg plain]
  | @long k b ds v label size first wide len =>
    obtain ⟨notAtom,kind,large,width⟩ := long_label size label
    have found : splitN (b.toNat - longTag k) (ds ++ (v ++ rest)) = some (ds, v ++ rest) :=
      split_exact.mpr ⟨rfl,width⟩
    have payload : splitN (integer ds) (v ++ rest) = some (v, rest) :=
      split_exact.mpr ⟨rfl,len.symm⟩
    have ok : ¬invalidLength (ds.headD 0).toNat ds.length :=
      not_or_intro ((digit_nonzero size.1).mp first) (Nat.not_lt_of_le size.2)
    have enough : ¬tooSmall (integer ds) := by unfold tooSmall; omega
    simp only [Part.wire, List.cons_append, List.append_assoc, readPart, if_neg notAtom,
      kind, if_neg large, found, bind, Option.bind, if_neg ok, if_neg enough, payload]

theorem read_exact {xs rest : Bytes} {p : Part} :
    readPart xs = some (p, rest) ↔ Canonical p ∧ xs = p.wire ++ rest := by
  constructor
  · exact read_sound
  · rintro ⟨h,rfl⟩
    exact read_complete h rest

theorem canonical_nonempty {p : Part} (h : Canonical p) : 0 < p.wire.length := by
  cases h <;> simp [Part.wire]

theorem canonical_size {p : Part} (h : Canonical p) :
    p.prelude.length ≤ 5 ∧ p.value.length < 2^32 := by
  cases h with
  | atom => simp
  | direct len _ _ => simp; omega
  | long _ size _ _ length =>
    have := length_fits size.2
    simp; omega

theorem canonical_unique {p q : Part} (hp : Canonical p) (hq : Canonical q)
    (kind : p.list = q.list) (contents : p.value = q.value) : p = q := by
  cases hp <;> cases hq <;> simp only at kind contents <;> subst_vars <;>
    simp_all only [List.cons.injEq, Part.mk.injEq, List.length_cons, List.length_nil, List.headD_cons,
      true_and, and_true, not_true_eq_false, reduceCtorEq] <;> try omega
  · exact UInt8.toNat_inj.mp (by omega)
  · rename_i tag ds size first k other ys v right bound second len left wide length
    have eq := canonical_integer_unique first second (length.trans len.symm)
    subst ys
    exact ⟨UInt8.toNat_inj.mp (by omega),rfl⟩

#print axioms split_exact
#print axioms digit_nonzero
#print axioms short_shape
#print axioms long_shape
#print axioms read_sound
#print axioms direct_label
#print axioms long_label
#print axioms read_complete
#print axioms read_exact
#print axioms canonical_nonempty
#print axioms canonical_size
#print axioms canonical_unique

end Ghost.HeaderParse
