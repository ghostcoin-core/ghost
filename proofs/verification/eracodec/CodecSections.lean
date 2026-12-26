import CodecReset

namespace Ghost.EraCodec

-- Each successful read supplies a bounded section and the payload
-- length reported by e2store. Lengths exclude the section header.
inductive Answer where
  | failed (e : Fault)
  | found (src size : Nat)
  deriving DecidableEq

abbrev Read := Nat → Int → Answer

structure Capture where
  trace : List (Nat × Int)
  parts : List Nat
  error : Option Fault
  deriving DecidableEq

def scan (read : Read) (off : Int) : List Nat → Capture
  | [] => ⟨[], [], none⟩
  | tag::tags =>
    match read tag off with
    | .failed e => ⟨[(tag,off)], [], some e⟩
    | .found src size =>
      let rest := scan read (successor off size) tags
      ⟨(tag,off)::rest.trace, src::rest.parts, rest.error⟩

theorem complete (read : Read) (tags : List Nat) (off : Int)
    (ok : (scan read off tags).error = none) :
    (scan read off tags).trace.map Prod.fst = tags ∧
    (scan read off tags).parts.length = tags.length := by
  induction tags generalizing off with
  | nil => simp [scan]
  | cons tag tags ih =>
    cases h : read tag off with
    | failed e => simp [scan,h] at ok
    | found src size =>
      simp only [scan, h] at ok
      obtain ⟨order,len⟩ := ih _ ok
      simp [scan,h,order,len]

theorem stopped (read : Read) (tags : List Nat) (off : Int) (e : Fault)
    (bad : (scan read off tags).error = some e) :
    ((scan read off tags).trace.map Prod.fst).IsPrefix tags ∧
    (scan read off tags).trace.length = (scan read off tags).parts.length + 1 := by
  induction tags generalizing off with
  | nil => simp [scan] at bad
  | cons tag tags ih =>
    cases h : read tag off with
    | failed e => simp [scan,h]
    | found src size =>
      simp only [scan, h] at bad
      obtain ⟨⟨suffix,pre⟩,len⟩ := ih _ bad
      constructor
      · exact ⟨suffix, by simp [scan,h,pre]⟩
      · simp [scan,h,len]

-- Fixed order in the original one-reader-per-section iterator.
def direct (read : Read) (i : Int) : Capture :=
  match read 3 i with
  | .failed e => ⟨[(3,i)], [], some e⟩
  | .found h nh =>
    let j := i + (8 + nh : Nat)
    match read 4 j with
    | .failed e => ⟨[(3,i),(4,j)], [h], some e⟩
    | .found b nb =>
      let k := j + (8 + nb : Nat)
      match read 5 k with
      | .failed e => ⟨[(3,i),(4,j),(5,k)], [h,b], some e⟩
      | .found r nr =>
        let l := k + (8 + nr : Nat)
        match read 6 l with
        | .failed e => ⟨[(3,i),(4,j),(5,k),(6,l)], [h,b,r], some e⟩
        | .found d _ => ⟨[(3,i),(4,j),(5,k),(6,l)], [h,b,r,d], none⟩

theorem sameSections (read : Read) (off : Int) : scan read off fields = direct read off := by
  simp only [fields,scan,successor,sectionHeader,direct]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem exactRecord (read : Read) (off : Int) (ok : (scan read off fields).error = none) :
    (scan read off fields).trace.map Prod.fst = [3,4,5,6] ∧
    (scan read off fields).parts.length = 4 := complete read fields off ok

theorem haltAtError (read : Read) (off : Int) (e : Fault)
    (bad : (scan read off fields).error = some e) :
    (scan read off fields).parts.length < 4 := by
  obtain ⟨starts,len⟩ := stopped read fields off e bad
  have short := starts.length_le
  rw [List.length_map,len] at short
  change (scan read off fields).parts.length + 1 ≤ 4 at short
  omega

#print axioms complete
#print axioms stopped
#print axioms sameSections
#print axioms exactRecord
#print axioms haltAtError

end Ghost.EraCodec
