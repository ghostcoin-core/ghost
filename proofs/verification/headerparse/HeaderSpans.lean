import HeaderPrefix

namespace Ghost.HeaderParse

def checkedAdd (cap a b : Nat) : Option Nat :=
  if a + b ≤ cap then some (a + b) else none

def checkedSpan (cap cursor hdr len endPos : Nat) : Option (Nat × Nat) := do
  let start ← checkedAdd cap cursor hdr
  let next ← checkedAdd cap start len
  if fitsEnd next endPos then some (start,next) else none

theorem span_exact {cap cursor hdr len endPos start next : Nat} (h : endPos ≤ cap) :
    checkedSpan cap cursor hdr len endPos = some (start, next) ↔
      start = cursor + hdr ∧ next = start + len ∧ next ≤ endPos := by
  unfold checkedSpan checkedAdd fitsEnd
  split
  · by_cases fits : cursor + hdr + len ≤ cap <;> simp [bind, Option.bind, fits] <;> omega
  · simp; omega

theorem outer_exact {cap hdr len total stop : Nat} (h : total ≤ cap) :
    (checkedAdd cap hdr len).filter (fun n => decide (fitsOuter n total)) = some stop ↔
      stop = hdr + len ∧ stop ≤ total := by
  unfold checkedAdd
  split <;> simp [Option.filter,fitsOuter] <;> omega

-- The longest possible length-of-length is eight before the four-byte
-- acceptance check. Rust slices have at most isize::MAX bytes.
theorem prefix_arithmetic {cap total cursor size : Nat} (word : 16 ≤ cap)
    (slice : total ≤ cap / 2) (pos : cursor < total) (width : size ≤ 8) :
    cursor + 1 + size ≤ cap := by omega

/-- Read from the full input at the current cursor, then enforce the enclosing
    boundary before using the payload. The prefix may see trailing bytes. -/
def readWithin (cap cursor : Nat) (body suffix : Bytes) : Option (Part × Bytes) := do
  let (p, _) ← readPart (body ++ suffix)
  let (_, next) ← checkedSpan cap cursor p.prelude.length p.value.length (cursor + body.length)
  some (p, body.drop (next - cursor))

theorem within_exact {cap cursor : Nat} {body suffix : Bytes}
    (bound : cursor + body.length ≤ cap) :
    readWithin cap cursor body suffix = readPart body := by
  apply Option.ext
  rintro ⟨p,rest⟩
  constructor
  · intro h
    unfold readWithin at h
    cases read : readPart (body ++ suffix) with
    | none => simp [read] at h
    | some pair =>
      obtain ⟨item,remaining⟩ := pair
      cases span : checkedSpan cap cursor item.prelude.length item.value.length
          (cursor + body.length) with
      | none => simp [read,span] at h
      | some pair =>
        obtain ⟨start,next⟩ := pair
        simp [read,span] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨rfl,rfl,inside⟩ := (span_exact bound).mp span
        obtain ⟨good,full⟩ := read_sound read
        have fits : item.wire.length ≤ body.length := by
          simp [Part.wire]
          omega
        have a := congrArg (List.take item.wire.length) full
        rw [List.take_append_of_le_length fits, List.take_left] at a
        apply read_exact.mpr
        refine ⟨good,?_⟩
        rw [show cursor + item.prelude.length + item.value.length - cursor =
          item.wire.length by simp [Part.wire]; omega]
        exact (List.take_append_drop item.wire.length body).symm.trans
          (congrArg (fun b => b ++ body.drop item.wire.length) a)
  · intro h
    obtain ⟨good,rfl⟩ := read_sound h
    have full := read_complete good (rest ++ suffix)
    have span : checkedSpan cap cursor p.prelude.length p.value.length
        (cursor + (p.wire ++ rest).length) =
        some (cursor + p.prelude.length, cursor + p.wire.length) := by
      apply (span_exact bound).mpr
      simp [Part.wire, Nat.add_assoc]
    unfold readWithin
    simp only [List.append_assoc, full, bind, Option.bind, span, Nat.add_sub_cancel_left,
      List.drop_left]

#print axioms span_exact
#print axioms outer_exact
#print axioms prefix_arithmetic
#print axioms within_exact

end Ghost.HeaderParse
