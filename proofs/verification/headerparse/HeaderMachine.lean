import HeaderReaders

namespace Ghost.HeaderParse

/-- Read at an absolute position in the original slice and retain at most
    fieldCount offsets, even while scanning the rest of a longer list. -/
def nextCursor (cap endPos : Nat) (raw : Bytes) (s : Cursor) : Option Cursor := do
  let (p,_) ← readPart (raw.drop s.pos)
  let (start,next) ← checkedSpan cap s.pos p.prelude.length p.value.length endPos
  some { pos := next, count := s.count+1, nested := s.nested || p.list
         saved := if s.count < fieldCount then s.saved ++ [⟨start,p.value.length⟩] else s.saved }

theorem next_exact {cap : Nat} {before body suffix : Bytes} {s : Cursor}
    (cursor : s.pos = before.length) (bound : before.length + body.length ≤ cap) :
    nextCursor cap (before.length + body.length) (before ++ body ++ suffix) s =
      (readPart body).map (fun pair => advance s pair.1) := by
  rw [← within_exact (suffix:=suffix) bound]
  simp only [nextCursor,readWithin,cursor,List.append_assoc,List.drop_left]
  cases r : readPart (body ++ suffix) with
  | none => rfl
  | some pair =>
    obtain ⟨p,rest⟩ := pair
    cases span : checkedSpan cap before.length p.prelude.length p.value.length
        (before.length + body.length) with
    | none => simp [bind,Option.bind,span]
    | some pair =>
      obtain ⟨start,next⟩ := pair
      obtain ⟨rfl,rfl,_⟩ := (span_exact bound).mp span
      simp [bind,Option.bind,span,advance,cursor,Part.wire,Nat.add_assoc]

theorem next_progress {cap endPos : Nat} {raw : Bytes} {s t : Cursor}
    (bound : endPos ≤ cap) (h : nextCursor cap endPos raw s = some t)
    (count : s.count ≤ s.pos) :
    s.pos < t.pos ∧ t.pos ≤ endPos ∧ t.count = s.count + 1 ∧ t.count ≤ t.pos := by
  cases r : readPart (raw.drop s.pos) with
  | none => simp [nextCursor,r] at h
  | some pair =>
    obtain ⟨p,rest⟩ := pair
    cases span : checkedSpan cap s.pos p.prelude.length p.value.length endPos with
    | none => simp [nextCursor,r,span] at h
    | some pair =>
      obtain ⟨start,next⟩ := pair
      have step := canonical_nonempty (read_sound r).1
      simp only [Part.wire,List.length_append] at step
      obtain ⟨rfl,rfl,inside⟩ := (span_exact bound).mp span
      simp [nextCursor,r,span] at h
      subst t
      simp only
      exact ⟨by omega,inside,True.intro,by omega⟩

def boundedScan (cap endPos : Nat) (raw : Bytes) : Nat → Cursor → Option Cursor
  | 0, s => if s.pos < endPos then none else some s
  | n+1, s =>
    if s.pos < endPos then do
      let next ← nextCursor cap endPos raw s
      boundedScan cap endPos raw n next
    else some s

theorem cursor_exact {cap : Nat} {before body suffix : Bytes} {s : Cursor}
    (fuel : Nat) (cursor : s.pos = before.length) (bound : before.length + body.length ≤ cap) :
    boundedScan cap (before.length + body.length) (before ++ body ++ suffix) fuel s =
      (scan fuel body).map (fun items => items.foldl advance s) := by
  induction fuel generalizing before body s with
  | zero =>
    cases body <;> simp [boundedScan,scan,cursor]
  | succ n ih =>
    cases body with
    | nil => simp [boundedScan,scan,cursor]
    | cons b body =>
      rw [boundedScan,if_pos (by simp [cursor]),next_exact cursor bound,scan]
      cases r : readPart (b :: body) with
      | none => rfl
      | some pair =>
        obtain ⟨p,rest⟩ := pair
        have eq := (read_sound r).2
        have stop : before.length + (b :: body).length = (before ++ p.wire).length + rest.length := by
          simp [eq,Nat.add_assoc]
        have raw : before ++ b :: body ++ suffix = (before ++ p.wire) ++ rest ++ suffix := by
          simp [eq,List.append_assoc]
        have step := ih (before:=before ++ p.wire) (body:=rest) (s:=advance s p)
          (by simp [advance,cursor]) (by rw [← stop]; exact bound)
        simp only [Option.map_some,bind,Option.bind,stop,raw,step]
        cases scan n rest <;> rfl

def machine (cap : Nat) (raw : Bytes) : Option Cursor := do
  let (outer,_) ← readPart raw
  if !outer.list then none
  else
    let stop ← (checkedAdd cap outer.prelude.length outer.value.length).filter
      (fun n => decide (fitsOuter n raw.length))
    boundedScan cap stop raw outer.value.length ⟨outer.prelude.length,0,false,[]⟩

theorem machine_exact {cap : Nat} {raw : Bytes} (bound : raw.length ≤ cap) :
    machine cap raw = (inspect raw).map (fun f => collect f.outer.prelude.length f.items) := by
  cases r : readPart raw with
  | none => simp [machine,inspect,r]
  | some pair =>
    obtain ⟨p,tail⟩ := pair
    have bytes := (read_sound r).2
    have fits : p.prelude.length + p.value.length ≤ raw.length := by
      rw [bytes, Part.wire]
      simp
    have stop := (outer_exact (hdr:=p.prelude.length) (len:=p.value.length)
      (stop:=p.prelude.length+p.value.length) bound).mpr ⟨rfl,fits⟩
    have walk := cursor_exact (before:=p.prelude) (body:=p.value) (suffix:=tail)
      (s:=⟨p.prelude.length,0,false,[]⟩) p.value.length rfl (Nat.le_trans fits bound)
    rw [← show raw = p.prelude ++ p.value ++ tail from bytes] at walk
    cases list : p.list
    · simp [machine,inspect,r,list]
    · simp only [machine,inspect,r,bind,Option.bind,list,Bool.not_true,if_pos,if_neg,
        Bool.false_eq_true,not_false_eq_true,stop,walk,collect]
      cases scan p.value.length p.value <;> rfl

def machineDecode (cap : Nat) (raw : Bytes) : Result (List Bytes) :=
  match machine cap raw with
  | none => .error .rlp
  | some s =>
    if trailing s.pos raw.length then .error .trailing
    else if badCount s.nested s.count then .error .itemCount
    else checkFields (s.saved.map (fun span => span.read raw))

theorem machine_decode {cap : Nat} {raw : Bytes} (bound : raw.length ≤ cap) :
    machineDecode cap raw = decode raw := by
  rw [machineDecode,machine_exact bound,decode]
  cases inspect raw <;> rfl

theorem machine_accepts {cap : Nat} {raw : Bytes} {vs : List Bytes} (bound : raw.length ≤ cap) :
    machineDecode cap raw = .ok vs ↔ Header raw vs := by
  rw [machine_decode bound,decode_exact]

theorem word_independent {raw : Bytes} (bound : raw.length < 2^32) :
    machineDecode (2^32-1) raw = machineDecode (2^64-1) raw := by
  rw [machine_decode (by omega),machine_decode (by omega)]

#print axioms next_exact
#print axioms next_progress
#print axioms cursor_exact
#print axioms machine_exact
#print axioms machine_decode
#print axioms machine_accepts
#print axioms word_independent

end Ghost.HeaderParse
