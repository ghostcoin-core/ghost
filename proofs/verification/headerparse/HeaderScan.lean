import HeaderSpans

namespace Ghost.HeaderParse

def flatten : List Part → Bytes
  | [] => []
  | p :: ps => p.wire ++ flatten ps

def Framed (ps : List Part) := ∀ p ∈ ps, Canonical p

theorem framed_length {ps : List Part} (h : Framed ps) : ps.length ≤ (flatten ps).length := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have one := canonical_nonempty (h p (by simp))
    have all := ih (fun q mem => h q (by simp [mem]))
    simp only [flatten, List.length_cons, List.length_append]
    omega

/-- The fuel counts bytes still available, which is enough for the complete scan
    even when all children are single bytes. -/
def scan : Nat → Bytes → Option (List Part)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, b :: body => do
    let (p, rest) ← readPart (b :: body)
    let ps ← scan n rest
    some (p :: ps)

theorem scan_empty (n : Nat) : scan n [] = some [] := by cases n <;> rfl

theorem scan_sound {fuel : Nat} {body : Bytes} {items : List Part}
    (h : scan fuel body = some items) :
    Framed items ∧ body = flatten items ∧ items.length ≤ fuel := by
  induction fuel generalizing body items with
  | zero =>
    cases body <;> simp [scan] at h
    subst items
    simp [Framed, flatten]
  | succ n ih =>
    cases body with
    | nil =>
      rw [scan_empty] at h
      injection h
      subst items
      simp [Framed,flatten]
    | cons b body =>
      cases r : readPart (b :: body) with
      | none => simp [scan,r] at h
      | some pair =>
        obtain ⟨p,rest⟩ := pair
        cases s : scan n rest with
        | none => simp [scan,r,s] at h
        | some ps =>
          simp [scan,r,s] at h
          subst items
          obtain ⟨good,eq⟩ := read_sound r
          obtain ⟨all,rfl,bound⟩ := ih s
          simp [Framed] at all
          exact ⟨by simpa [Framed,good] using all,eq,by simpa using bound⟩

theorem scan_complete {fuel : Nat} {items : List Part}
    (framed : Framed items) (h : items.length ≤ fuel) :
    scan fuel (flatten items) = some items := by
  induction items generalizing fuel with
  | nil => exact scan_empty fuel
  | cons p ps ih =>
    cases fuel with
    | zero => simp at h
    | succ n =>
      have good := framed p (by simp)
      have read := read_complete good (flatten ps)
      have more := ih (fun q mem => framed q (by simp [mem])) (by simpa using h)
      rw [flatten]
      cases r : p.wire ++ flatten ps with
      | nil => rw [r] at read; contradiction
      | cons b body =>
        rw [r] at read
        simp [scan,read,more]

theorem scan_exact {body : Bytes} {items : List Part} :
    scan body.length body = some items ↔ Framed items ∧ body = flatten items := by
  constructor
  · intro h
    exact ⟨(scan_sound h).1,(scan_sound h).2.1⟩
  · rintro ⟨framed,rfl⟩
    exact scan_complete framed (framed_length framed)

theorem scan_failure {body : Bytes} :
    scan body.length body = none ↔ ¬∃ items, Framed items ∧ body = flatten items := by
  simp only [← scan_exact]
  cases scan body.length body <;> simp

theorem scan_unique {ps qs : List Part} (hp : Framed ps) (hq : Framed qs)
    (wire : flatten ps = flatten qs) : ps = qs := by
  have one := scan_complete hp (framed_length hp)
  rw [wire, scan_complete hq (framed_length hq)] at one
  exact (Option.some.inj one).symm

def positions : Nat → List Part → List Span
  | _, [] => []
  | start, p :: ps =>
    ⟨start + p.prelude.length, p.value.length⟩ :: positions (start + p.wire.length) ps

theorem position_count (start : Nat) (ps : List Part) :
    (positions start ps).length = ps.length := by
  induction ps generalizing start <;> simp [positions, *]

theorem read_positions (before after : Bytes) (ps : List Part) :
    (positions before.length ps).map (fun s => s.read (before ++ flatten ps ++ after)) =
    ps.map Part.value := by
  induction ps generalizing before with
  | nil => rfl
  | cons p ps ih =>
    have more := ih (before ++ p.wire)
    rw [List.length_append, List.append_assoc before] at more
    rw [positions, List.map_cons, List.map_cons, flatten, more]
    congr 1
    simp only [Span.read, Part.wire, ← List.append_assoc, ← List.length_append]
    simp [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le]

structure Cursor where
  pos : Nat
  count : Nat
  nested : Bool
  saved : List Span
  deriving DecidableEq

def advance (s : Cursor) (p : Part) : Cursor :=
  { pos := s.pos + p.wire.length
    count := s.count + 1
    nested := s.nested || p.list
    saved := if s.count < fieldCount then
      s.saved ++ [⟨s.pos + p.prelude.length,p.value.length⟩] else s.saved }

theorem advance_all (items : List Part) (s : Cursor) :
    items.foldl advance s =
      ⟨s.pos + (flatten items).length,
       s.count + items.length,
       s.nested || items.any Part.list,
       s.saved ++ (positions s.pos items).take (fieldCount - s.count)⟩ := by
  induction items generalizing s with
  | nil => simp [flatten,positions]
  | cons p ps ih =>
    rw [List.foldl_cons,ih]
    simp only [advance, flatten, List.length_append, List.length_cons, List.any_cons,
      Bool.or_assoc, Nat.add_assoc, positions]
    rw [Nat.add_comm 1 ps.length]
    by_cases h : s.count < fieldCount
    · have k : fieldCount - s.count = (fieldCount - (s.count + 1)) + 1 := by omega
      simp [h,k]
    · have k : fieldCount - s.count = 0 := by omega
      have l : fieldCount - (s.count+1) = 0 := by omega
      simp [h,k,l]

def collect (start : Nat) (items : List Part) :=
  items.foldl advance ⟨start,0,false,[]⟩

theorem collect_exact (start : Nat) (ps : List Part) :
    collect start ps =
      ⟨start + (flatten ps).length,ps.length,ps.any Part.list,
        (positions start ps).take fieldCount⟩ := by simp [collect,advance_all]

theorem bounded_records (start : Nat) (ps : List Part) :
    (collect start ps).saved.length = min fieldCount ps.length := by
  simp [collect_exact,position_count]

theorem saved_values (before after : Bytes) (ps : List Part) :
    (collect before.length ps).saved.map (fun s => s.read (before ++ flatten ps ++ after)) =
      (ps.map Part.value).take fieldCount := by
  simp only [collect_exact,List.map_take,read_positions]

#print axioms framed_length
#print axioms scan_empty
#print axioms scan_sound
#print axioms scan_complete
#print axioms scan_exact
#print axioms scan_failure
#print axioms scan_unique
#print axioms position_count
#print axioms read_positions
#print axioms advance_all
#print axioms collect_exact
#print axioms bounded_records
#print axioms saved_values

end Ghost.HeaderParse
