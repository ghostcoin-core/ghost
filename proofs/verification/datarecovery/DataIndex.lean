import ExtractedData

namespace Ghost.DataRecovery
open Ghost.Recovery

-- The key at the end of BTreeMap.range(..marker) is a deterministic
-- observation of the positions map. No ordering property is needed for
-- the inverse, only the lookup of the same key after removing the entry.
abbrev Positions := Nat → Option Nat
abbrev Predecessor := Positions → Nat → Nat

structure Index where
  markers : List Nat
  purposes : List Nat
  positions : Positions
  links : List Nat

def initial : Index := ⟨[], [], fun k => if k = 0 then some 0 else none, [0]⟩

structure Aligned (s : Index) (xs : Spends) : Prop where
  keys : s.markers = xs.map Prod.fst
  codes : s.purposes = xs.map Prod.snd
  width : s.links.length = xs.length + 1
  sentinel : ∀ m, s.positions m = some 0 ↔ m = 0
  index : ∀ m i, s.positions m = some (i+1) ↔ (xs.map Prod.fst)[i]? = some m

theorem initialAligned : Aligned initial [] := by
  constructor <;> simp [initial]

inductive Fault where
  | zero | duplicate | exhausted
  deriving DecidableEq

def blocked (s : Index) (m : Nat) : Option Fault :=
  if m = 0 then some .zero
  else if (s.positions m).isSome then some .duplicate
  else if full s.links.length then some .exhausted else none

def low (pred : Predecessor) (ps : Positions) (m : Nat) : Nat :=
  (ps (pred ps m)).getD 0

def inserted (pred : Predecessor) (s : Index) (m code : Nat) : Index :=
  let i := low pred s.positions m
  let n := s.links.length
  ⟨s.markers ++ [m], s.purposes ++ [code], fun k => if k = m then some n else s.positions k,
   s.links.set i n ++ [s.links[i]?.getD 0]⟩

def pop (pred : Predecessor) (s : Index) : Index :=
  match s.markers.getLast?, s.links.getLast? with
  | some m, some tail =>
    let ps := fun k => if k = m then none else s.positions k
    ⟨s.markers.dropLast, s.purposes.dropLast, ps, s.links.dropLast.set (low pred ps m) tail⟩
  | _, _ => s

variable {s t u : Index} {xs ys : Spends} {m i code : Nat} {pred : Predecessor}

theorem insertIff : blocked s m = none ↔
    m ≠ 0 ∧ s.positions m = none ∧ s.links.length ≤ 2^40 - 1 := by
  by_cases nz : m = 0 <;> cases e : s.positions m <;> simp [blocked, full, capacity, nz, e]

theorem alignedLow (h : Aligned s xs) (pred : Predecessor) (m : Nat) :
    low pred s.positions m < s.links.length := by
  rw [h.width]
  unfold low
  cases e : s.positions (pred s.positions m) with
  | none => simp
  | some p =>
    cases p with
    | zero => simp
    | succ p =>
      have bound := (List.getElem?_eq_some_iff.mp ((h.index _ _).mp e)).choose
      simpa using bound

theorem extendIndex (h : Aligned s xs) (ok : blocked s m = none) (code : Nat) :
    Aligned (inserted pred s m code) (xs ++ [(m,code)]) := by
  obtain ⟨nz, fresh, _⟩ := insertIff.mp ok
  constructor
  · simp [inserted, h.keys]
  · simp [inserted, h.codes]
  · simp [inserted, h.width]
  · intro k
    by_cases same : k = m
    · simp [inserted, same, nz, h.width]
    · simp [inserted, same, h.sentinel]
  intro k j
  simp only [inserted, h.width, List.map_append, List.map_singleton]
  by_cases before : j < xs.length
  · rw [List.getElem?_append_left (by simpa using before), ← h.index]
    by_cases same : k = m
    · simp [same, fresh, Nat.ne_of_gt before]
    · simp [same]
  rw [List.getElem?_append_right (by simp; omega),List.length_map]
  by_cases last : j = xs.length
  · subst j
    by_cases same : k = m
    · simp [same]
    · simp [same, Ne.symm same, h.index]
  have miss : (xs.map Prod.fst)[j]? = none := by simp; omega
  have long : [m][j-xs.length]? = none := by rw [List.getElem?_eq_none_iff]; simp; omega
  rw [long]
  by_cases same : k = m
  · simp [same,Ne.symm last]
  · simp [same, h.index, miss]

theorem popInserted (h : Aligned s xs) (ok : blocked s m = none) (code : Nat) :
    pop pred (inserted pred s m code) = s := by
  have erase : (fun k => if k = m then none else
      if k = m then some s.links.length else s.positions k) = s.positions := by
    funext k
    by_cases same : k = m <;> simp [same, (insertIff.mp ok).2.1]
  have bound := alignedLow h pred m
  simp only [pop,inserted,List.getLast?_concat,List.dropLast_concat,erase,
    List.getElem?_eq_getElem bound, Option.getD_some,List.set_set,List.set_getElem_self bound]

-- Exactly the successful writes in the callback. A rejected marker is
-- never pushed and subsequent callbacks preserve the first spend error.
inductive Writes (pred : Predecessor) (base : Index) : Spends → Index → Prop where
  | start : Writes pred base [] base
  | step {s xs m p} : Writes pred base xs s → blocked s m = none →
      Writes pred base (xs ++ [(m,p)]) (inserted pred s m p)

theorem composeWrites (a : Writes pred s xs t) (b : Writes pred t ys u) :
    Writes pred s (xs ++ ys) u := by
  induction b with
  | start => simpa
  | step _ ok ih => rw [←List.append_assoc]; exact .step ih ok

theorem writtenIndex (h : Aligned s xs) (steps : Writes pred s ys t) :
    Aligned t (xs ++ ys) := by
  induction steps with
  | start => simpa
  | step _ ok ih => rw [←List.append_assoc]; exact extendIndex ih ok _

theorem lengthAfter (steps : Writes pred s ys t) :
    t.markers.length = s.markers.length + ys.length ∧
    t.purposes.length = s.purposes.length + ys.length := by
  induction steps with
  | start => simp
  | step _ _ ih => simp [inserted, ih, Nat.add_assoc]

def rewindLoop (pred : Predecessor) (keep : Nat) : Nat → Index → Index
  | 0, s => s
  | n+1, s => if pops s.markers.length keep then rewindLoop pred keep n (pop pred s) else s

def rewindTo (pred : Predecessor) (s : Index) (keep : Nat) :=
  rewindLoop pred keep (s.markers.length - keep) s

theorem undoWrites (h : Aligned s xs) (steps : Writes pred s ys t) :
    rewindTo pred t s.purposes.length = s := by
  have sized : s.markers.length = s.purposes.length := by rw [h.codes,h.keys]; simp
  unfold rewindTo
  rw [(lengthAfter steps).1,sized,Nat.add_sub_cancel_left]
  induction steps with
  | start => rfl
  | step earlier ok ih =>
    simp only [List.length_append, List.length_singleton, rewindLoop]
    rw [if_pos, popInserted (writtenIndex h earlier) ok]
    · exact ih
    · simp [pops,inserted,(lengthAfter earlier).1,sized]; omega

theorem selectedWrite (h : Aligned s xs) (checked : Writes pred s ys t)
    (tail : Writes pred t zs u) :
    rewindTo pred u t.purposes.length = t ∧ rewindTo pred u s.purposes.length = s := by
  exact ⟨undoWrites (writtenIndex h checked) tail,undoWrites h (composeWrites checked tail)⟩

structure Attempt where
  index : Index
  failure : Option Fault

def insertAll (pred : Predecessor) (s : Index) : Spends → Attempt
  | [] => ⟨s,none⟩
  | (m,p) :: rest =>
    match blocked s m with
    | some e => ⟨s,some e⟩
    | none => insertAll pred (inserted pred s m p) rest

theorem exactAttempt (pred : Predecessor) (s : Index) (xs : Spends) :
    let a := insertAll pred s xs
    ∃ written, Writes pred s written a.index ∧
      match a.failure with
      | none => xs = written
      | some e => ∃ m p rest, xs = written ++ (m,p) :: rest ∧ blocked a.index m = some e := by
  induction xs generalizing s with
  | nil => exact ⟨[],.start,rfl⟩
  | cons head rest ih =>
    obtain ⟨m,p⟩ := head
    simp only [insertAll]
    cases ok : blocked s m with
    | some e => exact ⟨[],.start,m,p,rest,rfl,ok⟩
    | none =>
      obtain ⟨rows,more,done⟩ := ih (inserted pred s m p)
      refine ⟨[(m,p)] ++ rows, composeWrites (.step .start ok) more, ?_⟩
      cases e : (insertAll pred (inserted pred s m p) rest).failure <;>
        simp only [e,List.cons_append,List.cons.injEq,true_and] at done ⊢
      · exact done
      · exact done

theorem successfulWrites (ok : (insertAll pred s ys).failure = none) :
    Writes pred s ys (insertAll pred s ys).index := by
  obtain ⟨rows,steps,last⟩ := exactAttempt pred s ys
  rw [ok] at last
  cases (show ys = rows from last)
  exact steps

theorem anyAttemptRestores (h : Aligned s xs) (pred : Predecessor) (ys : Spends) :
    rewindTo pred (insertAll pred s ys).index s.purposes.length = s := by
  obtain ⟨_,steps,_⟩ := exactAttempt pred s ys
  exact undoWrites h steps

#print axioms initialAligned
#print axioms insertIff
#print axioms alignedLow
#print axioms extendIndex
#print axioms popInserted
#print axioms composeWrites
#print axioms writtenIndex
#print axioms lengthAfter
#print axioms undoWrites
#print axioms selectedWrite
#print axioms exactAttempt
#print axioms successfulWrites
#print axioms anyAttemptRestores

end Ghost.DataRecovery
