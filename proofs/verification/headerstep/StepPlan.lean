import StepSerial

namespace Ghost.HeaderStep

open Ghost.HeaderParse

/-- The virtual held list adds the pending run in reverse submission order
    to support the two duplicate checks without mutating the real store. -/
def stopBefore (c : Inputs) (seed : Nat) (held : Held) (p : Block) (h : Parsed) :=
  decide (unrelated (parent h) p.id ∨ changedSeed (c.seed h.fields.number) seed ∨
          (lookup held (name h)).isSome = true)

def gather (c : Inputs) (seed : Nat) (held : Held) (p : Block) : List Parsed → List Job
  | [] => []
  | h :: hs =>
    if stopBefore c seed held p h then []
    else
      match extension c p h with
      | .error _ => []
      | .ok total =>
        let b := child p h total
        ⟨h,b⟩ :: (if ahead c h.fields.timestamp then [] else gather c seed (b::held) b hs)

def plan (c : Inputs) (workers : Nat) (held : Held) (hs : List Parsed) : List Job :=
  if shortInput hs.length workers then []
  else
    match hs.head? with
    | none => []
    | some first =>
      match lookup held (parent first) with
      | none => []
      | some p => gather c (c.seed first.fields.number) held p (hs.take batchLimit)

inductive Prepared (c : Inputs) (seed : Nat) : Held → List Job → Prop where
  | nil (held : Held) : Prepared c seed held []
  | cons {held : Held} {h : Parsed} {p : Block} {total : Nat} {jobs : List Job}
      (fresh : lookup held (name h) = none)
      (found : lookup held (parent h) = some p)
      (ok : extension c p h = .ok total)
      (epoch : c.seed h.fields.number = seed)
      (clock : ahead c h.fields.timestamp → jobs = [])
      (tail : Prepared c seed (child p h total :: held) jobs) :
      Prepared c seed held (⟨h,child p h total⟩ :: jobs)

theorem duplicate_checks (pending prior : Held) (id : Nat) :
    (lookup (pending ++ prior) id).isSome =
      ((lookup prior id).isSome || pending.any (fun b => b.id == id)) := by
  induction pending with
  | nil => simp
  | cons b pending ih =>
    rw [List.cons_append,lookup_cons,List.any_cons]
    by_cases eq : b.id = id
    · simp [eq]
    · have no : (b.id == id) = false := by simpa using eq
      simp [eq,ih,no]

theorem before_exact {c : Inputs} {seed : Nat} {held : Held} {p : Block} {h : Parsed} :
    stopBefore c seed held p h = false ↔
    parent h = p.id ∧ c.seed h.fields.number = seed ∧ lookup held (name h) = none := by
  simp [stopBefore,unrelated,changedSeed]

theorem gathered {c : Inputs} {seed : Nat} {held : Held} {p : Block} {hs : List Parsed}
    (parentIn : lookup held p.id = some p) : Prepared c seed held (gather c seed held p hs) := by
  induction hs generalizing held p with
  | nil => exact .nil held
  | cons h hs ih =>
    rw [gather]
    cases stop : stopBefore c seed held p h with
    | true => exact .nil held
    | false =>
      obtain ⟨link,epoch,fresh⟩ := before_exact.mp stop
      cases ext : extension c p h with
      | error => exact .nil held
      | ok total =>
        have found : lookup held (parent h) = some p := link ▸ parentIn
        simp only [Bool.false_eq_true,if_false]
        refine .cons fresh found ext epoch (fun ahead => if_pos ahead) ?_
        split
        · exact .nil _
        · exact ih (lookup_current _ _)

theorem planned (c : Inputs) (workers : Nat) (held : Held) (hs : List Parsed) :
    ∃ seed, Prepared c seed held (plan c workers held hs) := by
  unfold plan
  split
  · exact ⟨0,.nil _⟩
  · cases hs with
    | nil => exact ⟨0,.nil _⟩
    | cons first rest =>
      simp only [List.head?_cons]
      cases found : lookup held (parent first) with
      | none => exact ⟨0,.nil _⟩
      | some p =>
        exact ⟨_,gathered (by rw [lookup_id found]; exact found)⟩

theorem gathered_prefix (c : Inputs) (seed : Nat) (held : Held) (p : Block) (hs : List Parsed) :
    ∃ tail, hs = (gather c seed held p hs).map Job.header ++ tail := by
  induction hs generalizing held p with
  | nil => exact ⟨[],rfl⟩
  | cons h hs ih =>
    rw [gather]
    split
    · exact ⟨_,rfl⟩
    · cases extension c p h with
      | error => exact ⟨_,rfl⟩
      | ok total =>
        dsimp only
        split
        · exact ⟨hs,rfl⟩
        · obtain ⟨tail,eq⟩ := ih (child p h total :: held) (child p h total)
          exact ⟨tail,congrArg (h :: ·) eq⟩

theorem planned_prefix (c : Inputs) (workers : Nat) (held : Held) (hs : List Parsed) :
    let jobs := plan c workers held hs
    hs = jobs.map Job.header ++ hs.drop jobs.length ∧ jobs.length ≤ 8 ∧ jobs.length ≤ hs.length := by
  have partialJobs : ∃ tail, hs.take batchLimit = (plan c workers held hs).map Job.header ++ tail := by
    unfold plan
    repeat' split
    all_goals first | exact ⟨_,rfl⟩ | exact gathered_prefix _ _ _ _ _
  obtain ⟨tail,eq⟩ := partialJobs
  have h := congrArg List.length eq
  simp only [List.length_take,List.length_append,List.length_map] at h
  have lim : batchLimit = 8 := rfl
  have full := List.take_append_drop batchLimit hs
  rw [eq,List.append_assoc] at full
  have back := congrArg (List.drop (plan c workers held hs).length) full
  have dep : (plan c workers held hs).length =
      ((plan c workers held hs).map Job.header).length := by simp
  rw [dep,List.drop_left,List.length_map] at back
  exact ⟨by rw [← back]; exact full.symm,by omega,by omega⟩

theorem no_group {c : Inputs} {workers : Nat} {held : Held} {hs : List Parsed}
    (few : hs.length < 2 ∨ workers < 2) : plan c workers held hs = [] := by
  rw [plan,if_pos few]

#print axioms duplicate_checks
#print axioms before_exact
#print axioms gathered
#print axioms planned
#print axioms gathered_prefix
#print axioms planned_prefix
#print axioms no_group

end Ghost.HeaderStep
