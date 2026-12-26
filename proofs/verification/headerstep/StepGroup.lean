import StepPlan

namespace Ghost.HeaderStep

open Ghost.HeaderParse

-- A continuation is reached only when every entry in this segment succeeds.
def segment (c : Inputs) (s : State) (k : State → Trace) : List Parsed → Trace
  | [] => k s
  | h :: hs => proceed s (add c regular s h) (fun next => segment c next k hs)

def applyChecks (c : Inputs) (s : State) (k : State → Trace) :
    List (Job × Option Fault) → Trace
  | [] => k s
  | (j,error) :: rest =>
    proceed s (complete c s j.block error) (fun next => applyChecks c next k rest)

def checks (c : Inputs) (key : Nat) (jobs : List Job) :=
  jobs.map (fun j => verify c j.header key)

def flush (c : Inputs) (s : State) (k : State → Trace) (jobs : List Job) : Trace :=
  match jobs with
  | [] => k s
  | first :: _ =>
    match keyFor c first.header with
    | none => failed s .missingKeyBlock
    | some key => applyChecks c s k (jobs.zip (checks c key jobs))

/-- Only grouped children of this actual branch need a common observed
    key. No equality across unrelated branches is required. -/
def SharedKey (c : Inputs) (jobs : List Job) : Prop :=
  ∀ first rest key, jobs = first :: rest → keyFor c first.header = some key →
    ∀ j ∈ rest, keyFor c j.header = some key

variable {c : Inputs} {s : State} {seed key : Nat} {jobs : List Job} {held : Held}

theorem indexed (c : Inputs) (key : Nat) (jobs : List Job) :
    jobs.zip (checks c key jobs) =
      jobs.map (fun j => (j,verify c j.header key)) := by
  unfold checks
  induction jobs <;> simp [*]

theorem ready_result {h : Parsed} {p : Block} {total : Nat}
    (fresh : lookup s.held (name h) = none)
    (found : lookup s.held (parent h) = some p)
    (ext : extension c p h = .ok total) (observed : keyFor c h = some key) :
    add c regular s h = complete c s (child p h total) (verify c h key) := by
  simp [connected_step fresh found,ext,seal_outcome observed,verify]

theorem checks_serial (prepared : Prepared c seed held jobs)
    (keys : ∀ j ∈ jobs, keyFor c j.header = some key)
    (initial : s.held = held) (k : State → Trace) :
    applyChecks c s k (jobs.zip (checks c key jobs)) =
      segment c s k (jobs.map Job.header) := by
  rw [indexed]
  induction prepared generalizing s with
  | nil => rfl
  | @cons held h p total jobs fresh found ext _ _ _ ih =>
    subst held
    have known : keyFor c h = some key := keys _ (List.mem_cons_self)
    have ready := ready_result fresh found ext known
    simp only [List.map_cons,applyChecks,segment,ready]
    cases outcome : complete c s (child p h total) (verify c h key) with
    | error => rfl
    | ok pair =>
      obtain ⟨next,a⟩ := pair
      have change := (complete_exact.mp outcome).2.2
      have updated : next.held = child p h total :: s.held := by
        rw [← show (publish s (child p h total)).1 = next from congrArg Prod.fst change,
          published_record]
      exact congrArg (prepend a) (ih (fun j m => keys j (List.mem_cons_of_mem _ m)) updated)

theorem flush_serial (prepared : Prepared c seed s.held jobs) (keys : SharedKey c jobs)
    (k : State → Trace) : flush c s k jobs = segment c s k (jobs.map Job.header) := by
  cases jobs with
  | nil => rfl
  | cons first rest =>
    rw [flush]
    cases key : keyFor c first.header with
    | none =>
      cases prepared with
      | cons fresh found ext _ _ _ =>
        simp only at key
        simp [segment,connected_step fresh found,ext,no_key key,complete,proceed]
    | some value =>
      have same : ∀ j ∈ first :: rest, keyFor c j.header = some value := by
        intro j mem
        rcases List.mem_cons.mp mem with rfl|later
        · exact key
        · exact keys first rest value rfl key j later
      exact checks_serial prepared same rfl k

theorem segment_serial (c : Inputs) (s : State) (hs tail : List Parsed) :
    segment c s (fun next => serial c next tail) hs = serial c s (hs ++ tail) := by
  induction hs generalizing s with
  | nil => rfl
  | cons h hs ih =>
    rw [segment,List.cons_append,serial]
    cases add c regular s h with
    | error => rfl
    | ok pair =>
      obtain ⟨next,a⟩ := pair
      exact congrArg (prepend a) (ih next)

theorem segment_congr {k l : State → Trace} {hs : List Parsed}
    (same : ∀ next results, Steps c s hs next results → k next = l next) :
    segment c s k hs = segment c s l hs := by
  induction hs generalizing s with
  | nil => exact same s [] (.empty s)
  | cons h hs ih =>
    rw [segment,segment]
    cases step : add c regular s h with
    | error => rfl
    | ok pair =>
      obtain ⟨next,a⟩ := pair
      exact congrArg (prepend a) (ih (fun last results rest => same last (a::results) (.next step rest)))

#print axioms indexed
#print axioms ready_result
#print axioms checks_serial
#print axioms flush_serial
#print axioms segment_serial
#print axioms segment_congr

end Ghost.HeaderStep
