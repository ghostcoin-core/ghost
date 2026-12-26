import StepHistory

namespace Ghost.HeaderStep

open Ghost.HeaderParse

def done (s : State) : Trace := ⟨s,[],none⟩
def failed (s : State) (why : Fault) : Trace := ⟨s,[],some why⟩
def prepend (a : Added) (t : Trace) : Trace := { t with added := a :: t.added }

def proceed (s : State) (out : Outcome) (k : State → Trace) : Trace :=
  match out with
  | .error why => failed s why
  | .ok (next,a) => prepend a (k next)

def serial (c : Inputs) (s : State) : List Parsed → Trace
  | [] => done s
  | h :: rest => proceed s (add c regular s h) (fun next => serial c next rest)

inductive Steps (c : Inputs) : State → List Parsed → State → List Added → Prop where
  | empty (s : State) : Steps c s [] s []
  | next {s mid last : State} {h : Parsed} {rest : List Parsed} {a : Added} {results : List Added}
      (first : add c regular s h = .ok (mid,a)) (more : Steps c mid rest last results) :
      Steps c s (h :: rest) last (a :: results)

def Halt (c : Inputs) (s : State) (rest : List Parsed) (error : Option Fault) : Prop :=
  match rest, error with
  | [], none => True
  | h :: _, some why => add c regular s h = .error why
  | _, _ => False

def Prefix (c : Inputs) (s : State) (input : List Parsed) (t : Trace) :=
  ∃ accepted rest, input = accepted ++ rest ∧
    Steps c s accepted t.state t.added ∧ Halt c t.state rest t.error

variable {c : Inputs} {s last : State} {hs : List Parsed} {results : List Added}

theorem step_count (steps : Steps c s hs last results) : results.length = hs.length := by
  induction steps <;> simp_all

theorem step_held {i : Nat} {b : Block} (steps : Steps c s hs last results)
    (known : lookup s.held i = some b) : lookup last.held i = some b := by
  induction steps with
  | empty => exact known
  | next first _ ih => exact ih (keep_prior first known)

theorem step_stores (steps : Steps c s hs last results) {h : Parsed} (mem : h ∈ hs) :
    ∃ b, lookup last.held (name h) = some b := by
  induction steps with
  | empty => contradiction
  | next first more ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · obtain ⟨_,held⟩ := held_after first
      exact ⟨_,step_held more held⟩
    · exact ih m

theorem step_total (steps : Steps c s hs last results) : s.tip.total ≤ last.tip.total := by
  induction steps with
  | empty => exact Nat.le_refl _
  | next first _ ih => exact Nat.le_trans (tip_progress first) ih

theorem prefix_sound (c : Inputs) (s : State) (hs : List Parsed) :
    Prefix c s hs (serial c s hs) := by
  induction hs generalizing s with
  | nil => exact ⟨[],[],rfl,.empty s,True.intro⟩
  | cons h rest ih =>
    cases step : add c regular s h with
    | error why =>
      rw [serial,step]
      exact ⟨[],h::rest,rfl,.empty s,step⟩
    | ok pair =>
      obtain ⟨mid,a⟩ := pair
      obtain ⟨accepted,tail,eq,steps,halt⟩ := ih mid
      rw [serial,step]
      exact ⟨h::accepted,tail,congrArg (h :: ·) eq,.next step steps,halt⟩

theorem run_steps (steps : Steps c s hs last results) (tail : List Parsed) :
    serial c s (hs ++ tail) =
      { serial c last tail with added := results ++ (serial c last tail).added } := by
  induction steps with
  | empty => rfl
  | next first _ ih =>
    rw [List.cons_append,serial,first]
    simp only [proceed,ih,prepend,List.cons_append]

theorem prefix_exact {t : Trace} : serial c s hs = t ↔ Prefix c s hs t := by
  constructor
  · rintro rfl
    exact prefix_sound c s hs
  · cases t with
    | mk state added error =>
      rintro ⟨accepted,tail,rfl,steps,halt⟩
      rw [run_steps steps]
      cases tail <;> cases error <;> simp [Halt] at halt
      · simp [serial,done]
      · simp [serial,halt,proceed,failed]

theorem admitted_prefix (c : Inputs) (s : State) (hs : List Parsed) :
    let t := serial c s hs
    Steps c s (hs.take t.added.length) t.state t.added ∧
      Halt c t.state (hs.drop t.added.length) t.error := by
  obtain ⟨accepted,tail,eq,steps,halt⟩ := prefix_sound c s hs
  dsimp only
  have len := step_count steps
  rw [len]
  have front : hs.take accepted.length = accepted := by rw [eq,List.take_left]
  have back : hs.drop accepted.length = tail := by rw [eq,List.drop_left]
  rw [front,back]
  exact ⟨steps,halt⟩

theorem complete_iff (c : Inputs) (s : State) (hs : List Parsed) :
    (serial c s hs).error = none ↔ (serial c s hs).added.length = hs.length := by
  obtain ⟨accepted,tail,eq,steps,halt⟩ := prefix_sound c s hs
  have size := congrArg List.length eq
  rw [List.length_append] at size
  rw [step_count steps]
  cases tail <;> cases r : (serial c s hs).error <;> simp [Halt,r] at halt <;> simp at size ⊢ <;> omega

theorem first_failure {h : Parsed} {why : Fault} (steps : Steps c s hs last results)
    (bad : add c regular last h = .error why) (suffix : List Parsed) :
    serial c s (hs ++ h :: suffix) = ⟨last,results,some why⟩ :=
  prefix_exact.mpr ⟨hs,h::suffix,rfl,steps,bad⟩

#print axioms step_count
#print axioms step_held
#print axioms step_stores
#print axioms step_total
#print axioms prefix_sound
#print axioms run_steps
#print axioms prefix_exact
#print axioms admitted_prefix
#print axioms complete_iff
#print axioms first_failure

end Ghost.HeaderStep
