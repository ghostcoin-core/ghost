import MarkerProjection

namespace Ghost.Links
open Opening

abbrev Plan := Nat × Nat × Nat

def verify (prior : State) : List State → List Plan → Bool
  | [], [] => true
  | rows::rest, (low,x,extra)::plans => step prior rows low x extra && verify rows rest plans
  | _, _ => false

def trace (v : Nat) (states : List State) (plans : List Plan) :=
  match states with
  | [] => false
  | first::rest => decide (first = [(0,0,0,v)]) && verify first rest plans

def Realized (a : Spend.Address) (rows : State) :=
  ∃ s, Indexed a s (index rows)

theorem realizeBase (a v) : Realized a [(0,0,0,v)] := by
  have eq : index [(0,0,0,v)] = sentinel v := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [index,sentinel]
  unfold Realized
  rw [eq]
  exact ⟨_,.start v⟩

theorem realizeStep {a fromRows toRows low key extra}
    (prior : Realized a fromRows) (ok : step fromRows toRows low key extra = true) :
    Realized a toRows := by
  obtain ⟨s,hist⟩ := prior
  obtain ⟨c,plan,eq⟩ := reflects ok
  have free := ((indexAgreement hist).absent key plan.range).mp
    ⟨low,c,plan.before,plan.inside⟩
  have nz : (markerSlot a key).2 ≠ 0 := by
    intro e
    have same := congrArg BitVec.toNat e
    have bad : key = 0 := by
      simpa only [markerSlot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt plan.range.2] using same
    exact Nat.ne_of_gt plan.range.1 bad
  obtain ⟨next,mark⟩ : ∃ s', Spend.markSpent s (markerSlot a key) = some s' := by
    unfold vacant at free
    simp [Spend.markSpent,free]
    exact nz
  unfold Realized
  rw [eq]
  exact ⟨next,.write hist plan mark (fun _ _ => Iff.rfl)⟩

theorem realizeSuffix {a first rest plans}
    (prior : Realized a first) (ok : verify first rest plans = true) :
    ∀ rows ∈ rest, Realized a rows := by
  induction rest generalizing first plans with
  | nil => simp
  | cons next rest ih =>
    cases plans with
    | nil => contradiction
    | cons p plans =>
      rw [verify,Bool.and_eq_true] at ok
      have real := realizeStep prior ok.1
      intro rows mem
      rcases List.mem_cons.mp mem with eq | tail
      · exact eq.symm ▸ real
      exact ih real ok.2 rows tail

theorem realizeAll {v states plans} (a : Spend.Address)
    (ok : trace v states plans = true) :
    ∀ rows ∈ states, Realized a rows := by
  cases states with
  | nil => contradiction
  | cons first rest =>
    simp only [trace,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,good⟩ := ok
    intro rows mem
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq.symm ▸ realizeBase a v
    exact realizeSuffix (realizeBase a v) good rows tail

end Ghost.Links

#print axioms Ghost.Links.realizeBase
#print axioms Ghost.Links.realizeStep
#print axioms Ghost.Links.realizeSuffix
#print axioms Ghost.Links.realizeAll
