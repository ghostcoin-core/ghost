import StepRoutes

namespace Ghost.HeaderStep

open Ghost.HeaderParse

/-- A sufficient local condition on the supplied branch observations.
    It is required only along parent links, never across unrelated forks. -/
def Inherits (c : Inputs) (input : List Parsed) :=
  ∀ prior ∈ input, ∀ next ∈ input, ∀ k,
    parent next = name prior →
    next.fields.number = prior.fields.number + 1 →
    c.seed next.fields.number = c.seed prior.fields.number →
    keyFor c prior = some k → keyFor c next = some k

variable {input : List Parsed} {c : Inputs} {old : Parsed} {k seed : Nat} {p : Block}

theorem gather_inherits (consistent : Inherits c input) (hs : List Parsed) (held : Held)
    (sub : hs ⊆ input) (member : old ∈ input) (id : p.id = name old) (height : p.number = old.fields.number)
    (epoch : c.seed old.fields.number = seed) (known : keyFor c old = some k) :
    ∀ job ∈ gather c seed held p hs, keyFor c job.header = some k := by
  induction hs generalizing old p held with
  | nil => simp [gather]
  | cons h hs ih =>
    rw [gather]
    cases stop : stopBefore c seed held p h with
    | true => simp
    | false =>
      obtain ⟨link,same,_⟩ := before_exact.mp stop
      cases ext : extension c p h with
      | error => simp
      | ok total =>
        have number := (extension_exact.mp ext).1
        rw [height] at number
        have key := consistent old member h (sub List.mem_cons_self) k (link.trans id) number (same.trans epoch.symm) known
        simp only [Bool.false_eq_true,if_false]
        intro j m
        rcases List.mem_cons.mp m with rfl|later
        · exact key
        · split at later
          · contradiction
          · exact ih _ (p:=child p h total) (fun _ m => sub (List.mem_cons_of_mem _ m))
              (sub List.mem_cons_self) rfl rfl same key j later

theorem shared_gather (consistent : Inherits c input) (hs : List Parsed) (held : Held)
    (p : Block) (seed : Nat) (sub : hs ⊆ input) : SharedKey c (gather c seed held p hs) := by
  intro first rest k eq key
  cases hs with
  | nil => contradiction
  | cons h hs =>
    rw [gather] at eq
    cases stop : stopBefore c seed held p h with
    | true => simp [stop] at eq
    | false =>
      have epoch := (before_exact.mp stop).2.1
      cases ext : extension c p h with
      | error => simp [stop,ext] at eq
      | ok total =>
        simp only [stop,Bool.false_eq_true,if_false,ext,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        split
        · simp
        · exact gather_inherits consistent _ _ (p:=child p h total) (old:=h)
            (fun _ m => sub (List.mem_cons_of_mem _ m)) (sub List.mem_cons_self) rfl rfl epoch key

theorem shared_plan (consistent : Inherits c input) (workers : Nat) (held : Held) (hs : List Parsed)
    (sub : hs ⊆ input) : SharedKey c (plan c workers held hs) := by
  have taken : hs.take batchLimit ⊆ input := fun _ m => sub (List.mem_of_mem_take m)
  unfold plan
  repeat' split
  all_goals first | exact shared_gather consistent _ _ _ _ taken | simp [SharedKey]

theorem compatible (consistent : Inherits c input) (workers : Nat) (s : State) :
    Compatible c workers s input := by
  intro before tail _ _ eq _
  exact shared_plan consistent _ _ _ (fun x mem => by rw [eq]; exact List.mem_append_right _ mem)

theorem parallel_serial (consistent : Inherits c input) (workers : Nat) (s : State) :
    batch c workers s input = serial c s input := batch_exact (compatible consistent workers s)

#print axioms gather_inherits
#print axioms shared_gather
#print axioms shared_plan
#print axioms compatible
#print axioms parallel_serial

end Ghost.HeaderStep
