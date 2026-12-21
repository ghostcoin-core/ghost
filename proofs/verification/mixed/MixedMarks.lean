import SpendOnce

namespace Ghost.Mixed
open Spend

inductive Route where
  | ordinary | policy | bundled | release | revoke
  deriving DecidableEq, Repr

def routeAction : Route → Action
  | .release => .release
  | .revoke => .revoke
  | _ => .coin

structure Hit where
  route : Route
  marker : Word
  deriving DecidableEq, Repr

def Hit.spend (h : Hit) : Spend := ⟨routeAction h.route,h.marker⟩
def Hit.slot (h : Hit) := h.spend.slot
def coin (x : Word) : Slot := (coinAccount,x)
def data (x : Word) : Slot := (dataAccount,x)

theorem routeTable (x) :
    (Hit.mk .ordinary x).slot = coin x ∧ (Hit.mk .policy x).slot = coin x ∧
    (Hit.mk .bundled x).slot = coin x ∧ (Hit.mk .release x).slot = data x ∧
    (Hit.mk .revoke x).slot = data x ∧ coin x ≠ data x :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun eq => by
    have bad : coinAccount = dataAccount := congrArg Prod.fst eq
    contradiction⟩

/-- Projection at one arbitrary marker. Other writes can vary,
    provided they never turn this occupied marker into a free one. -/
def Marks (p : Slot) (s : Store) (hits : List Hit) (t : Store) :=
  ∃ events, Recorded p s events (hits.map Hit.spend) t

variable {p : Slot} {s t u : Store} {xs ys : List Hit}

theorem followed {es fs a b}
    (first : Recorded p s es a t) (last : Recorded p t fs b u) :
    Recorded p s (es ++ fs) (a ++ b) u := by
  induction first with
  | done => exact last
  | skip no kept _ ih => exact .skip no kept (ih last)
  | accept win kept _ ih => exact .accept win kept (ih last)

theorem append (first : Marks p s xs t) (last : Marks p t ys u) :
    Marks p s (xs ++ ys) u := by
  obtain ⟨es,early⟩ := first
  obtain ⟨fs,late⟩ := last
  exact ⟨es ++ fs,by rw [List.map_append]; exact followed early late⟩

theorem idle (p s) : Marks p s [] s := ⟨[],.done s⟩

theorem unrelated (safe : used s p ≤ used t p) : Marks p s [] t :=
  ⟨[.commit],.skip rfl safe (.done _)⟩

theorem charged {h : Hit} (paid : markSpent s h.slot = some t)
    (kept : used t p ≤ used u p) : Marks p s [h] u := by
  have ok : step s (.attempt h.spend) = some (h.spend,t) := by
    unfold Hit.slot at paid
    simp only [step,paid,Option.map_some]
  exact ⟨[.attempt h.spend],.accept ok kept (.done _)⟩

theorem budget (trace : Marks p s xs t) :
    used s p + (xs.map Hit.slot).count p ≤ 1 := by
  obtain ⟨_,history⟩ := trace
  simpa only [List.map_map,Function.comp_def,Hit.slot] using recordedOnce history

theorem noSecond (trace : Marks p s (xs ++ ys) t)
    (early : p ∈ xs.map Hit.slot) : p ∉ ys.map Hit.slot := by
  intro late
  have a := List.count_pos_iff.mpr early
  have b := List.count_pos_iff.mpr late
  have bound := budget trace
  rw [List.map_append,List.count_append] at bound
  omega

theorem excluded (trace : Marks p s xs t) (occupied : s p ≠ 0) :
    p ∉ xs.map Hit.slot := by
  intro win
  have h := budget trace
  simp only [used,if_neg occupied] at h
  have yes := List.count_pos_iff.mpr win
  omega

end Ghost.Mixed

#print axioms Ghost.Mixed.routeTable
#print axioms Ghost.Mixed.followed
#print axioms Ghost.Mixed.append
#print axioms Ghost.Mixed.idle
#print axioms Ghost.Mixed.unrelated
#print axioms Ghost.Mixed.charged
#print axioms Ghost.Mixed.budget
#print axioms Ghost.Mixed.noSecond
#print axioms Ghost.Mixed.excluded
