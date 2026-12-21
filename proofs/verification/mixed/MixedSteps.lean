import BundleCharges
import Action

namespace Ghost.Mixed
open Spend

/-- The direct marker store and one particular escrow lifetime.
    An action nonce belongs to this slot, never to the whole chain. -/
structure State where
  markers : Store
  escrow : Escrow.Slot

abbrev Ops := List Escrow.Request

inductive Part (p : Slot) : State → List Hit → Ops → State → Prop where
  | ignore {s t a} (safe : used s p ≤ used t p) : Part p ⟨s,a⟩ [] [] ⟨t,a⟩
  | single {s t wrote a} (h : Hit) (direct : h.route ≠ .bundled)
      (paid : markSpent s h.slot = some wrote)
      (safe : used wrote p ≤ used t p) : Part p ⟨s,a⟩ [h] [] ⟨t,a⟩
  | group {s : Post} {a pack beta xs}
      (valid : ∀ t, Bundle.decideBundle pack beta s xs = .keep t →
        Applied p s.markers (Bundle.payments xs)) :
      Part p ⟨s.markers,a⟩ (project pack beta s xs).2 [] ⟨(project pack beta s xs).1,a⟩
  | action {s t a arg rs u} (ok : Escrow.Checked a arg)
      (calls : Escrow.Trace (Escrow.step a arg.request) rs u) (result : Escrow.Result)
      (safe : used s p ≤ used t p) :
      Part p ⟨s,a⟩ [] (Escrow.retained arg rs result) ⟨t,Escrow.keep a arg u result⟩
  | changes {s t a rs u} (calls : Escrow.Trace a rs u) (safe : used s p ≤ used t p) :
      Part p ⟨s,a⟩ [] rs ⟨t,u⟩

inductive History (p : Slot) : State → List Hit → Ops → State → Prop where
  | done (s) : History p s [] [] s
  | more {s t u xs ys rs rest} (part : Part p s xs rs t)
      (tail : History p t ys rest u) : History p s (xs ++ ys) (rs ++ rest) u

variable {p : Slot} {s t u : State} {xs ys : List Hit} {rs rest : Ops}

theorem splitPart (part : Part p s xs rs t) :
    Marks p s.markers xs t.markers ∧ Escrow.Trace s.escrow rs t.escrow := by
  cases part with
  | ignore h => exact ⟨unrelated h,.done _⟩
  | single h _ paid safe => exact ⟨charged paid safe,.done _⟩
  | group ok => exact ⟨bundleMarks ok,.done _⟩
  | action ok calls k safe => exact ⟨unrelated safe,Escrow.actionTrace ok calls k⟩
  | changes calls safe => exact ⟨unrelated safe,calls⟩

theorem both (trace : History p s xs rs t) :
    Marks p s.markers xs t.markers ∧ Escrow.Trace s.escrow rs t.escrow := by
  induction trace with
  | done => exact ⟨idle _ _,.done _⟩
  | more part _ ih =>
    obtain ⟨left,right⟩ := splitPart part
    exact ⟨append left ih.1,Escrow.concatenate right ih.2⟩

theorem singleton (part : Part p s xs rs t) : History p s xs rs t := by
  simpa only [List.append_nil] using History.more part (.done t)

theorem concatenate (early : History p s xs rs t) (late : History p t ys rest u) :
    History p s (xs ++ ys) (rs ++ rest) u := by
  induction early with
  | done => exact late
  | more h _ ih =>
    rw [List.append_assoc,List.append_assoc]
    exact .more h (ih late)

theorem occupied (trace : History p s xs rs t) (seen : p ∈ xs.map Hit.slot) :
    t.markers p ≠ 0 := by
  obtain ⟨_,log⟩ := (both trace).1
  apply recordedOccupied log
  simpa only [List.map_map,Function.comp_def,Hit.slot] using seen

theorem markerAndNonce (trace : History p s xs rs t) :
    used s.markers p + (xs.map Hit.slot).count p ≤ 1 ∧
    t.escrow.nonce = s.escrow.nonce + (Escrow.sequence rs).length ∧
    (Escrow.sequence rs).Nodup :=
  ⟨budget (both trace).1,Escrow.increments (both trace).2,Escrow.noncesUnique (both trace).2⟩

theorem markerAndDebit (v : Escrow.Valid s.escrow) (trace : History p s xs rs t) :
    used s.markers p + (xs.map Hit.slot).count p ≤ 1 ∧
      (rs.map Escrow.Request.payout).sum + (rs.map Escrow.Request.returned).sum +
      (rs.map Escrow.Request.charge).sum ≤ s.escrow.remaining :=
  ⟨(markerAndNonce trace).1,Escrow.noOverdraw v (both trace).2⟩

end Ghost.Mixed

#print axioms Ghost.Mixed.splitPart
#print axioms Ghost.Mixed.both
#print axioms Ghost.Mixed.singleton
#print axioms Ghost.Mixed.concatenate
#print axioms Ghost.Mixed.occupied
#print axioms Ghost.Mixed.markerAndNonce
#print axioms Ghost.Mixed.markerAndDebit
