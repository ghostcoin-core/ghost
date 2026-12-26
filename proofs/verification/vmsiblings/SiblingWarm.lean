import SiblingStates

namespace Ghost.VMSiblings

open Ghost.VMFlow (view World Machine)
open Ghost.Rollback (Reference View Journal applyEdit change record accountEdit put)
open Ghost.VMCalls (Work copyRun warm save)

-- Warmth can be acquired in a child and discarded with its snapshot.
-- A previously retained warm address or slot can never be made cold by
-- a later scope, regardless of the later scope's outcome.
structure Kept (u v : View) : Prop where
  account : ∀ a, u.warm a = true → v.warm a = true
  slot : ∀ k, u.slots k = true → v.slots k = true

theorem Kept.same {u v : View} (a : u.warm = v.warm) (k : u.slots = v.slots) : Kept u v :=
  ⟨fun _ h => a ▸ h,fun _ h => k ▸ h⟩

theorem Kept.trans {u v w : View} (first : Kept u v) (last : Kept v w) : Kept u w :=
  ⟨fun a h => last.account a (first.account a h),fun k h => last.slot k (first.slot k h)⟩

theorem editWarm (j : Journal) (x : Rollback.Edit) :
    Kept j.ledger.view (applyEdit j x).ledger.view := by
  cases x with
  | address a =>
    by_cases hot : j.ledger.view.warm a
    · simp only [applyEdit,change,hot,↓reduceIte]; exact .same rfl rfl
    · simp only [applyEdit,change,hot,record]
      refine ⟨?_,fun _ h => h⟩
      intro b h
      simp [put,h]
  | slot a k =>
    by_cases hot : j.ledger.view.slots (a,k)
    · simp only [applyEdit,change,hot,↓reduceIte]; exact .same rfl rfl
    · simp only [applyEdit,change,hot,record]
      refine ⟨fun _ h => h,?_⟩
      intro b h
      simp [put,h]
  | create a | destruct a | balance a _ | nonce a _ | code a _ =>
    cases eq : j.ledger.view.objects a <;>
      simp only [applyEdit,change,accountEdit,eq,Option.map_none,Option.map_some] <;>
      exact .same rfl rfl
  | storage a key value =>
    by_cases same : ((j.ledger.view.objects a).getD {}).storage key = value
    · simp only [applyEdit,change,if_pos same]; exact .same rfl rfl
    · simp only [applyEdit,change,if_neg same,accountEdit]
      cases j.ledger.view.objects a <;> exact .same rfl rfl
  | preimage key _ =>
    by_cases same : (j.ledger.view.preimages key).isSome <;>
      simp [applyEdit,change,same] <;> exact .same rfl rfl
  | transient a k val =>
    by_cases same : j.ledger.view.transient (a,k) = val <;>
      simp only [applyEdit,change,same,↓reduceIte] <;> exact .same rfl rfl
  | _ => exact .same rfl rfl

theorem retainedWarm (r : Reference) (x : Work) : Kept (view r) (view (copyRun r x)) := by
  induction x generalizing r with
  | skip => exact .same rfl rfl
  | edit x => exact editWarm _ x
  | pair a b left right => exact (left r).trans (right (copyRun r a))
  | scope failed child ih =>
    cases failed
    · exact ih (save r)
    · exact .same rfl rfl

def Batch.sites (e : Env) : Batch → List VMCalls.Site
  | .done _ _ => []
  | .more x rest => (x.site e).site :: sites e rest

variable {e : Env} {budget : Nat} {s : Machine} {w : World} {x : Turn} {tr : Batch}
  {base guest : Rollback.Account} {r : Reference}

theorem Visit.warm (v : Visit e budget s x) (r : Reference) :
    (view (copyRun r (x.work e))).warm e.b = true := by
  let prior := VMCalls.warm (copyRun r x.before.body) (x.site e).site.args
  have hot : (view prior).warm e.b = true := by
    unfold prior view
    rw [VMCalls.warmView,← v.address]
    simp [VMStateful.Request.b,put]
  rw [Turn.work,copyRun,dispatch v.run v.free]
  split
  · exact (retainedWarm (save prior) x.child.body).account _ hot
  · exact hot

theorem Verified.warmSites (ran : Verified e budget s w tr)
    (sync : Match e.p e.b e.target base guest s.world w (view r)) (hot : (view r).warm e.b) :
    ∀ site ∈ tr.sites e, site.env.warm = true := by
  induction ran generalizing r with
  | done => simp [Batch.sites]
  | @more s x rest v _ ih =>
    intro site member
    rcases List.mem_cons.mp member with rfl|tail
    · have now := (retainedWarm r x.before.body).account _ hot
      rw [(v.atSite sync).parent.addresses,← v.address] at now
      exact now
    · exact ih (v.advance sync) (v.warm r) site tail

theorem laterWarm (ran : Verified e budget s w tr)
    (sync : Match e.p e.b e.target base guest s.world w (view r)) :
    ∀ site ∈ (tr.sites e).drop 1, site.env.warm = true := by
  cases ran with
  | done => simp [Batch.sites]
  | more v rest => exact rest.warmSites (v.advance sync) (v.warm r)

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.Kept.same
#print axioms Ghost.VMSiblings.Kept.trans
#print axioms Ghost.VMSiblings.editWarm
#print axioms Ghost.VMSiblings.retainedWarm
#print axioms Ghost.VMSiblings.Visit.warm
#print axioms Ghost.VMSiblings.Verified.warmSites
#print axioms Ghost.VMSiblings.laterWarm
