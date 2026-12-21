import FrontRead

namespace Ghost.Opening.Frontier

-- For each word the store compares its old and new in-memory values.
-- A skipped write leaves the original persistent word untouched.
open Classical in
noncomputable def write (original before after : Digest) : Digest :=
  if before = after then original else after

theorem noWrite (x y) : write x y y = x := if_pos rfl

theorem overwrite (x y) : write x x y = y := by
  unfold write
  split <;> simp_all

noncomputable def store (disk read changed : Front) : Front :=
  ⟨fun i => write (disk.slots i) (read.slots i) (changed.slots i),
   write disk.finalRoot read.finalRoot changed.finalRoot⟩

theorem unfiltered (f a) : store f f a = a := by
  simp only [store, overwrite]

variable {g f : Front} {l n : Nat}

theorem storeSlot (eq : g.slots l = f.slots l) (v : Digest) :
    store f g {g with slots := patch g.slots l v} =
      {f with slots := patch f.slots l v} := by
  change Front.mk _ _ = Front.mk _ _
  congr 1
  · funext i
    by_cases atSlot : i = l
    · simp only [atSlot,patch,ite_true,eq,overwrite]
    · simp only [patch, atSlot, ite_false, noWrite]
  · exact noWrite _ _

theorem storeFinal (eq : g.finalRoot = f.finalRoot) (v : Digest) :
    store f g {g with finalRoot := v} = {f with finalRoot := v} := by
  simp only [store, eq, overwrite, noWrite]

theorem stores (K tag h v) (ok : Reads g f l n) (finalEq : g.finalRoot = f.finalRoot) :
    store f g (append K tag g h l n v) = append K tag f h l n v := by
  induction h generalizing l n v with
  | zero => exact storeFinal finalEq v
  | succ h ih =>
    rw [append,append]
    split
    · exact storeSlot ok.here v
    next odd =>
      rw [ok.here]
      exact ih _ (ok.carry odd)

-- The scalar state uses unfiltered count, index, lastFilled and finalRoot.
noncomputable def compactApply (s : Tree) (K : Hash) (tag : List Nat)
    (height : Nat) (v : Digest) : Tree :=
  let loaded := {s with front := sparse s.front nodeDepth s.count}
  let updated := loaded.apply K tag height v
  {updated with front := store s.front loaded.front updated.front}

theorem sameApply (s K tag height v) :
    compactApply s K tag height v = Tree.apply s K tag height v := by
  by_cases full : s.count = capacity
  · have read : sparse s.front nodeDepth s.count = s.front := by
      rw [full]
      exact readFull _ _
    simp only [compactApply, read, unfiltered]
  · simp only [compactApply,Tree.apply,Tree.next,if_neg full]
    rw [stores _ _ _ _ (readLive s.front nodeDepth s.count) rfl]

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.noWrite
#print axioms Ghost.Opening.Frontier.overwrite
#print axioms Ghost.Opening.Frontier.unfiltered
#print axioms Ghost.Opening.Frontier.storeSlot
#print axioms Ghost.Opening.Frontier.storeFinal
#print axioms Ghost.Opening.Frontier.stores
#print axioms Ghost.Opening.Frontier.sameApply
