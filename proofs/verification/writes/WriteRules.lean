import WriteLayout
import SpendOnce

namespace Ghost.Writes
open Spend

inductive Family where
  | coin | data
  deriving DecidableEq, Repr

def marker : Family → Address
  | .coin => nodeCoinMarkerAccount
  | .data => nodeDataMarkerAccount

def reserved (a : Address) := a = marker .coin ∨ a = marker .data

instance (a : Address) : Decidable (reserved a) := by
  unfold reserved
  infer_instance

inductive Fixed where
  | coinTree | dataTree | escrow | totals | registry | policy
  deriving DecidableEq, Repr

def accountOf : Fixed → Address
  | .coinTree => nodeCoinTreeAccount
  | .dataTree => nodeDataTreeAccount
  | .escrow => nodeEscrowAccount
  | .totals => nodePrivTotalsAccount
  | .registry => nodeGhostKeyRegistryAccount
  | .policy => nodePolicyRegistryAccount

theorem reviewed :
    sites = 17 ∧ marker .coin = coinAccount ∧ marker .data = dataAccount ∧
    marker .coin ≠ marker .data := by decide +kernel

theorem separated (role : Fixed) : ¬ reserved (accountOf role) := by
  cases role <;> decide +kernel

theorem projected (s : Spend) : reserved s.slot.1 := by
  obtain ⟨a,m⟩ := s
  cases a
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl

theorem familyReserved (k) : reserved (marker k) := by
  cases k <;> simp [reserved]

def store (s : Store) (a : Address) (k v : Word) : Store :=
  fun p => if p = (a,k) then v else s p

theorem own (s a k v) : store s a k v (a,k) = v := by simp [store]

theorem other {p : Slot} {a : Address} (away : p.1 ≠ a) (s k v) :
    store s a k v p = s p := if_neg fun e => away (congrArg Prod.fst e)

theorem elsewhere {p : Slot} {a} (watch : reserved p.1) (ordinary : ¬reserved a) (s k v) :
    store s a k v p = s p :=
  other (p := p) (a := a) (fun eq => ordinary (by rwa [←eq])) s k v

theorem fixedQuiet {p : Slot} (watch : reserved p.1) (r s k v) :
    store s (accountOf r) k v p = s p :=
  elsewhere watch (separated r) s k v

theorem otherKey {p : Slot} {key} (different : p.2 ≠ key) (s a v) :
    store s a key v p = s p := if_neg fun e => different (congrArg Prod.snd e)

-- The model treats marker-account metadata separately. The address is
-- shared. Its concrete slot must differ from the watched physical key.
inductive Write where
  | fixed (who : Fixed) (key value : Word)
  | storage (self : Address) (key value : Word)
  | index (who : Family) (key value : Word)

def Write.apply (s : Store) : Write → Store
  | .fixed owner key value => store s (accountOf owner) key value
  | .storage self key value => store s self key value
  | .index kind key value => store s (marker kind) key value

def separate (p : Slot) : Write → Prop
  | .fixed .. => True
  | .storage self .. => ¬reserved self
  | .index kind key _ => p.1 = marker kind → p.2 ≠ key

theorem oneWrite {p : Slot} {w} (watch : reserved p.1) (ok : separate p w) (s) :
    Write.apply s w p = s p := by
  cases w with
  | fixed => exact fixedQuiet watch _ _ _ _
  | storage => exact elsewhere watch ok _ _ _
  | index kind k v =>
    by_cases eq : p.1 = marker kind
    · exact otherKey (ok eq) _ _ _
    exact other eq _ _ _

theorem manyWrites {p : Slot} {edits : List Write} (watch : reserved p.1)
    (ok : ∀ w ∈ edits, separate p w) (s : Store) :
    edits.foldl Write.apply s p = s p := by
  induction edits generalizing s with
  | nil => rfl
  | cons w rest ih =>
    rw [List.foldl_cons,ih (fun e h => ok e (by simp [h])),oneWrite watch (ok w (by simp))]

end Ghost.Writes

#print axioms Ghost.Writes.reviewed
#print axioms Ghost.Writes.separated
#print axioms Ghost.Writes.projected
#print axioms Ghost.Writes.familyReserved
#print axioms Ghost.Writes.own
#print axioms Ghost.Writes.other
#print axioms Ghost.Writes.elsewhere
#print axioms Ghost.Writes.fixedQuiet
#print axioms Ghost.Writes.otherKey
#print axioms Ghost.Writes.oneWrite
#print axioms Ghost.Writes.manyWrites
