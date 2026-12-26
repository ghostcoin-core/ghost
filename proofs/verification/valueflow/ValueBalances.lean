import ValueScope
import ValueReadback

namespace Ghost.ValueFlow

open Ghost.Opening (Holder credit debit updated totalOf sumCredit sumDebit)
open Ghost.Supply (State testBalances)

def received (a : Holder) : Op → Nat
  | .add b n => if a = b then n else 0
  | _ => 0

def spent (a : Holder) : Op → Nat
  | .sub b n => if a = b then n else 0
  | _ => 0

def income : Op → Nat
  | .add _ n => n
  | _ => 0

def expense : Op → Nat
  | .sub _ n => n
  | _ => 0

def count (f : Op → Nat) (ps : List Op) := (ps.map f).sum

variable {a b : View} {ps : List Op} {x : Op} {xs : List Holder}

theorem singleAccount (ok : checked a x = some b) (q : Holder) :
    b.balances q + spent q x = a.balances q + received q x := by
  cases x with
  | add r n =>
    simp only [checked] at ok
    split at ok
    · cases ok
      by_cases same : q = r <;> simp [spent,received,credit,updated,same]
    · cases ok
  | sub r n =>
    simp only [checked] at ok
    split at ok
    · rename_i enough
      cases ok
      by_cases same : q = r <;> simp [spent,received,debit,updated,same,enough.1]
    · cases ok
  | post p =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    rfl

theorem everyAccount (ok : inspect a ps = some b) (q : Holder) :
    b.balances q + count (spent q) ps = a.balances q + count (received q) ps := by
  induction ps generalizing a with
  | nil =>
    change some a = some b at ok
    cases ok
    rfl
  | cons p rest ih =>
    rw [inspect,interpret] at ok
    obtain ⟨c,h,t⟩ := Option.bind_eq_some_iff.mp ok
    have first := singleAccount h q
    have later := ih t
    simp only [count,List.map_cons,List.sum_cons] at later ⊢
    omega

theorem singleTotal (uniq : xs.Nodup) (member : named xs x) (ok : checked a x = some b) :
    totalOf b.balances xs + expense x = totalOf a.balances xs + income x := by
  cases x with
  | add r n =>
    simp only [checked] at ok
    split at ok
    · cases ok
      exact sumCredit uniq member a.balances n
    · cases ok
  | sub r n =>
    simp only [checked] at ok
    split at ok
    · rename_i guard
      cases ok
      exact sumDebit uniq member a.balances guard.1
    · cases ok
  | post p =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    rfl

theorem everyTotal (uniq : xs.Nodup) (scope : covered xs ps) (ok : inspect a ps = some b) :
    totalOf b.balances xs + count expense ps = totalOf a.balances xs + count income ps := by
  induction ps generalizing a with
  | nil =>
    change some a = some b at ok
    cases ok
    rfl
  | cons p rest ih =>
    rw [inspect,interpret] at ok
    obtain ⟨c,h,t⟩ := Option.bind_eq_some_iff.mp ok
    have first := singleTotal uniq (scope p List.mem_cons_self) h
    have later := ih (fun x hx => scope x (List.mem_cons_of_mem p hx)) t
    simp only [count,List.map_cons,List.sum_cons] at later ⊢
    omega

#print axioms singleAccount
#print axioms everyAccount
#print axioms singleTotal
#print axioms everyTotal

end Ghost.ValueFlow
