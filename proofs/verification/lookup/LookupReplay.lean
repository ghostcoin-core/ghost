import LookupBound
import LookupSamples

namespace Ghost.Lookup
open Opening

def idOf (b : Nat) := b * 0x01010101010101010101010101010101

def rows (xs : List Fields) : Links.State := xs.map fun (t,p,u,q,i) =>
  (key (idOf t) p, key (idOf u) q, i, 0)

def transitions (start : Links.State) : List (List Fields) → Bool
  | [] => true
  | state::rest =>
    let j := start.length
    let t := idOf ((state[j]?.map Prod.fst).getD 0)
    let k := key t (j-1)
    let lo := start.findIdx (Links.inside k)
    let next := rows state
    decide (0 < j ∧ 0 < t ∧ t < 2^128 ∧ j ≤ 2^40 - 1) &&
      Links.step start next lo k 0 && transitions next rest

theorem reflected {start rest} (h : History (Links.index start)) (ok : transitions start rest = true) :
    ∀ state ∈ rest, History (Links.index (rows state)) := by
  induction rest generalizing start with
  | nil => simp
  | cons s rest ih =>
    simp only [transitions,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨nz,tlo,thi,bound⟩,change⟩,tail⟩ := ok
    obtain ⟨old,step,eq⟩ := Links.reflects change
    have now : History (Links.index (rows s)) := by
      let p := start.length - 1
      have id : start.length = p+1 := by unfold p;omega
      rw [eq]
      have aux := History.put (lo := start.findIdx (Links.inside
        (key (idOf ((s[start.length]?.map Prod.fst).getD 0)) p)))
        (old := old) (p := p) h ⟨tlo,thi⟩ (by unfold fits p;omega)
        (by rw [← id]; exact step)
      rw [← id] at aux
      exact aux
    intro state mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact now
    · exact ih now tail state later

def base : Links.State := [(0,0,0,0)]

theorem baseHistory : History (Links.index base) := by
  have eq : Links.index base = sentinel 0 := by
    funext i
    cases i with
    | zero => rfl
    | succ => simp [Links.index,base,sentinel]
  rw [eq]; exact .start

set_option maxHeartbeats 2000000

theorem replay : transitions base snapshots.tail = true := by decide +kernel

theorem observed : ∀ s ∈ snapshots.tail, History (Links.index (rows s)) :=
  reflected baseHistory replay

end Ghost.Lookup

#print axioms Ghost.Lookup.reflected
#print axioms Ghost.Lookup.baseHistory
#print axioms Ghost.Lookup.replay
#print axioms Ghost.Lookup.observed
