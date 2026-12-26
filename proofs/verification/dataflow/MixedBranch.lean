import MixedNonce
import MixedEvidence

namespace Ghost.DataFlow

open Ghost.Opening (Holder)
open Ghost.Emission (issued)

variable {xs : List Holder} {pre left right rs ts : List Block}
    {p q u v : Ledger} {r : Block} {as bs : List Item} {room : Nat} {parent : Quote.Parent}

theorem noPartialBlock (bad : many xs q r q r.limit as = none)
    (items : r.items = as ++ bs) : step xs q r = none := by
  rw [step]
  split
  · rw [items,ordered,bad]
    rfl
  · rfl

theorem stopped (bad : run xs q rs = none) (ts : List Block) :
    run xs q (rs ++ ts) = none := by rw [compose,bad]; rfl

theorem sameStart (fit : parent.base < 2^128) (keys : xs.Nodup)
    (old : run xs (initial parent) (pre ++ left) = some u)
    (new : run xs (initial parent) (pre ++ right) = some v) :
    ∃ start, Trace xs pre start ∧ run xs (initial parent) pre = some start ∧
      run xs start left = some u ∧ run xs start right = some v ∧
      Keeps start u ∧ Keeps start v := by
  obtain ⟨a,h,original,l,prior,_⟩ := eachPrefix fit keys old
  obtain ⟨b,h',_,r,next,_⟩ := eachPrefix fit keys new
  have eq := Option.some.inj (h.symm.trans h')
  subst b
  exact ⟨a,original,h,l,r,prior,next⟩

def net (xs : List Holder) (q : Ledger) := Opening.totalOf q.coin.state.accounts xs + assets q
def retired (rs : List Block) := burning rs + forfeits rs

theorem forkDifference (keys : xs.Nodup) (a : Trace xs rs u) (b : Trace xs ts v) :
    net xs u + retired rs + issued .fast ts.length =
      net xs v + retired ts + issued .fast rs.length := by
  have first := a.stock keys
  have second := b.stock keys
  unfold net retired
  omega

theorem consumed {c : Close}
    (yes : many xs p r q room (as ++ .close c :: bs) = some u)
    (valid : Valid q) (hdr : fits xs q r) :
    c.label ∈ u.files.used ∧ c.marker ∈ u.files.markers ∧
      c.label ∈ p.files.issued ∧ c.label ∉ u.files.live.map NoteStock.Note.label := by
  obtain ⟨t,first,ok,_,next⟩ := prefixEffect valid hdr yes
  have retained := sequenceKeeps valid hdr first
  have atStep : fits xs t r := by
    unfold fits
    rw [retained.2.2.1,retained.2.2.2]
    exact hdr
  rw [many] at next
  cases h : one xs p t r (room - used as) (.close c) with
  | none => simp [h] at next
  | some w =>
    rw [h,Option.bind_some] at next
    have tail := sequenceKeeps (afterOne ok atStep h) (fitStable atStep h) next
    obtain ⟨label,marker,_⟩ := spent (taken h).2.2.1
    have used := tail.2.1.files.spent _ label
    exact ⟨used,tail.2.1.files.marked _ marker,(taken h).1.1.1,NoteStock.absent tail.1.files used⟩

theorem settled {c : Close} (valid : Valid q) (yes : step xs q r = some u)
    (items : r.items = as ++ .close c :: bs) :
    c.label ∈ u.files.used ∧ c.marker ∈ u.files.markers ∧
      c.label ∈ q.files.issued ∧ c.label ∉ u.files.live.map NoteStock.Note.label := by
  obtain ⟨hdr,w,visit,rfl⟩ := formed yes
  rw [items] at visit
  exact consumed (u := w) visit valid hdr

theorem blocked {c d : Close} {s : Block}
    (valid : Valid q) (yes : step xs q r = some u) (items : r.items = as ++ .close c :: bs)
    (rest : run xs u ts = some v) (same : c.label = d.label ∨ c.marker = d.marker) :
    one xs p v s room (.close d) = none := by
  obtain ⟨label,marker,_⟩ := settled valid yes items
  obtain ⟨ok,kept,_⟩ := later (nextKeeps valid yes).1 rest
  apply usedRefused ok
  rcases same with h | h
  · exact .inl (h ▸ kept.files.spent _ label)
  · exact .inr (h ▸ kept.files.marked _ marker)

theorem noNewFileSpend {c : Close} (valid : Valid q) (fresh : c.label ∉ q.files.issued)
    (items : r.items = as ++ .close c :: bs) : step xs q r = none := by
  cases yes : step xs q r with
  | none => rfl
  | some u => exact False.elim (fresh (settled valid yes items).2.2.1)

#print axioms noPartialBlock
#print axioms stopped
#print axioms sameStart
#print axioms forkDifference
#print axioms consumed
#print axioms settled
#print axioms blocked
#print axioms noNewFileSpend

end Ghost.DataFlow
