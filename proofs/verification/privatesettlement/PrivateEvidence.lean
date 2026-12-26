import PrivateChecks

namespace Ghost.PrivateSettlement

open Ghost.Opening (Holder)
open Ghost.NoteStock (balance)
open Ghost.ValueFlow (run empty)
open Ghost.TotalWords (value)
open Ghost.Emission (issued)

structure Agrees (xs : List Holder) (payer : Holder) (s : Seen) (u : Snapshot) : Prop where
  accounts : s.balances = xs.map u.state.accounts
  nonce : s.nonce = u.nonces payer
  incoming : s.incoming = u.state.pool.incoming
  outgoing : s.outgoing = u.state.pool.outgoing
  marks : s.spent = u.book.markers.reverse
  leaves : s.leaves = u.book.issued.length

variable {xs : List Holder} {payer : Holder} {rs ts : List Row} {r : Row}
  {q u : Snapshot} {seen : List Seen} {s : Seen}

theorem ending (ok : view xs payer rs q ts = some seen) (last : seen.getLast? = some s) :
    ∃ u, execute xs q ts = some u ∧ Agrees xs payer s u := by
  induction ts generalizing rs q seen with
  | nil => cases ok; contradiction
  | cons r ts ih =>
    rw [view] at ok
    cases h : step xs q r with
    | none => simp [h] at ok
    | some t =>
      cases obs : view xs payer (rs ++ [r]) t ts with
      | none => simp [h,obs] at ok
      | some tail =>
        simp [h,obs] at ok
        cases ok
        rw [execute,h,Option.bind_some]
        cases tail with
        | nil =>
          simp at last
          subst s
          obtain ⟨_,_,len⟩ := complete obs
          have nil : ts = [] := List.length_eq_zero_iff.mp len.symm
          subst ts
          exact ⟨t,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
        | cons x rest =>
          exact ih obs last

theorem allBurns (ok : view xs payer rs q ts = some seen) :
    (seen.map Seen.burn).sum = burns ts := by
  induction ts generalizing rs q seen with
  | nil => cases ok; rfl
  | cons r ts ih =>
    rw [view] at ok
    cases h : step xs q r with
    | none => simp [h] at ok
    | some t =>
      cases obs : view xs payer (rs ++ [r]) t ts with
      | none => simp [h,obs] at ok
      | some tail =>
        simp [h,obs] at ok
        cases ok
        rw [List.map_cons,List.sum_cons,ih obs]
        rfl

theorem Agrees.hidden (ok : Agrees xs payer s u) (path : Trace xs ts u) :
    s.hidden = balance u.book.live := by
  rw [Seen.hidden,ok.incoming,ok.outgoing,path.funds,Nat.add_sub_cancel_left]

theorem stored {p : Quote.Parent} (keys : xs.Nodup)
    (ok : view xs payer [] (initial p) ts = some seen) (last : seen.getLast? = some s) :
    ∃ u m v, execute xs (initial p) ts = some u ∧ Agrees xs payer s u ∧
      run empty (programAt 0 ts) = some m ∧ TotalWords.hidden m.totals = some v ∧
      value v = s.hidden ∧ s.balances = xs.map (AccountJournal.balances m.accounts) ∧
      s.stock + (seen.map Seen.burn).sum = issued .fast ts.length := by
  obtain ⟨u,finish,read⟩ := ending ok last
  have path := executed finish
  obtain ⟨m,v,done,accounts,_,words,eq,supply⟩ := fromOrigin keys finish
  have known := read.accounts.trans (congrArg (List.map · xs) accounts.symm)
  refine ⟨u,m,v,finish,read,done,words,eq.trans (read.hidden path).symm,known,?_⟩
  rw [Seen.stock,known,read.hidden path,allBurns ok,← eq]
  exact supply

namespace Sample

theorem branchBalances :
    s6.hidden = 500000000000000000 ∧ s9.hidden = 1500000000000000000 ∧
    s10.hidden = 1288619713601591925 ∧ s11.hidden = 500000000000000000 ∧
    s12.hidden = 0 ∧ s12.incoming = 1500000000000000000 ∧
    s12.outgoing = 1500000000000000000 := by decide +kernel

theorem branchMarkers :
    s6.spent = [1,2] ∧ s9.spent = [] ∧ s10.entries = [(1,2)] ∧
    s12.spent = [1,3,4] ∧ s12.entries = [(1,2),(3,3),(4,4)] ∧ s12.leaves = 5 := by
  decide +kernel

theorem selectedMoney :
    s12.balances.sum = 69203325992690280850 ∧ (readings.map Seen.burn).sum = 32171288108454176 ∧
    (readings.map Seen.tip).sum = 2968719980477521 ∧
    s12.stock + (readings.map Seen.burn).sum = issued .fast 10 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := stored distinct selectedBranch (s := s12) rfl
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,eq⟩

theorem exactReadback :
    ∃ u m v, execute keys (initial seed) selected = some u ∧
      run empty (programAt 0 selected) = some m ∧ TotalWords.hidden m.totals = some v ∧
      value v = 0 ∧ balance u.book.live = 0 ∧
      s12.balances = keys.map (AccountJournal.balances m.accounts) := by
  obtain ⟨u,m,v,ok,read,done,words,eq,accounts,_⟩ :=
    stored distinct selectedBranch (s := s12) rfl
  have zero : s12.hidden = 0 := by decide +kernel
  exact ⟨u,m,v,ok,done,words,eq.trans zero, (read.hidden (executed ok)).symm.trans zero,accounts⟩

theorem replaced :
    ∃ q u v, Trace keys commonRows q ∧ execute keys q [r5,r6] = some u ∧
      execute keys q [r7,r8,r9,r10,r11,r12] = some v ∧
      balance u.book.live = 500000000000000000 ∧ balance v.book.live = 0 ∧
      u.book.markers.reverse = [1,2] ∧ v.book.markers.reverse = [1,3,4] := by
  obtain ⟨u,old,l⟩ := ending oldBranch (s := s6) rfl
  obtain ⟨v,new,n⟩ := ending selectedBranch (s := s12) rfl
  obtain ⟨q,path,first,second,_⟩ :=
    alternative (pre := commonRows) (left := [r5,r6]) (right := [r7,r8,r9,r10,r11,r12]) old new
  exact ⟨q,u,v,path,first,second,(l.hidden (executed old)).symm.trans branchBalances.1,
    (n.hidden (executed new)).symm.trans (by decide +kernel),l.marks.symm,n.marks.symm⟩

end Sample

#print axioms ending
#print axioms allBurns
#print axioms Agrees.hidden
#print axioms stored
#print axioms Sample.branchBalances
#print axioms Sample.branchMarkers
#print axioms Sample.selectedMoney
#print axioms Sample.exactReadback
#print axioms Sample.replaced

end Ghost.PrivateSettlement
