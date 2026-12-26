import ValueSplit
import ValueSupport

namespace Ghost.ValueFlow

open Ghost.AccountJournal (DB nodeRevert nodeSnapshot nodeRewind balances)
open Ghost.TotalWords (Store)
open Ghost.Opening (Holder)

-- The Go model keeps a revision index for account writes. The counter
-- store models the enclosing StateDB snapshot as an immutable value.
-- Dirty increments outside reversible entries need not roll back.
def fork (db : DB) (t : Machine) : DB :=
  {(nodeSnapshot db).2 with current := t.accounts}

def startView (db : DB) (ts : Store) := observe ⟨db.current,ts⟩

variable {db : DB} {ts : Store} {t : Machine} {ps qs : List Op}

theorem savedEntries (h : run ⟨db.current,ts⟩ ps = some t) :
    nodeRewind t.accounts.journal db.current.journal.entries.length = some db.current.journal := by
  have eq := (fields h).1
  rw [← eq]
  exact AccountJournal.rewindWrites _ _

theorem revertIndex (h : run ⟨db.current,ts⟩ ps = some t)
    (fresh : ∀ r ∈ db.live, r.id < db.nextId) :
    nodeRevert (fork db t) db.nextId =
      some ⟨⟨db.current.journal,t.accounts.extra⟩,db.live,db.nextId + 1⟩ := by
  have eq := (fields h).1
  unfold fork
  rw [← eq]
  exact AccountJournal.snapshotWrites db (moneyOps ps) fresh

theorem restored (h : run ⟨db.current,ts⟩ ps = some t)
    (fresh : ∀ r ∈ db.live, r.id < db.nextId) :
    ∃ prior, nodeRevert (fork db t) db.nextId = some prior ∧
      prior.live = db.live ∧ prior.current.journal = db.current.journal ∧
      prior.nextId = db.nextId + 1 ∧ prior.current.extra = t.accounts.extra ∧
      startView prior (TotalWords.settle false ts (storedOps ps)) = startView db ts :=
  ⟨_,revertIndex h fresh,rfl,rfl,rfl,rfl,rfl⟩

theorem afterFailure {p : Op} (h : run ⟨db.current,ts⟩ ps = some t)
    (bad : write t p = none) (fresh : ∀ r ∈ db.live, r.id < db.nextId) :
    run ⟨db.current,ts⟩ (ps ++ p :: qs) = none ∧
    ∃ prior, nodeRevert (fork db t) db.nextId = some prior ∧
      startView prior (TotalWords.settle true ts (storedOps (ps ++ p :: qs))) = startView db ts := by
  have fail : run ⟨db.current,ts⟩ (ps ++ p :: qs) = none := by
    unfold run at h ⊢
    rw [append,h]
    simp [interpret,bad]
  have failed := (onlyCountersFail _ _).mp fail
  refine ⟨fail,_,revertIndex h fresh,?_⟩
  change TotalWords.execute ts _ = none at failed
  rw [TotalWords.settle,failed]
  rfl

theorem resumed (h : run ⟨db.current,ts⟩ ps = some t)
    (fresh : ∀ r ∈ db.live, r.id < db.nextId) {v : View}
    (rest : inspect (startView db ts) qs = some v) :
    ∃ prior next, nodeRevert (fork db t) db.nextId = some prior ∧
        run ⟨prior.current,ts⟩ qs = some next ∧ observe next = v := by
  obtain ⟨prior,r,_,_,_,_,e⟩ := restored h fresh
  obtain ⟨next,actual,last⟩ := exactRun e rest
  exact ⟨prior,next,r,actual,last⟩

theorem uninterrupted (h : run ⟨db.current,ts⟩ ps = some t) (fresh : ∀ r ∈ db.live, r.id < db.nextId)
    {a b : Machine} {v : View} (rest : inspect (startView db ts) qs = some v)
    (direct : run ⟨db.current,ts⟩ qs = some a) {prior : DB}
    (reverted : nodeRevert (fork db t) db.nextId = some prior)
    (again : run ⟨prior.current,ts⟩ qs = some b) :
    observe b = observe a := by
  have same : observe ⟨prior.current,ts⟩ = startView db ts := by
    rw [revertIndex h fresh] at reverted
    cases reverted
    rfl
  exact (uniqueView same rest again).trans
    (uniqueView rfl rest direct).symm

#print axioms savedEntries
#print axioms revertIndex
#print axioms restored
#print axioms afterFailure
#print axioms resumed
#print axioms uninterrupted

end Ghost.ValueFlow
