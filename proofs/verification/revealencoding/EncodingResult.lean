import EncodingSlices

namespace Ghost.RevealEncoding

theorem finishIff (checks : List (Option Fault)) (writes : List Write) (bytes : Bytes) :
    finish checks writes = .ok bytes ↔ first checks = none ∧ bytes = emit [] writes := by
  cases h : first checks <;> simp [finish,h,eq_comm]

theorem coinIff (x : Coin) (proof bytes : Bytes) (widths : x.Widths) :
    x.encode proof = .ok bytes ↔ x.Authorized proof.length ∧ bytes = x.packet proof := by
  rw [Coin.encode,finishIff,coinChecks]
  by_cases n : proof.length ≤ 1638400
  · rw [coinWrites _ _ widths n]
  · simp [Coin.Authorized,n]

theorem dataIff (x : Data) (proof bytes : Bytes) (widths : x.Widths) :
    x.encode proof = .ok bytes ↔ x.Authorized proof.length ∧ bytes = x.packet proof := by
  rw [Data.encode,finishIff,dataChecks]
  by_cases n : proof.length ≤ 1638400
  · rw [dataWrites _ _ widths n]
  · simp [Data.Authorized,n]

theorem trackedIff (now : Chain) (digest : Bytes → Bytes) (result : Except Fault Bytes)
    (bytes : Bytes) (ticket : Pending) :
    track now digest result = .ok (bytes,ticket) ↔
      result = .ok bytes ∧ ticket.network = now.tip.network ∧ ticket.hash = digest bytes := by
  cases result with
  | error e => simp [track]
  | ok b =>
    cases ticket
    simp [track]
    intro eq
    subst bytes
    simp [eq_comm]

theorem coinTracked (x : Coin) (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : Pending)
    (w : x.Widths) :
    x.tracked digest proof = .ok (bytes,ticket) ↔
      x.Authorized proof.length ∧ bytes = x.packet proof ∧
      ticket.network = x.now.tip.network ∧ ticket.hash = digest bytes := by
  rw [Coin.tracked,trackedIff,coinIff _ _ _ w,and_assoc]

theorem dataTracked (x : Data) (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : Pending)
    (w : x.Widths) :
    x.tracked digest proof = .ok (bytes,ticket) ↔
      x.Authorized proof.length ∧ bytes = x.packet proof ∧
      ticket.network = x.now.tip.network ∧ ticket.hash = digest bytes := by
  rw [Data.tracked,trackedIff,dataIff _ _ _ w,and_assoc]

theorem failedBeforeTrack (now : Chain) (digest : Bytes → Bytes)
    (checks : List (Option Fault)) (writes : List Write) (e : Fault) :
    track now digest (finish checks writes) = .error e ↔ first checks = some e := by
  cases h : first checks <;> simp [finish,track,h]

theorem coinError (x : Coin) (digest : Bytes → Bytes) (proof : Bytes) (e : Fault) :
    x.tracked digest proof = .error e ↔
      ∃ n rest, x.checks proof.length = List.replicate n none ++ (some e :: rest) := by
  rw [Coin.tracked,Coin.encode,failedBeforeTrack,firstFailure]

theorem dataError (x : Data) (digest : Bytes → Bytes) (proof : Bytes) (e : Fault) :
    x.tracked digest proof = .error e ↔
      ∃ n rest, x.checks proof.length = List.replicate n none ++ (some e :: rest) := by
  rw [Data.tracked,Data.encode,failedBeforeTrack,firstFailure]

-- Ordering is observable even if several observations fail together.
theorem wrongCoinNetwork (x : Coin) (n : Nat) (h : x.now.tip.network ≠ x.network) :
    first (x.checks n) = some .wrongContext := by
  simp [Coin.checks,first,stop,h]

theorem staleData (x : Data) (n : Nat) (h : x.now.tip ≠ x.recordTip) :
    first (x.checks n) = some .wrongTip := by
  simp [Data.checks,Data.recover,first,h]

theorem spentBeforeNetwork (x : Data) (n : Nat) (fresh : x.now.tip = x.recordTip)
    (spent : x.spent = true) :
    first (x.checks n) = some .spent := by
  simp [Data.checks,Data.recover,first,stop,fresh,spent]

theorem sameRoot (x : Coin) (eq : x.status.root = x.root) : x.Reusable :=
  Or.inl eq

theorem noOversizedCoin (x : Coin) (proof bytes : Bytes) (tooBig : 1638400 < proof.length) :
    x.encode proof ≠ .ok bytes := by
  rw [Ne,Coin.encode,finishIff,coinChecks]
  simp [Coin.Authorized,Nat.not_le.mpr tooBig]

theorem noOversizedData (x : Data) (proof bytes : Bytes) (tooBig : 1638400 < proof.length) :
    x.encode proof ≠ .ok bytes := by
  rw [Ne,Data.encode,finishIff,dataChecks]
  simp [Data.Authorized,Nat.not_le.mpr tooBig]

#print axioms finishIff
#print axioms coinIff
#print axioms dataIff
#print axioms trackedIff
#print axioms coinTracked
#print axioms dataTracked
#print axioms failedBeforeTrack
#print axioms coinError
#print axioms dataError
#print axioms wrongCoinNetwork
#print axioms staleData
#print axioms spentBeforeNetwork
#print axioms sameRoot
#print axioms noOversizedCoin
#print axioms noOversizedData

end Ghost.RevealEncoding
