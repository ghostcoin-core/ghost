import PositionStep

namespace Ghost.Opening

theorem positionRange {n} (limit : n < 2^64) :
    0 < positionWidth n ∧ positionWidth n ≤ 8 ∧ n < 256^(positionWidth n) := by
  unfold positionWidth
  repeat' first | split | omega

theorem encodedUnique {i j} (a : i < 2^64) (b : j < 2^64)
    (same : encodePosition i = encodePosition j) : i = j := by
  have h := positionRange a
  have k := positionRange b
  unfold encodePosition at same
  repeat' split at same
  all_goals simp only [List.cons.injEq] at same
  all_goals try omega
  have w : positionWidth i = positionWidth j := by omega
  have e := same.2
  rw [w] at e
  exact fixedSame (w ▸ h.2.2) k.2.2 e

def regroup : List Nat → List Nat
  | hi :: lo :: rest => (hi * 16 + lo) :: regroup rest
  | _ => []

theorem readKey (xs : List Nat) : regroup (pathKey xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [pathKey,regroup,ih]
    rw [show a / 16 * 16 + a % 16 = a by omega]

abbrev TxIndex := Fin (2^64)
def route (i : TxIndex) := pathKey (encodePosition i.val)

theorem routeUnique {i j} (same : route i = route j) : i = j := by
  have e := congrArg regroup same
  unfold route at e
  rw [readKey,readKey] at e
  exact Fin.ext (encodedUnique i.isLt j.isLt e)

theorem fitsGas {K u} (ok : Verified K u) {before : Nat}
    (limit : before + u.gas ≤ blockCeiling) :
    256^3 ≤ before + u.gas ∧ before + u.gas < 256^4 := by
  unfold blockCeiling at limit
  rcases standardType ok with c | d <;> omega

theorem oneOrdinary {K L u v} (a : Verified K u) (b : Verified L v) :
    blockCeiling < u.gas + v.gas := by
  unfold blockCeiling
  rcases standardType a with c | d <;> rcases standardType b with e | f <;> omega

end Ghost.Opening
#print axioms Ghost.Opening.positionRange
#print axioms Ghost.Opening.encodedUnique
#print axioms Ghost.Opening.readKey
#print axioms Ghost.Opening.routeUnique
#print axioms Ghost.Opening.fitsGas
#print axioms Ghost.Opening.oneOrdinary
