import Included

/- A strict subset of the node codec. Each child of a branch or extension
   must be absent or a hash. We do not need embedded trie nodes for the
   ordinary typed receipts or transactions in the examples. -/
namespace Ghost.Opening

private def payload (n : Nat) (xs : RlpBytes) : Option (RlpBytes × RlpBytes) :=
  if n ≤ xs.length then some (xs.take n,xs.drop n) else none

private def splitLength (base tag : Nat) (rest : RlpBytes) :
    Option (RlpBytes × RlpBytes) := do
  if tag < base ∨ base + 64 ≤ tag then return ← none
  let n := tag - base
  if n < 56 then
    if base = 128 ∧ n = 1 ∧ rest.headD 0 < 128 then return ← none
    return ← payload n rest
  let (digits,values) ← payload (n-55) rest
  if digits.headD 0 = 0 then return ← none
  let length := digits.foldl (fun a b => a*256 + b) 0
  if length < 56 then return ← none
  payload length values

private def nextString : RlpBytes → Option (RlpBytes × RlpBytes)
  | [] => none
  | tag :: rest => if tag < 128 then some ([tag],rest) else splitLength 128 tag rest

private def items : Nat → RlpBytes → Option (List RlpBytes)
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, x :: xs => do
      let (value,rest) ← nextString (x :: xs)
      return value :: (← items n rest)

def decodeItems : RlpBytes → Option (List RlpBytes)
  | [] => none
  | tag :: rest => do
      if rest.any (· ≥ 256) then return ← none
      let (body,[]) ← splitLength 192 tag rest | none
      items 17 body

private def down (k d : RlpBytes) :=
  if d.length = 32 then some (Hop.child k d) else none

def shortHop (key compact value : RlpBytes) : Option Hop := do
  let flag :: rest := compact | none
  let leaf := flag / 16 ≥ 2
  let even := flag / 16 % 2 = 0
  if flag ≥ 64 ∨ (even ∧ flag % 16 ≠ 0) then return ← none
  let part := (if even then [] else [flag % 16]) ++ pathKey rest
  if leaf then
    if value = [] then return ← none
    return if part = key then .value value else .absent
  let chunk := part.dropLast
  if chunk = [] ∨ value.length ≠ 32 then return ← none
  if key.take chunk.length ≠ chunk then return .absent
  down (key.drop chunk.length) value

def branchHop (key : RlpBytes) (entries : List RlpBytes) : Option Hop := do
  if entries.length ≠ 17 then return ← none
  if (entries.take 16).any (fun x => x.length ≠ 32 ∧ x ≠ []) then return ← none
  let index :: rest := key | none
  let value ← entries[index]?
  if value = [] then return .absent
  if index = 16 then
    if rest ≠ [] then return ← none
    return .value value
  down rest value

def decodeChild (node key : RlpBytes) : Option Hop := do
  let children ← decodeItems node
  match children with
  | [compact,value] => shortHop key compact value
  | _ => branchHop key children

def decodePath (node key : RlpBytes) : Option Hop :=
  match decodeChild node key with
  | some (.child rest d) =>
      if rest.length < key.length then some (.child rest d) else none
  | other => other

theorem decodingProgress : advances decodePath := by
  intro n k xs d ok
  unfold decodePath at ok
  cases h : decodeChild n k with
  | none => simp [h] at ok
  | some hop =>
    cases hop with
    | absent | value => simp [h] at ok
    | child rest digest =>
      rw [h] at ok
      simp only at ok
      split at ok <;> try contradiction
      rename_i lt
      cases ok
      exact lt

theorem lookupBound {H r i p v} (ok : authentic H decodePath r i p v) : p.length ≤ 20 :=
  proofBound decodingProgress ok

theorem bothBound {K H s p} (ok : Included K H decodePath s p) :
    p.txPath.length + p.receiptPath.length ≤ 40 :=
  pairBound decodingProgress ok

end Ghost.Opening
#print axioms Ghost.Opening.decodingProgress
#print axioms Ghost.Opening.lookupBound
#print axioms Ghost.Opening.bothBound
