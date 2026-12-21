-- Public value constructors and binding rows in both source trees.
namespace Ghost.Frame

structure Layout where
  tag : List Nat
  code : List Nat
  widths : List Nat
  order : List Nat
  start : List Nat
  size : Nat

-- root, marker, remainder, recipient, out, fee, rule, remainder_note
def oldCoin : Layout := ⟨[28, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49],
  [1, 1, 2, 1, 1], [32, 32, 32, 20, 32, 32, 32, 156], [0, 1, 2, 7, 3, 4, 5, 6], [], 415⟩
-- root, marker, remainder, recipient, out, fee, remainder_note, remainder_tag
def coin : Layout := ⟨[28, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 50],
  [1, 2, 2, 1, 1], [32, 32, 32, 20, 32, 32, 380, 16], [0, 1, 2, 6, 3, 4, 5, 7], [], 623⟩
-- root, marker, party, fee, rule, cf
def release : Layout := ⟨[28, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49],
  [2, 1, 2, 2, 2], [32, 32, 32, 32, 32, 32], [0, 1, 2, 3, 4, 5], [2], 239⟩
-- root, marker, party, fee, rule, cf
def revoke : Layout := ⟨[28, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49],
  [2, 1, 2, 2, 3], [32, 32, 32, 32, 32, 32], [0, 1, 2, 3, 4, 5], [3], 239⟩
-- root, marker_set_root, verifier, challenge, cf
def hold : Layout := ⟨[21, 103, 104, 111, 115, 116, 47, 104, 111, 108, 100, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49],
  [3, 1, 2, 2, 4], [32, 32, 32, 32, 32], [0, 1, 2, 3, 4], [2, 2], 207⟩
-- root, marker, remainder, out, fee, policy_address, policy_codehash, params_hash, action_tag, action_salt, instr, remainder_note
def policy : Layout := ⟨[30, 103, 104, 111, 115, 116, 47, 112, 111, 108, 105, 99, 121, 45, 114, 101, 118, 101, 97, 108, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49],
  [4, 1, 2, 1, 5], [32, 32, 32, 32, 32, 20, 32, 32, 32, 32, 32, 380], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [], 767⟩
-- policy_address, marker, action_nonce, action_tag, action_salt, expected_remaining, debit, expiry, calldata_hash
def action : Layout := ⟨[23, 103, 104, 111, 115, 116, 47, 97, 99, 116, 105, 111, 110, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49],
  [5, 1, 6], [20, 32, 8, 32, 32, 32, 32, 8, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8], [], 273⟩
-- policy_address, y, context
def preimage : Layout := ⟨[25, 103, 104, 111, 115, 116, 47, 112, 114, 101, 105, 109, 97, 103, 101, 45, 98, 105, 110, 100, 105, 110, 103, 47, 118, 49],
  [6, 1, 7], [20, 32, 64], [0, 1, 2], [], 161⟩

end Ghost.Frame
