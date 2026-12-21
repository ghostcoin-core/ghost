-- Direct SetState call sites in the selected packages.
-- core/genesis.go gaFlush statedb.SetState(addr, key, value)
-- core/genesis.go gaHash statedb.SetState(addr, key, value)
-- core/ghostpriv/escrow.go writeEscrowSlot st.SetState(ghost.EscrowAccount, EscrowSlotKey(marker, byte(i)), w)
-- core/ghostpriv/ghostpriv.go addTotal st.SetState(ghost.PrivTotalsAccount, key, common.Hash(sum.Bytes32()))
-- core/ghostpriv/ghostpriv.go subTotal st.SetState(ghost.PrivTotalsAccount, key, common.Hash(new(uint256.Int).Sub(cur, v).Bytes32()))
-- core/ghosttree/indexedset.go commit s.st.SetState(addr, key, s.writes[key])
-- core/ghosttree/lookupdigest.go noteBlockStart st.SetState(addr, recordKey(list, recordHeight), word(height+1))
-- core/ghosttree/lookupdigest.go noteBlockStart st.SetState(addr, recordKey(list, recordStart), word(start))
-- core/ghosttree/tree.go MarkSpent st.SetState(addr, marker, word(1))
-- core/ghosttree/tree.go store st.SetState(addr, Slot(slot), after)
-- core/state_transition.go recordKeyIdentity st.state.SetState(types.GhostKeyRegistryAccount, key, identity)
-- core/state_transition.go recordKeyIdentity st.state.SetState(types.GhostKeyRegistryAccount, mldsaKey, st.msg.GhostMLDSAKeyHash)
-- core/state_transition.go recordKeyIdentity st.state.SetState(types.GhostKeyRegistryAccount, schemeKey, schemeWord)
-- core/vm/evmc.go SetStorage host.env.StateDB.SetState(addr, key, common.BytesToHash(value.Bytes()))
-- core/vm/instructions.go opSstore interpreter.evm.StateDB.SetState(scope.Contract.Address(), loc.Bytes32(), val.Bytes32())
-- params/ghost/policy.go RegisterPolicy st.SetState(PolicyRegistryAccount, PolicyRegistryKey(addr, PolicyRegistryCodeHashWord), codeHash)
-- params/ghost/policy.go RegisterPolicy st.SetState(PolicyRegistryAccount, PolicyRegistryKey(addr, PolicyRegistryFlagWord), flag)
import MarkerStep

namespace Ghost.Writes
open Spend

def sites : Nat := 17
def nodeCoinTreeAccount : Address := 0x67686f7374000000000000000000000000000001
def nodeDataTreeAccount : Address := 0x67686f7374000000000000000000000000000002
def nodeCoinMarkerAccount : Address := 0x67686f7374000000000000000000000000000003
def nodeDataMarkerAccount : Address := 0x67686f7374000000000000000000000000000004
def nodePrivTotalsAccount : Address := 0x67686f7374000000000000000000000000000006
def nodeEscrowAccount : Address := 0x67686f7374000000000000000000000000000008
def nodeGhostKeyRegistryAccount : Address := 0x67686f737400000000000000000000000000000b
def nodePolicyRegistryAccount : Address := 0x67686f7374000000000000000000000000000009
def blocked : List Nat := [0x31, 0x47, 0xf2, 0xf4, 0xf0, 0xf5, 0xff, 0x49, 0x4a]
def codeSSTORE : Nat := 0x55
def codeCALLCODE : Nat := 0xf2
def codeDELEGATECALL : Nat := 0xf4
def codeCREATE : Nat := 0xf0
def codeCREATE2 : Nat := 0xf5
def codeSELFDESTRUCT : Nat := 0xff
def nodeTagCoinMarkerSetSlot : List Nat := [29, 103, 104, 111, 115, 116, 47, 99, 111, 105, 110, 45, 109, 97, 114, 107, 101, 114, 45, 115, 101, 116, 45, 115, 108, 111, 116, 47, 118, 49]
def nodeTagMarkerSetSlot : List Nat := [29, 103, 104, 111, 115, 116, 47, 100, 97, 116, 97, 45, 109, 97, 114, 107, 101, 114, 45, 115, 101, 116, 45, 115, 108, 111, 116, 47, 118, 49]
def nodeTagBlockLookupSlot : List Nat := [26, 103, 104, 111, 115, 116, 47, 98, 108, 111, 99, 107, 45, 108, 111, 111, 107, 117, 112, 45, 115, 108, 111, 116, 47, 118, 49]

end Ghost.Writes
