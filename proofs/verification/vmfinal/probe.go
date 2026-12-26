// Test-only access to live state object caches and the ordered storage
// prevalues in the active journal. Neither probe creates a new revision.
package state

import (
	"fmt"
	"strings"

	"github.com/ethereum/go-ethereum/common"
)

func (s *StateDB) FinalCleared() bool {
	return s.refund == 0 && len(s.journal.entries) == 0 && len(s.journal.dirties) == 0 && len(s.validRevisions) == 0
}

func (s *StateDB) FinalStorageLog(addr common.Address) string {
	var entries []string
	for _, item := range s.journal.entries {
		if entry, ok := item.(storageChange); ok && *entry.account == addr {
			entries = append(entries, fmt.Sprintf("(%s,%s)", entry.key.Big(), entry.prevalue.Big()))
		}
	}
	if count, marked := s.journal.dirties[addr]; count != len(entries) || marked != (len(entries) != 0) {
		panic("contract dirties disagree with surviving storage changes")
	}
	return "[" + strings.Join(entries, ",") + "]"
}

func (s *StateDB) FinalStorageCells(addr common.Address) string {
	obj := s.getStateObject(addr)
	if obj == nil || obj.deleted || obj.selfDestructed {
		panic("expected a live contract")
	}
	format := func(m Storage, key common.Hash) string {
		if v, ok := m[key]; ok {
			return "some " + v.Big().String()
		}
		return "none"
	}
	var rows []string
	for i := byte(0); i < 3; i++ {
		key := common.Hash{31: i}
		rows = append(rows, fmt.Sprintf("⟨%s,%s,%s,%s⟩", s.GetState(addr, key).Big(),
			s.GetCommittedState(addr, key).Big(), format(obj.dirtyStorage, key), format(obj.pendingStorage, key)))
	}
	_, waiting := s.stateObjectsPending[addr]
	return fmt.Sprintf("⟨%t,[%s]⟩", waiting, strings.Join(rows, ","))
}
