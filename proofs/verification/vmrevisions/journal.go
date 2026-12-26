// Test overlay only. Read the live undo journal without taking a snapshot.
package state

import (
	"fmt"
	"strings"

	"github.com/ethereum/go-ethereum/common"
)

func journalList(rows []string) string {
	return "[" + strings.Join(rows, ",") + "]"
}

func (s *StateDB) CallJournalTrace(sender, caller, peer common.Address) string {
	next, ids := s.SharedCallRevisions()
	var live, indices, entries []string
	for i, id := range ids {
		live = append(live, fmt.Sprint(id))
		indices = append(indices, fmt.Sprint(s.validRevisions[i].journalIndex))
	}
	for _, item := range s.journal.entries {
		var row string
		switch e := item.(type) {
		case balanceChange:
			row = fmt.Sprintf(".balance %s %s", e.account.Big(), e.prev.ToBig())
		case nonceChange:
			row = fmt.Sprintf(".nonce %s %d", e.account.Big(), e.prev)
		case storageChange:
			row = fmt.Sprintf(".store %s %s %s", e.account.Big(), e.key.Big(), e.prevalue.Big())
		case transientStorageChange:
			row = fmt.Sprintf(".temp %s %s %s", e.account.Big(), e.key.Big(), e.prevalue.Big())
		case accessListAddAccountChange:
			row = fmt.Sprintf(".account %s", e.address.Big())
		case accessListAddSlotChange:
			row = fmt.Sprintf(".slot %s %s", e.address.Big(), e.slot.Big())
		case refundChange:
			row = fmt.Sprintf(".refund %d", e.prev)
		case addLogChange:
			if e.txhash != s.thash || s.txIndex != 1 {
				panic("wrong transaction in journal sample")
			}
			row = ".log 1"
		default:
			panic(fmt.Sprintf("unexpected synthetic journal entry %T", e))
		}
		entries = append(entries, row)
	}
	return fmt.Sprintf("⟨⟨%d,%s⟩,%s,%s,%d,%d,%d⟩", next, journalList(live), journalList(indices), journalList(entries),
		s.journal.dirties[sender], s.journal.dirties[caller], s.journal.dirties[peer])
}
