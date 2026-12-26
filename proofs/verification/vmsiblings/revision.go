// Test overlay only. Keep the entire live revision stack and absolute
// offsets, including gaps in IDs left by failed calls.
package state

import (
	"fmt"
	"strings"

	"github.com/ethereum/go-ethereum/common"
)

func (s *StateDB) SiblingSnapshot(sender, parent, peer common.Address) string {
	var indices []string
	for _, r := range s.validRevisions {
		indices = append(indices, fmt.Sprintf("⟨%d,%d⟩", r.id, r.journalIndex))
	}
	return fmt.Sprintf("⟨%d,[%s],%d,%d,%d,%d⟩", s.nextRevisionId, strings.Join(indices, ","),
		len(s.journal.entries), s.journal.dirties[sender], s.journal.dirties[parent], s.journal.dirties[peer])
}
