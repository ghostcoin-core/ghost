// Compiled only via the synthetic replay overlay in package state.
// Copy the revision IDs without creating an additional snapshot.
package state

func (s *StateDB) SharedCallRevisions() (int, []int) {
	ids := make([]int, len(s.validRevisions))
	for i, r := range s.validRevisions {
		ids[i] = r.id
	}
	return s.nextRevisionId, ids
}
