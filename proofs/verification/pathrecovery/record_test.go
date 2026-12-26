// Overlay in triedb/pathdb. Export the exact byte streams and decoded
// account associations to the external state recovery test.
package pathdb

import (
	"bytes"
	"fmt"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/trie/triestate"
)

func ProjectHistoryBytes(b []byte) string {
	return strings.ReplaceAll(fmt.Sprint(b), " ", ",")
}

func projectHistory(h *history) string {
	var flags, rows []string
	for _, a := range h.meta.incomplete {
		flags = append(flags, a.Big().String())
	}
	for _, a := range h.accountList {
		var slots []string
		for _, key := range h.storageList[a] {
			slots = append(slots, fmt.Sprintf("⟨%s,%s⟩", key.Big(), ProjectHistoryBytes(h.storages[a][key])))
		}
		rows = append(rows, fmt.Sprintf("⟨%s,%s,[%s]⟩", a.Big(), ProjectHistoryBytes(h.accounts[a]), strings.Join(slots, ",")))
	}
	return fmt.Sprintf("⟨⟨%s,%s,%d,[%s]⟩,[%s]⟩", h.meta.parent.Big(), h.meta.root.Big(), h.meta.block,
		strings.Join(flags, ","), strings.Join(rows, ","))
}

func projectTables(h *history) [][]byte {
	acc, slots, ai, si := h.encode()
	return [][]byte{h.meta.encode(), ai, si, acc, slots}
}

func projectArchive(t *testing.T, h *history, tables [][]byte) string {
	var fields []string
	for i, b := range projectTables(h) {
		if !bytes.Equal(tables[i], b) {
			t.Fatalf("history table %d did not round trip", i)
		}
		fields = append(fields, ProjectHistoryBytes(tables[i]))
	}
	return fmt.Sprintf("⟨%s,\n   ⟨%s⟩⟩", projectHistory(h), strings.Join(fields, ","))
}

func ProjectRecoveryHistory(t *testing.T, freezer *rawdb.ResettableFreezer, id uint64) string {
	head, ai, si, acc, storage, err := rawdb.ReadStateHistory(freezer, id)
	if err != nil {
		t.Fatal(err)
	}
	h, err := readHistory(freezer, id)
	if err != nil {
		t.Fatal(err)
	}
	return projectArchive(t, h, [][]byte{head, ai, si, acc, storage})
}

// Independently exercise metadata flags, an all-zero address, high bytes,
// missing account payloads and a zero-length slot between nonempty slots.
func ProjectFlaggedHistory(t *testing.T) string {
	x, y, z := common.Address{}, common.Address{19: 9}, common.Address{0: 255, 19: 1}
	k1, k2, k3 := common.Hash{31: 1}, common.Hash{31: 2}, common.Hash{0: 255, 31: 7}
	changes := triestate.New(map[common.Address][]byte{z: nil, x: {0x80}, y: {0x81, 0x81}},
		map[common.Address]map[common.Hash][]byte{x: {k3: {0x81, 0x80}, k2: nil, k1: {42}}, z: {k3: nil}},
		map[common.Address]struct{}{z: {}, x: {}})
	h := newHistory(common.Hash{0: 0x80}, common.Hash{31: 20}, uint64(1)<<63+17, changes)
	tables := projectTables(h)
	read := &history{meta: &meta{}}
	if err := read.meta.decode(tables[0]); err != nil {
		t.Fatal(err)
	}
	if err := read.decode(tables[3], tables[4], tables[1], tables[2]); err != nil {
		t.Fatal(err)
	}
	if projectHistory(read) != projectHistory(h) {
		t.Fatal("decoded associations changed")
	}
	return projectArchive(t, read, tables)
}
