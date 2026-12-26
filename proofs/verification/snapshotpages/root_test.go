package rawdb

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
)

// The iterator's previous value ceases to belong to the caller on Next
// and Release. Overwrite it to check the observed bytes after both events.
type rootScript struct {
	leafProbe
	rows     []leafProbe
	advances int
}

func (s *rootScript) Next() bool {
	clear(s.value)
	s.advances++
	if s.advances > len(s.rows) {
		return false
	}
	row := s.rows[s.advances-1]
	s.key, s.value, s.err, s.valueErr = row.key, row.value, row.err, row.valueErr
	return s.key != nil
}

func (s *rootScript) Release() {
	clear(s.value)
	s.leafProbe.Release()
}

func TestOrderedRootProjection(t *testing.T) {
	early, late := errors.New("advance"), errors.New("value")
	stem := []byte{65, 66}
	const first = 4096
	var trials []string
	for _, scenario := range []string{"all", "empty", "gap", "short", "long", "nil", "advance", "value", "last"} {
		var events []string
		it := new(rootScript)
		for i := 0; i < 3; i++ {
			pos, size := first+i, common.HashLength
			var row leafProbe
			if scenario == "empty" && i == 0 || scenario == "gap" && i == 1 {
				pos++
			}
			if scenario == "last" && i == 2 {
				row.valueErr = late
			}
			if i == 1 {
				switch scenario {
				case "short":
					size--
				case "long":
					size++
				case "advance":
					row.err = early
				case "value":
					row.valueErr = late
				}
			}
			row.key = binary.BigEndian.AppendUint32(stem, uint32(pos))
			row.value = bytes.Repeat([]byte{byte(i + 1)}, size)
			answer := fmt.Sprintf(".found (List.replicate %d %d)", size, i+1)
			if scenario == "nil" && i == 1 {
				row.value = nil
				answer = ".absent"
			}
			if row.valueErr != nil {
				answer = ".failed 2"
			}
			event := fmt.Sprintf(".key 6 [65,66] %d (%s)", pos, answer)
			if row.err != nil {
				event = ".failed 1"
			}
			events = append(events, event)
			it.rows = append(it.rows, row)
		}
		r := GhostTreeLeafRange{it: it, prefix: stem}
		dst := make([]common.Hash, first+len(events))
		next, err := r.copyPageRoots(dst, first, len(dst))
		failure := "none"
		switch err {
		case early:
			failure = "some 1"
		case late:
			failure = "some 2"
		case nil:
		default:
			t.Fatal(err)
		}
		var values []string
		for _, root := range dst[first:next] {
			if !bytes.Equal(root[:], bytes.Repeat(root[:1], common.HashLength)) {
				t.Fatal("unequal bytes")
			}
			values = append(values, fmt.Sprintf("List.replicate 32 %d", root[0]))
		}
		trials = append(trials, fmt.Sprintf("  ⟨%d,[%s],%d,[%s],%s,%d,%d⟩", first,
			strings.Join(events, ","), next, strings.Join(values, ","), failure, it.advances, it.releases))
	}
	const start = "import PageRootCopy\n\nnamespace Ghost.SnapshotPages\n\n" +
		"structure RootTrial where\n  first : Nat\n  probes : List Probe\n  next : Nat\n" +
		"  values : List Bytes\n  failure : Option Nat\n  advances : Nat\n  releases : Nat\n\n" +
		"def rootTrials : List RootTrial := [\n"
	text := start + strings.Join(trials, ",\n") + "]\n\nend Ghost.SnapshotPages\n"
	if err := os.WriteFile(os.Getenv("GHOST_ROOT_ROWS"), []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
}
