package ghosttree

import (
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/ethdb"
)

var (
	tailClosed = errors.New("closed")
	tailFailed = errors.New("read failed")
)

// Only acquisition and the reader type are substituted in the observation
// copy. Point reads use mustRead and rawdb, both paths use storedValue.
type tailScript struct {
	ethdb.Database
	first, at uint32
	issue     string
	active    bool
	actions   []string
	borrowed  []byte
}

func observeTailOpen(db ethdb.Database, kind uint8, index uint64, first uint32) (*tailScript, error) {
	d := db.(*tailScript)
	if kind != uint8(Data) || index != math.MaxUint64 || first != d.first || d.active {
		panic("unexpected acquisition")
	}
	switch d.issue {
	case "wrapped":
		return nil, nil
	case "closed":
		return nil, tailClosed
	}
	d.active = true
	return d, nil
}

func (d *tailScript) value(i uint32) ([]byte, error) {
	height := uint64(7)
	if i == d.at {
		switch d.issue {
		case "missing":
			return nil, nil
		case "short":
			return []byte{1, 2, 3}, nil
		case "failure", "retryFailure":
			return nil, tailFailed
		case "height", "retryHeight":
			height = 8
		}
	}
	b := byte(i - d.first + 1)
	s := stored{number: height, leaf: common.Hash{b}, note: [NoteBytes]byte{b, 7, 11, 23}}
	if i%2 != 0 {
		s.salt = new([SaltBytes]byte)
	}
	return s.encode(), nil
}

func (d *tailScript) Next(i uint32) ([]byte, error) {
	if !d.active {
		panic("advance after release")
	}
	d.actions = append(d.actions, fmt.Sprintf(".advance %d", i))
	if i == d.at && (d.issue == "gap" || d.issue == "retryFailure" || d.issue == "retryHeight") {
		return nil, nil
	}
	value, err := d.value(i)
	if value == nil {
		return nil, err
	}
	d.borrowed = append(d.borrowed[:0], value...)
	return d.borrowed, err
}

func (d *tailScript) Release() {
	if d.active {
		d.active = false
		d.actions = append(d.actions, ".release")
		clear(d.borrowed)
	}
}

func (d *tailScript) position(key []byte) uint32 {
	if d.active {
		panic("point read before release")
	}
	suffix := key[len(key)-13:]
	if suffix[0] != uint8(Data) || binary.BigEndian.Uint64(suffix[1:]) != math.MaxUint64 {
		panic("wrong point key")
	}
	return binary.BigEndian.Uint32(suffix[9:])
}

func (d *tailScript) Has(key []byte) (bool, error) {
	i := d.position(key)
	d.actions = append(d.actions, fmt.Sprintf(".point %d", i))
	v, err := d.value(i)
	return v != nil, err
}
func (d *tailScript) Get(key []byte) ([]byte, error) { return d.value(d.position(key)) }

func TestTailReadProjection(t *testing.T) {
	var choices, reads []string
	choice := func(slots ...slot) {
		var entries []string
		for _, s := range slots {
			entries = append(entries, fmt.Sprintf("⟨%d,%d,%d⟩", uint8(s.kind), s.treeIndex, s.position))
		}
		choices = append(choices, fmt.Sprintf("  ⟨%s,[%s],%d⟩", entries[0], strings.Join(entries[1:], ","), restoreRunLength(slots)))
	}
	start := slot{Coin, 2, 15}
	choice(start)
	for _, stop := range []slot{{Coin, 2, 17}, {Coin, 2, 15}, {Coin, 2, 16}, {Coin, 2, 18}, {Data, 2, 17}, {Coin, 3, 17}, {CoinMarkers, 2, 17}} {
		choice(start, slot{Coin, 2, 16}, stop)
	}
	choice(slot{Data, 0, 4094}, slot{Data, 0, 4095}, slot{Data, 0, 4096})
	choice(slot{CoinMarkers, 5, 4095}, slot{CoinMarkers, 5, 4096})
	choice(slot{DataMarkers, 3, math.MaxUint32 - 1}, slot{DataMarkers, 3, math.MaxUint32}, slot{DataMarkers, 3, 0})
	choice(slot{Coin, math.MaxUint64, math.MaxUint32}, slot{Coin, 0, 0})

	trial := func(first uint32, size int, issue string, offset uint32) {
		t.Helper()
		d := &tailScript{first: first, at: first + offset, issue: issue}
		h := NewHistory(d)
		slots := make([]slot, size)
		for j := range slots {
			slots[j] = slot{Data, math.MaxUint64, first + uint32(j)}
		}
		if restoreRunLength(slots) != size {
			t.Fatal("fixture crosses a run")
		}
		prev := RestoreEntry{Index: 42, Position: 7, Leaf: common.Hash{99}}
		h.lock.RLock()
		out, err := h.observedTailRun(slots, 7, []RestoreEntry{prev})
		h.lock.RUnlock()
		if d.active || (err != nil && out != nil) {
			t.Fatal("outstanding reader or partial output")
		}
		var status string
		var values []string
		switch {
		case err == nil:
			if len(out) != size+1 || out[0] != prev {
				t.Fatal("wrong prefix")
			}
			status = "success"
			for j, v := range out[1:] {
				if v.Index != math.MaxUint64 || v.Position != first+uint32(j) || v.Leaf != (common.Hash{v.Leaf[0]}) {
					t.Fatalf("wrong entry %v", v)
				}
				values = append(values, fmt.Sprintf("⟨%d,%d,[%d,%d,%d]⟩", v.Position, v.Leaf[0], v.Tag[0], v.Tag[1], v.Tag[2]))
			}
		case err == tailClosed:
			status = "closed"
		case err == tailFailed:
			status = "failure"
		case errors.Is(err, ErrCorruptHistory) && strings.Contains(err.Error(), fmt.Sprintf("position %d missing", d.at)):
			status = "missing"
		case errors.Is(err, ErrCorruptHistory) && strings.Contains(err.Error(), "record of 3 bytes"):
			status = "short"
		case errors.Is(err, ErrCorruptHistory) && strings.Contains(err.Error(), fmt.Sprintf("position %d belongs to block 8, want 7", d.at)):
			status = "height"
		default:
			t.Fatal(err)
		}
		reads = append(reads, fmt.Sprintf("  ⟨%d,%d,.%s,%d,\n    ⟨[%s],.%s,[%s]⟩⟩", first, size, issue, d.at, strings.Join(d.actions, ","), status, strings.Join(values, ",")))
	}
	trial(3, 1, "clean", 0)
	trial(3, 7, "closed", 0)
	trial(3, 8, "closed", 0)
	trial(3, 8, "clean", 0)
	trial(19, 10, "wrapped", 0)
	trial(19, 10, "gap", 0)
	for _, issue := range []string{"gap", "missing", "short", "height", "failure", "retryFailure", "retryHeight"} {
		trial(19, 10, issue, 4)
	}
	trial(19, 7, "height", 6)
	trial(19, 7, "failure", 4)
	trial(19, 10, "gap", 9)
	trial(19, 10, "short", 9)
	trial(19, 10, "height", 0)
	trial(19, 10, "failure", 9)
	trial(math.MaxUint32-8, 9, "clean", 0)
	trial(math.MaxUint32-8, 9, "gap", 7)
	trial(math.MaxUint32-8, 9, "missing", 8)
	rows := "import TailTrials\n\nnamespace Ghost.TailRead\n\ndef choices : List Choice := [\n" + strings.Join(choices, ",\n") + "]\n\n"
	rows += "def trials : List Trial := [\n" + strings.Join(reads, ",\n") + "]\n\nend Ghost.TailRead\n"
	if err := os.WriteFile(os.Getenv("GHOST_TAIL_ROWS"), []byte(rows), 0600); err != nil {
		t.Fatal(err)
	}
}
