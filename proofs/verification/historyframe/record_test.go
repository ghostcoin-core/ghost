package ghosttree

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/ethdb"
)

var frameStop = errors.New("scripted read failed")

type frameStore struct {
	ethdb.Database
	reads []string
	fail  string
}

func (d *frameStore) Has(key []byte) (bool, error) {
	event := ".anchor"
	if common.BytesToHash(key[len(key)-32:]) == headKey {
		event = ".head"
	}
	d.reads = append(d.reads, event)
	if event == d.fail {
		return false, frameStop
	}
	return d.Database.Has(key)
}

func (d *frameStore) Get(key []byte) ([]byte, error) {
	if len(key) == 10 && key[0] == 'h' && key[9] == 'n' {
		d.reads = append(d.reads, fmt.Sprintf(".canonical %d", binary.BigEndian.Uint64(key[1:])))
	}
	return d.Database.Get(key)
}

func numbers(enc []byte) string {
	var out []string
	for _, v := range enc {
		out = append(out, fmt.Sprint(v))
	}
	return "[" + strings.Join(out, ",") + "]"
}

func slotList(slots []slot) string {
	if slots == nil {
		return "none"
	}
	var values []string
	for _, s := range slots {
		values = append(values, fmt.Sprintf("⟨%d,%d,%d⟩", s.kind, s.treeIndex, s.position))
	}
	return "some [" + strings.Join(values, ",") + "]"
}

func frameFailure(err error, head, enc []byte, tip uint64) string {
	switch {
	case errors.Is(err, frameStop):
		return ".io 7"
	case errors.Is(err, ErrHistoryNotReady):
		switch {
		case strings.Contains(err.Error(), "no history head"):
			return ".noHead"
		case strings.Contains(err.Error(), "history at block"):
			return fmt.Sprintf(".tooLow %d", tip)
		case strings.Contains(err.Error(), "not canonical"):
			return fmt.Sprintf(".noncanonical %d", tip)
		case strings.Contains(err.Error(), "not applied"):
			return ".unapplied"
		}
	case errors.Is(err, ErrCorruptHistory):
		switch {
		case strings.Contains(err.Error(), "head of"):
			return fmt.Sprintf(".headLength %d", len(head))
		case strings.Contains(err.Error(), "block entry of"):
			return fmt.Sprintf(".entryLength %d", len(enc))
		case strings.Contains(err.Error(), "applied at"):
			return fmt.Sprintf(".mismatch %d", binary.BigEndian.Uint64(enc))
		}
	}
	panic(err)
}

func reply(raw []byte, failed bool) string {
	if failed {
		return ".io 7"
	}
	if raw == nil {
		return ".absent"
	}
	return ".value " + numbers(raw)
}

func TestHistoryFrameProjection(t *testing.T) {
	rows := []slot{{Coin, 0, 0}, {CoinMarkers, 7, 19}, {Data, 0x123456789abcdef0, 0x10203040}, {Kind(255), math.MaxUint64, math.MaxUint32}}
	var frames, checks []string
	frame := func(enc []byte) {
		t.Helper()
		n, got, err := decodeBlock(enc)
		var observed string
		if err != nil {
			if n != 0 || got != nil {
				t.Fatal("returned data on error")
			}
			observed = ".error (" + frameFailure(err, nil, enc, 0) + ")"
		} else {
			if !bytes.Equal(encodeBlock(n, got), enc) || len(got) != cap(got) {
				t.Fatal("changed slot layout")
			}
			observed = fmt.Sprintf(".ok (%d,%s)", n, slotList(got))
		}
		frames = append(frames, fmt.Sprintf("  (%s,%s)", numbers(enc), observed))
	}
	for _, n := range []uint64{0, 1, math.MaxUint64} {
		frame(encodeBlock(n, nil))
		frame(encodeBlock(n, rows[:1]))
		frame(encodeBlock(n, rows))
	}
	for _, n := range []int{0, 7, 9, 20, 22, 33, 35} {
		frame(make([]byte, n))
	}
	anchor, hash := common.Hash{1}, common.Hash{2}
	trial := func(tip, number uint64, headWidth int, canonical bool, enc []byte, fail string) {
		t.Helper()
		db := &frameStore{Database: rawdb.NewMemoryDatabase(), fail: fail}
		defer db.Close()
		var head []byte
		if headWidth > 0 {
			head = make([]byte, headWidth)
			binary.BigEndian.PutUint64(head, tip)
			copy(head[8:], hash[:])
			if err := rawdb.WriteGhostTreeBlock(db, headKey, head); err != nil {
				t.Fatal(err)
			}
		}
		actual := hash
		if !canonical {
			actual[0]++
		}
		rawdb.WriteCanonicalHash(db, actual, tip)
		if enc != nil {
			if err := rawdb.WriteGhostTreeBlock(db, anchor, enc); err != nil {
				t.Fatal(err)
			}
		}
		h := NewHistory(db)
		h.lock.RLock()
		decision := h.covers(anchor, number)
		trace := db.reads
		db.reads = nil
		slots, err := h.coveredSlots(anchor, number)
		h.lock.RUnlock()
		if !slices.Equal(trace, db.reads) || fmt.Sprint(decision) != fmt.Sprint(err) {
			t.Fatal("coverage consumers disagree")
		}
		var observed string
		if err == nil {
			observed = ".ok (" + slotList(slots) + ")"
		} else {
			if slots != nil {
				t.Fatal("returned slots on failure")
			}
			observed = ".error (" + frameFailure(err, head, enc, tip) + ")"
		}
		checks = append(checks, fmt.Sprintf("  (%d,⟨%s,%s,%s⟩,\n    ⟨[%s],%s⟩)", number, reply(head, fail == ".head"),
			numbers(actual[:]), reply(enc, fail == ".anchor"), strings.Join(trace, ","), observed))
	}
	valid := encodeBlock(2, rows)
	trial(3, 2, 40, true, valid, ".head")
	trial(3, 2, 0, true, valid, "")
	trial(3, 2, 39, true, valid, "")
	trial(3, 2, 41, true, valid, "")
	trial(1, 2, 40, false, nil, ".anchor")
	trial(3, 2, 40, false, valid, ".anchor")
	trial(3, 2, 40, true, valid, ".anchor")
	trial(3, 2, 40, true, nil, "")
	trial(3, 2, 40, true, []byte{1, 2}, "")
	trial(3, 2, 40, true, append(encodeBlock(1, rows), 0), "")
	trial(3, 2, 40, true, encodeBlock(1, rows), "")
	trial(3, 2, 40, true, encodeBlock(2, nil), "")
	trial(2, 2, 40, true, valid, "")
	trial(3, 2, 40, true, valid, "")
	trial(0, 0, 40, true, encodeBlock(0, nil), "")
	trial(math.MaxUint64, math.MaxUint64, 40, true, encodeBlock(math.MaxUint64, rows), "")
	src := "import HistoryCoverage\n\nnamespace Ghost.HistoryFrame\nopen Ghost.Range\n\n"
	src += "def frames : List (Bytes × Result (Nat × Slots)) := [\n" + strings.Join(frames, ",\n") + "]\n\n"
	src += "def checks : List (Nat × Store × Report Slots) := [\n" + strings.Join(checks, ",\n") + "]\n\nend Ghost.HistoryFrame\n"
	if err := os.WriteFile(os.Getenv("GHOST_FRAME_ROWS"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
}
