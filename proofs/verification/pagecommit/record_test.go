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
	commitClosed    = errors.New("closed")
	commitReadError = errors.New("read failed")
)

// Script the two database interfaces. The compiled methods still use the
// real pending lookup, rawdb optional point read and both value decoders.
type commitDB struct {
	ethdb.Database
	first, at uint32
	issue     string
	read      int
	active    bool
	events    []string
	borrowed  []byte
}

func observeOpen(db ethdb.Database, kind uint8, index uint64, first uint32) (*commitDB, error) {
	d := db.(*commitDB)
	if kind != uint8(Data) || index != math.MaxUint64 || first != d.first || d.active {
		panic("incorrect acquisition")
	}
	switch d.issue {
	case "wrapped":
		return nil, nil
	case "closed":
		return nil, commitClosed
	}
	d.active = true
	return d, nil
}

func (d *commitDB) value(i uint32) ([]byte, error) {
	if i == d.at {
		switch d.issue {
		case "missing":
			return nil, nil
		case "short":
			return []byte{1, 2, 3}, nil
		case "failure", "retryFailure":
			return nil, commitReadError
		}
	}
	record := stored{number: 7, leaf: common.Hash{byte(i - d.first + 1)}}
	if i%2 != 0 {
		record.salt = new([SaltBytes]byte)
	}
	return record.encode(), nil
}

func (d *commitDB) Next(i uint32) ([]byte, error) {
	if !d.active {
		panic("advance after release")
	}
	d.events = append(d.events, fmt.Sprintf(".advance %d", i))
	if i == d.at && (d.issue == "gap" || d.issue == "retryFailure") {
		return nil, nil
	}
	raw, err := d.value(i)
	if raw == nil {
		return nil, err
	}
	d.borrowed = append(d.borrowed[:0], raw...)
	return d.borrowed, err
}

func (d *commitDB) Release() {
	if !d.active {
		panic("release without acquisition")
	}
	clear(d.borrowed)
	d.active = false
	d.events = append(d.events, ".release")
}

func (d *commitDB) position(key []byte) uint32 {
	if d.active {
		panic("point read before release")
	}
	suffix := key[len(key)-13:]
	if suffix[0] != uint8(Data) || binary.BigEndian.Uint64(suffix[1:]) != math.MaxUint64 {
		panic("wrong point key")
	}
	return binary.BigEndian.Uint32(suffix[9:])
}
func (d *commitDB) Has(key []byte) (bool, error) {
	i := d.position(key)
	d.events = append(d.events, fmt.Sprintf(".point %d", i))
	raw, err := d.value(i)
	return raw != nil, err
}
func (d *commitDB) Get(key []byte) ([]byte, error) { return d.value(d.position(key)) }

func TestPageCommitProjection(t *testing.T) {
	var rows []string
	trial := func(first uint32, size int, issue string, at uint32, offsets ...uint32) {
		t.Helper()
		db := &commitDB{first: first, issue: issue, at: first + at}
		h := NewHistory(db)
		pending := make(map[slot]*stored)
		var positions []string
		for _, j := range offsets {
			pending[slot{Data, math.MaxUint64, first + j}] = &stored{leaf: common.Hash{byte(j + 101)}}
			positions = append(positions, fmt.Sprint(first+j))
		}
		leaves := make([]common.Hash, size)
		h.lock.Lock()
		err := h.observedPage(Record{Kind: Data, TreeIndex: math.MaxUint64}, first, pending, leaves)
		h.lock.Unlock()
		if db.active {
			t.Fatal("reader left open")
		}
		var status string
		var values []string
		switch {
		case err == nil:
			status = "success"
			for _, leaf := range leaves {
				if leaf != (common.Hash{leaf[0]}) || leaf[0] == 0 {
					t.Fatalf("unexpected copied value %x", leaf)
				}
				values = append(values, fmt.Sprint(leaf[0]))
			}
		case err == commitClosed:
			status = "closed"
		case err == commitReadError:
			status = "failure"
		case errors.Is(err, ErrCorruptHistory) && strings.Contains(err.Error(), fmt.Sprintf("position %d missing below a full page", db.at)):
			status = "missing"
		case errors.Is(err, ErrCorruptHistory) && strings.Contains(err.Error(), "record of 3 bytes"):
			status = "short"
		default:
			t.Fatal(err)
		}
		rows = append(rows, fmt.Sprintf("  ⟨%d,%d,[%s],.%s,%d,\n    ⟨%d,[%s],.%s,[%s]⟩⟩",
			first, size, strings.Join(positions, ","), issue, db.at, db.read, strings.Join(db.events, ","), status, strings.Join(values, ",")))
	}
	trial(0, 0, "clean", 0)
	trial(7, 3, "clean", 0, 0, 1, 2)
	trial(0, 7, "clean", 0)
	trial(0, 8, "clean", 0)
	trial(17, 10, "clean", 0, 7, 9)
	trial(17, 10, "clean", 0, 8, 9)
	trial(17, 12, "clean", 0, 8, 11)
	trial(17, 12, "wrapped", 0, 9, 11)
	trial(17, 12, "closed", 0, 7, 11)
	trial(17, 12, "closed", 0, 8, 11)
	for _, issue := range []string{"gap", "failure", "retryFailure", "missing", "short"} {
		trial(17, 12, issue, 4, 9, 11)
	}
	trial(17, 12, "gap", 0, 9, 11)
	trial(17, 12, "gap", 8, 9, 11)
	trial(17, 12, "missing", 10, 8, 11)
	trial(17, 12, "short", 8, 8, 11)
	trial(17, 12, "failure", 10, 8, 11)
	trial(math.MaxUint32-8, 9, "clean", 0, 8)
	trial(math.MaxUint32-8, 9, "gap", 7, 8)
	header := "import CommitTrials\n\nnamespace Ghost.PageCommit\n\ndef trials : List Trial := [\n"
	source := header + strings.Join(rows, ",\n") + "]\n\nend Ghost.PageCommit\n"
	if err := os.WriteFile(os.Getenv("GHOST_COMMIT_ROWS"), []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
}
