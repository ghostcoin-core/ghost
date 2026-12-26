package ghosttree

import (
	"errors"
	"fmt"
	"math"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
)

var (
	bucketClosed  = errors.New("open failed")
	bucketMissing = errors.New("missing slot")
	bucketFailure = errors.New("read failed")
)

type bucketRecorder struct {
	hits   []uint32
	issue  string
	at     uint32
	active bool
	events []string
}

func (r *bucketRecorder) open(_ uint8, _ uint64, _ uint32) (*bucketRecorder, error) {
	switch r.issue {
	case "wrapped":
		return nil, nil
	case "closed":
		return nil, bucketClosed
	}
	r.active = true
	return r, nil
}

func (r *bucketRecorder) record(i uint32) ([]byte, error) {
	b := make([]byte, storedSize)
	if i == r.at {
		switch r.issue {
		case "short":
			return []byte{17}, nil
		case "wrong":
			b[8+common.HashLength] = 0x80
		case "missing":
			return nil, nil
		case "failure":
			return nil, bucketFailure
		}
	}
	return b, nil
}

func (r *bucketRecorder) Next(i uint32) ([]byte, error) {
	if !r.active {
		panic("advance after release")
	}
	r.events = append(r.events, fmt.Sprintf(".advance %d", i))
	if i == r.at && r.issue == "gap" {
		return nil, nil
	}
	return r.record(i)
}

func (r *bucketRecorder) Release() {
	if r.active {
		r.events = append(r.events, ".release")
		r.active = false
	}
}

func (r *bucketRecorder) mustRead(s slot) (stored, error) {
	if r.active {
		panic("point read before release")
	}
	r.events = append(r.events, fmt.Sprintf(".point %d", s.position))
	raw, err := r.record(s.position)
	if err != nil {
		return stored{}, err
	}
	if raw == nil {
		return stored{}, bucketMissing
	}
	return storedValue(raw)
}

func trialNumbers(xs []uint32) string {
	var parts []string
	for _, x := range xs {
		parts = append(parts, fmt.Sprint(x))
	}
	return "[" + strings.Join(parts, ",") + "]"
}

// Replayed against the extracted page loop and skip function. The header,
// tag scan and underlying database supply deterministic observations.
func TestOrderedBucketProjection(t *testing.T) {
	const count = 8192
	const top = math.MaxUint32
	var rows []string
	trial := func(hits []uint32, total uint64, start uint32, limit int, issue string, at uint32) {
		t.Helper()
		r := bucketRecorder{hits: hits, issue: issue, at: at}
		bits := BucketBits(total)
		_, high := tagRange(bits, 0)
		b, err := tracedBucket(&r, Coin, 0, bits, 0, total, start, limit)
		if r.active || (err != nil) != (b == nil) {
			t.Fatalf("incomplete result for %s", issue)
		}
		var positions []uint32
		var more bool
		var next uint32
		var status string
		switch {
		case err == nil:
			status = "success"
			for _, row := range b.Entries {
				positions = append(positions, row.Position)
			}
			more, next = b.More, b.Next
		case err == bucketClosed:
			status = "closed"
		case err == bucketMissing:
			status = "missing"
		case err == bucketFailure:
			status = "failure"
		case errors.Is(err, ErrCorruptHistory) && strings.Contains(err.Error(), "indexed under another tag"):
			status = "wrong"
		case errors.Is(err, ErrCorruptHistory) && strings.Contains(err.Error(), "record of 1 bytes"):
			status = "short"
		default:
			t.Fatal(err)
		}
		rows = append(rows, fmt.Sprintf("  ⟨%s,%d,%d,%d,%d,.%s,%d,\n    ⟨[%s],.%s,%s,%t,%d⟩⟩",
			trialNumbers(hits), total, start, max(0, limit), high, issue, at, strings.Join(r.events, ","), status, trialNumbers(positions), more, next))
	}
	hits := []uint32{8, 6, 5, 4, 3, 13, 11, 12, 10, 9, 2, 1, count}
	trial(nil, 0, 0, 0, "clean", 0)
	trial(hits, count, count, 0, "clean", 0)
	trial(hits, count, 3, 3, "clean", 0)
	trial(hits, count, 3, 8, "clean", 0)
	trial(hits, count, 3, -1, "wrapped", 0)
	trial([]uint32{8, 7, 6, 5, 4, 4, 2, 1}, count, 0, 0, "clean", 0)
	trial([]uint32{8, 7, 6, 5, 4, 3, 200, 1}, count, 0, 0, "clean", 0)
	for _, issue := range []string{"gap", "failure", "short"} {
		trial(hits, count, 3, 8, issue, 7)
	}
	for _, issue := range []string{"gap", "failure", "short", "wrong", "missing", "closed"} {
		trial(hits, count, 3, 8, issue, 8)
	}
	last := []uint32{top, top - 7, top - 6, top - 5, top - 4, top - 3, top - 2, top - 1}
	trial(last, 1<<32, top-7, 8, "clean", 0)
	trial(append(last, top), 1<<32, top-7, 8, "clean", 0)
	header := "import PageBucketTrials\n\nnamespace Ghost.SnapshotPages\n\ndef bucketTrials : List BucketTrial := [\n"
	source := header + strings.Join(rows, ",\n") + "]\n\nend Ghost.SnapshotPages\n"
	if err := os.WriteFile(os.Getenv("GHOST_BUCKET_ROWS"), []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
}
