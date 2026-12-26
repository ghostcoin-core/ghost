package rawdb

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/metrics"
	"github.com/golang/snappy"
)

func frozenList[T any](xs []T, show func(T) string) string {
	parts := make([]string, len(xs))
	for i, v := range xs {
		parts[i] = show(v)
	}
	return "[" + strings.Join(parts, ",") + "]"
}
func frozenBytes(xs []byte) string {
	return frozenList(xs, func(b byte) string { return fmt.Sprint(b) })
}

// Capture the actual index and files independently of the range reader.
// The table's first retained entry may store its logical offset.
func frozenSource(t *testing.T, out *strings.Builder, name string, f *freezerTable, rows [][]byte) {
	t.Helper()
	offset := f.itemOffset.Load()
	data := make([]byte, 6*(f.items.Load()-offset+1))
	if _, err := f.index.ReadAt(data, 0); err != nil {
		t.Fatal(err)
	}
	var entries []string
	for len(data) > 0 {
		entries = append(entries, fmt.Sprintf("⟨%d,%d⟩", binary.BigEndian.Uint16(data[:2]), binary.BigEndian.Uint32(data[2:6])))
		data = data[6:]
	}
	files := make([][]byte, f.headId+1)
	for id, file := range f.files {
		b, err := os.ReadFile(file.Name())
		if err != nil {
			t.Fatal(err)
		}
		files[id] = b
	}
	var dictionary []string
	if !f.noCompression {
		for _, row := range rows {
			encoded := snappy.Encode(nil, row)
			dictionary = append(dictionary, fmt.Sprintf("(%s,%s)", frozenBytes(encoded), frozenBytes(row)))
		}
	}
	fmt.Fprintf(out, "\ndef %s : Fixture :=\n  ⟨%t,%d,%d,%d,[%s],\n    %s,\n    [%s]⟩\n",
		name, f.noCompression, f.items.Load(), f.itemHidden.Load(), offset,
		strings.Join(entries, ","), frozenList(files, frozenBytes), strings.Join(dictionary, ","))
}

func frozenFailure(t *testing.T, err error) string {
	t.Helper()
	switch err {
	case errOutOfBounds:
		return ".failed .outside"
	case errClosed:
		return ".failed .closed"
	}
	var file, start, length int
	if n, e := fmt.Sscanf(err.Error(), "missing data file %d", &file); n == 1 && e == nil {
		return fmt.Sprintf(".failed (.missing %d)", file)
	}
	if errors.Is(err, io.EOF) {
		if n, e := fmt.Sscanf(err.Error(), "EOF, fileid: %d, start: %d, length: %d", &file, &start, &length); n == 3 && e == nil {
			return fmt.Sprintf(".failed (.read %d %d %d 1)", file, start, length)
		}
	}
	t.Fatal(err)
	return ""
}

func TestFrozenRangeProjection(t *testing.T) {
	var out strings.Builder
	fmt.Fprintln(&out, "import FrozenTrials\n\nnamespace Ghost.FrozenRange")
	line := 0
	for _, raw := range []bool{true, false} {
		dir := t.TempDir()
		rows := [][]byte{{}, {1, 2, 3}, {4, 5, 6, 7}, {}, {8, 9, 10, 11, 12}, {13, 14}}
		maxFile := uint32(7)
		name := "rawArchive"
		if !raw {
			name = "packedArchive"
			maxFile = 16
			rows = [][]byte{bytes.Repeat([]byte{3}, 24), bytes.Repeat([]byte{7}, 26), {9, 10, 11}, {}, {21, 22, 23, 24}}
		}
		f, err := newTable(dir, "reads", metrics.NilMeter{}, metrics.NilMeter{}, metrics.NilGauge{}, maxFile, raw, false)
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() {
			if f.index != nil {
				f.Close()
			}
		})
		batch := f.newBatch()
		for i, b := range rows {
			if err := batch.AppendRaw(uint64(i), b); err != nil {
				t.Fatal(err)
			}
		}
		if err := batch.commit(); err != nil {
			t.Fatal(err)
		}
		if f.headId == 0 {
			t.Fatal("fixture must cross files")
		}
		frozenSource(t, &out, name, f, rows)
		check := func(start, count, limit uint64, mode string) {
			t.Helper()
			physical, sizes, err := f.retrieveItems(start, count, limit)
			returned, readErr := f.RetrieveItems(start, count, limit)
			var disk, logical string
			var caps []int
			ints := func(i int) string { return fmt.Sprint(i) }
			if err != nil {
				if physical != nil || sizes != nil {
					t.Fatal("partial physical output")
				}
				disk = frozenFailure(t, err)
			} else {
				disk = fmt.Sprintf(".ok (%s,%s)", frozenList(sizes, ints), frozenBytes(physical))
			}
			if readErr != nil {
				if returned != nil {
					t.Fatal("partial logical output")
				}
				logical = frozenFailure(t, readErr)
			} else {
				logical = ".ok " + frozenList(returned, frozenBytes)
				if raw {
					for _, row := range returned {
						caps = append(caps, cap(row))
					}
				}
			}
			line++
			fmt.Fprintf(&out, "\ntheorem observed%02d : observe %s ⟨%d,%d,%d,%s⟩ =\n  ⟨%s,\n   %s,%s⟩ := by decide\n",
				line, name, start, count, limit, mode, disk, logical, frozenList(caps, ints))
		}
		check(0, 10, 0, ".normal")
		check(0, 2, 1, ".normal")
		if raw {
			check(1, 2, 7, ".normal")
			check(1, 2, 6, ".normal")
			check(2, 6, 1, ".normal")
			check(3, 2, 1, ".normal")
			check(3, 1, 1, ".normal")
			check(4, math.MaxUint64, math.MaxUint64, ".normal")
			check(5, 1, 2*1024*1024, ".normal")
			check(6, 1, 0, ".normal")
			check(2, 0, 0, ".normal")
			first := f.files[0]
			delete(f.files, 0)
			check(0, 1, 0, ".missing 0")
			check(0, 2, 1, ".missing 0")
			f.files[0] = first
		} else {
			check(0, 2, 40, ".normal")
			check(0, 2, 50, ".normal")
			check(2, 2, 5, ".normal")
		}
		last := f.files[f.headId]
		delete(f.files, f.headId)
		check(0, 8, 0, fmt.Sprintf(".missing %d", f.headId))
		short, err := os.CreateTemp(dir, "short")
		if err != nil {
			t.Fatal(err)
		}
		f.files[f.headId] = short
		check(1, 8, 0, fmt.Sprintf(".short %d", f.headId))
		f.files[f.headId] = last
		if err := short.Close(); err != nil {
			t.Fatal(err)
		}
		if raw {
			if err := f.truncateTail(4); err != nil {
				t.Fatal(err)
			}
			name = "removedFile"
			frozenSource(t, &out, name, f, rows)
			check(3, 2, 0, ".normal")
			check(4, 8, 0, ".normal")
			if err := f.truncateTail(5); err != nil {
				t.Fatal(err)
			}
			name = "hiddenEntry"
			frozenSource(t, &out, name, f, rows)
			check(4, 8, 0, ".normal")
			check(5, 8, 0, ".normal")
		}
		if err := f.Close(); err != nil {
			t.Fatal(err)
		}
		check(0, 0, 0, ".closed")
	}
	fmt.Fprintln(&out, "\nend Ghost.FrozenRange")
	if err := os.WriteFile(os.Getenv("GHOST_FROZEN_ROWS"), []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("captured %d archived requests", line)
}
