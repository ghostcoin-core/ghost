// Overlay for the compiled Era1 iterator. Record metadata calls before
// consuming a field, so each trace includes only the calls made by Next.
package era

import (
	"fmt"
	"io"
	"os"
	"strconv"
	"strings"
	"testing"
)

type reads struct {
	*iteratorFile
	calls []int64
}

func (r *reads) ReadAt(p []byte, off int64) (int, error) {
	r.calls = append(r.calls, off)
	return r.iteratorFile.ReadAt(p, off)
}

func ints(ns []int64) string {
	var out []string
	for _, n := range ns {
		out = append(out, strconv.FormatInt(n, 10))
	}
	return "[" + strings.Join(out, ",") + "]"
}

func TestEraRecord(t *testing.T) {
	orig, _, _ := iteratorArchive(t, 2, 1)
	r := &reads{iteratorFile: orig.f.(*iteratorFile)}
	e, err := From(r)
	if err != nil {
		t.Fatal(err)
	}
	var out strings.Builder
	fmt.Fprintln(&out, "-- Generated from typed and raw readers over two archive records.")
	fmt.Fprintln(&out, "import CodecWork\n\nnamespace Ghost.EraCodec")
	fmt.Fprintln(&out, "\nstructure Sample where\n  index : Int\n  first : Int\n  sizes : List Nat")
	fmt.Fprintln(&out, "\nstructure Mark where\n  more : Bool\n  next : Nat\n  current : Nat\n  failed : Bool\n  present : Bool\n  reused : Nat\n  calls : List Int\n  deriving DecidableEq")
	fmt.Fprintln(&out, "\nstructure Trial where\n  typed : Bool\n  failAt : Nat\n  marks : List Mark")
	fmt.Fprintf(&out, "\ndef initialNumber : Nat := %d\n", e.Start())
	var offsets []int64
	for i, name := range []string{"firstSample", "secondSample"} {
		r.calls = nil
		off, err := e.readOffset(e.Start() + uint64(i))
		if err != nil || len(r.calls) != 1 {
			t.Fatalf("index: %v", err)
		}
		index := r.calls[0]
		offsets = []int64{index}
		var sizes []int64
		pos := off
		for range 4 {
			offsets = append(offsets, pos)
			size, err := e.s.LengthAt(pos)
			if err != nil {
				t.Fatal(err)
			}
			sizes = append(sizes, size-8)
			pos += size
		}
		fmt.Fprintf(&out, "def %s : Sample := ⟨%d,%d,%s⟩\n", name, index, off, ints(sizes))
	}
	var trials []string
	for _, typed := range []bool{false, true} {
		// Stages 0..4 fail once at the index or one of the four sections.
		// Stage 5 reads through both entries with no interruption.
		for stop := 0; stop <= len(offsets); stop++ {
			var raw *RawIterator
			var next func() bool
			if typed {
				it, err := NewIterator(e)
				if err != nil {
					t.Fatal(err)
				}
				raw, next = it.inner, it.Next
			} else {
				it, err := NewRawIterator(e)
				if err != nil {
					t.Fatal(err)
				}
				raw, next = it, it.Next
			}
			streams := func() [3]io.Reader { return [3]io.Reader{raw.Header, raw.Body, raw.Receipts} }
			var marks []string
			record := func() {
				r.calls = nil
				old := streams()
				more := next()
				if raw.Error() != nil && raw.Error() != io.ErrClosedPipe {
					t.Fatal(raw.Error())
				}
				live := raw.TotalDifficulty != nil
				same := 0
				for i, x := range streams() {
					if (x != nil) != live {
						t.Fatal("partial outputs")
					}
					if x != nil && x == old[i] {
						same++
					}
				}
				marks = append(marks, fmt.Sprintf("⟨%t,%d,%d,%t,%t,%d,%s⟩", more, raw.next, raw.Number(), raw.Error() != nil, live, same, ints(r.calls)))
			}
			record()
			if stop < len(offsets) {
				r.failAt = offsets[stop]
				record()
				if r.failAt != -1 {
					t.Fatal("read did not reach selected stage")
				}
			}
			record()
			record()
			trials = append(trials, fmt.Sprintf("  ⟨%t,%d,[%s]⟩", typed, stop, strings.Join(marks, ",\n    ")))
		}
	}
	fmt.Fprintf(&out, "\ndef trials : List Trial := [\n%s]\n\nend Ghost.EraCodec\n", strings.Join(trials, ",\n"))
	if err := os.WriteFile(os.Getenv("GHOST_ERA_ROWS"), []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
}
