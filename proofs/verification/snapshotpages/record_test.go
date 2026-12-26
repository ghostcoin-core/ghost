// Loaded into the selected ghostpir package by a temporary Go overlay.
package ghostpir

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghosttree"
)

// The extraction copies readTree's actual body. Only the test receiver
// changes, so we can observe what it requests without imposing a database
// read-count assumption on the history cache.
type pageRecorder struct {
	n, edit  int
	calls    []string
	visited  []uint32
	response string
}

func (r *pageRecorder) PageRoots(ghosttree.Kind, uint64, common.Hash) ([]common.Hash, error) {
	if r.edit == 6 {
		return nil, ghosttree.ErrNotCanonical
	}
	return make([]common.Hash, r.n), nil
}

func (r *pageRecorder) answer(k ghosttree.Kind, index uint64, p uint32) *ghosttree.TreePage {
	r.visited = append(r.visited, p)
	page := &ghosttree.TreePage{Kind: k, TreeIndex: index, Page: p, Filled: 1, Entries: make([]ghosttree.PageEntry, 1)}
	binary.BigEndian.PutUint32(page.Entries[0].Leaf[:], p)
	if p == 8 {
		switch r.edit {
		case 1:
			page.Page++
		case 2:
			page.Kind = ghosttree.Coin
		case 3:
			page.TreeIndex++
		case 4:
			page.Filled++
		}
		r.response = fmt.Sprintf("⟨%d, %d, %d, %d, %d⟩", page.Page, page.Kind, page.TreeIndex, page.Filled, len(page.Entries))
	}
	return page
}

func (r *pageRecorder) PageSet(k ghosttree.Kind, i uint64, pages []uint32, _ common.Hash) ([]*ghosttree.TreePage, error) {
	if len(pages) == 0 || len(pages) != min(ghosttree.PageSetPages, r.n) {
		return nil, ghosttree.ErrPageSetShape
	}
	r.calls = append(r.calls, fmt.Sprintf("⟨.pageSet, %d, %d⟩", pages[0], len(pages)))
	var replies []*ghosttree.TreePage
	for _, p := range pages {
		replies = append(replies, r.answer(k, i, p))
	}
	if r.edit == 5 {
		return replies[1:], nil
	}
	if r.edit == 7 {
		return nil, ghosttree.ErrPageMismatch
	}
	return replies, nil
}

func (r *pageRecorder) Page(k ghosttree.Kind, i uint64, p uint32, _ common.Hash) (*ghosttree.TreePage, error) {
	r.calls = append(r.calls, fmt.Sprintf("⟨.single, %d, 1⟩", p))
	if r.edit == 8 {
		return nil, ghosttree.ErrPageMismatch
	}
	return r.answer(k, i, p), nil
}

func list(rows []string) string { return "[" + strings.Join(rows, ", ") + "]" }

func projectionRows(out *strings.Builder, name, typ string, rows []string) {
	fmt.Fprintf(out, "def %s : List (%s) := [\n  %s]\n\n", name, typ, strings.Join(rows, ",\n  "))
}

func tracePartitions(t *testing.T, out *strings.Builder) {
	t.Helper()
	var plans, replies []string
	for _, n := range []int{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25, 31, 32, 33} {
		r := &pageRecorder{n: n}
		got, err := tracedReadTree(r, ghosttree.Data, 4, common.Hash{})
		if err != nil || got == nil || got.count != uint64(n) || len(got.pages) != n || len(r.visited) != n {
			t.Fatalf("page count %d: %v, visits %v", n, err, r.visited)
		}
		for i, page := range got.pages {
			if r.visited[i] != uint32(i) || len(page) != 1 || binary.BigEndian.Uint32(page[0].Leaf[:]) != uint32(i) {
				t.Fatalf("page %d of %d not assigned in order", i, n)
			}
		}
		plans = append(plans, fmt.Sprintf("(%d, %s)", n, list(r.calls)))
	}
	for edit, want := range []error{nil, ErrTreeHistory, ErrTreeHistory, ErrTreeHistory, ErrTreeHistory, ErrTreeHistory,
		ghosttree.ErrNotCanonical, ghosttree.ErrPageMismatch, ghosttree.ErrPageMismatch} {
		r := &pageRecorder{n: 9, edit: edit}
		tree, err := tracedReadTree(r, ghosttree.Data, 4, common.Hash{})
		if !errors.Is(err, want) || (tree != nil) != (want == nil) {
			t.Fatalf("reply variant %d returned %v, want %v", edit, err, want)
		}
		if edit <= 4 {
			replies = append(replies, fmt.Sprintf("(%s, %t)", r.response, tree != nil))
		}
	}
	projectionRows(out, "planRows", "Nat × List Request", plans)
	projectionRows(out, "replyRows", "Reply × Bool", replies)
}

// Reconstruct the previous reader's overlapping final set. This exercises
// the actual history, in addition to the instrumented loop above.
func priorPages(t *testing.T, h *ghosttree.History, k ghosttree.Kind, anchor common.Hash) [][]ghosttree.PageEntry {
	t.Helper()
	roots, err := h.PageRoots(k, 0, anchor)
	if err != nil {
		t.Fatal(err)
	}
	n := len(roots)
	pages := make([][]ghosttree.PageEntry, n)
	for start := 0; start < n; start += ghosttree.PageSetPages {
		size := min(n, ghosttree.PageSetPages)
		lo := min(start, n-size)
		want := make([]uint32, size)
		for i := range want {
			want[i] = uint32(lo + i)
		}
		got, err := h.PageSet(k, 0, want, anchor)
		if err != nil {
			t.Fatal(err)
		}
		for i, page := range got {
			pages[lo+i] = page.Entries
		}
	}
	return pages
}

// Use the node's unchanged siblings but append both paths inside the
// record loop, as before the suffix was moved outside that loop.
func comparePaths(t *testing.T, m merkle, pages [][]common.Hash, set *RecordSet, withLeaf bool) string {
	t.Helper()
	low := make([][][]common.Hash, len(pages))
	roots := make([]common.Hash, len(pages))
	var lengths []string
	for i, page := range pages {
		low[i] = m.levels(0, ghosttree.PageLevels, page)
		roots[i] = m.top(0, low[i])
		lengths = append(lengths, fmt.Sprint(len(page)))
	}
	high := m.levels(ghosttree.PageLevels, m.depth-ghosttree.PageLevels, roots)
	if m.top(ghosttree.PageLevels, high) != set.Root {
		t.Fatal("different witness root")
	}
	tail := (m.depth - ghosttree.PageLevels) * common.HashLength
	compared := 0
	for p, page := range pages {
		first := set.Records[compared]
		for i, leaf := range page {
			rec := set.Records[compared]
			wanted := make([]byte, 0, set.RecordSize)
			if withLeaf {
				wanted = append(wanted, leaf[:]...)
			}
			for k := 0; k < ghosttree.PageLevels; k++ {
				s := m.sibling(0, low[p], k, uint64(i)>>k)
				wanted = append(wanted, s[:]...)
			}
			for k := 0; k < m.depth-ghosttree.PageLevels; k++ {
				s := m.sibling(ghosttree.PageLevels, high, k, uint64(p)>>k)
				wanted = append(wanted, s[:]...)
			}
			if !bytes.Equal(rec, wanted) || len(rec) != cap(rec) || !bytes.Equal(rec[len(rec)-tail:], first[len(first)-tail:]) {
				t.Fatalf("witness %v %d/%d differs", set.Kind, p, i)
			}
			compared++
		}
	}
	if compared != len(set.Records) {
		t.Fatal("witness count")
	}
	return fmt.Sprintf("(%d, %t, %s, %d, %d, %d)", set.Kind, withLeaf, list(lengths), set.RecordSize, tail, compared)
}

func byteList(b []byte) string {
	var vals []string
	for _, x := range b {
		vals = append(vals, fmt.Sprint(x))
	}
	return list(vals)
}

func compareNotes(t *testing.T, pages [][]ghosttree.PageEntry, set *RecordSet, rows *[]string) [][]common.Hash {
	t.Helper()
	leaves := make([][]common.Hash, len(pages))
	pos := 0
	for p, page := range pages {
		for i, e := range page {
			leaves[p] = append(leaves[p], e.Leaf)
			raw := set.Records[pos]
			decoded, err := DecodeNoteRecord(raw)
			if err != nil || !reflect.DeepEqual(decoded, e) || cap(raw) != len(raw) {
				t.Fatalf("note %v %d/%d differs: %v", set.Kind, p, i, err)
			}
			if pos < 3 || pos == ghosttree.PageLeaves-1 || pos == ghosttree.PageLeaves || pos == len(set.Records)-1 {
				projected := raw[common.HashLength : common.HashLength+ghosttree.TagBytes]
				*rows = append(*rows, fmt.Sprintf("(%s, %s, %t, %d, %d)", byteList(e.Note[:ghosttree.TagBytes]),
					byteList(projected), e.Salt != nil, raw[common.HashLength+ghosttree.NoteBytes], len(raw)))
			}
			pos++
		}
	}
	if pos != len(set.Records) {
		t.Fatal("note count")
	}
	return leaves
}

// Check each bucket, the spill offsets and the original position of every
// hint, including notes of both salt forms.
func compareHints(t *testing.T, h *HintTable, direct *HintTable, notes *RecordSet) string {
	t.Helper()
	if !reflect.DeepEqual(h, direct) || !reflect.DeepEqual(h.BucketRecords(), direct.BucketRecords()) ||
		!reflect.DeepEqual(h.OverflowRecords(), direct.OverflowRecords()) {
		t.Fatal("hint table differs from standalone history build")
	}
	seen := make([]bool, len(notes.Records))
	var buckets []string
	for k, b := range h.Buckets {
		run := slices.Concat(b.Slots, h.Overflow[b.Overflow:b.Overflow+b.overflowCount()])
		for i, e := range run {
			tag := notes.Records[e.Position][common.HashLength : common.HashLength+ghosttree.TagBytes]
			if seen[e.Position] || !bytes.Equal(tag, e.Tag[:]) || int(HintBucketOf(h.Count, e.Tag)) != k ||
				(i > 0 && e.Position <= run[i-1].Position) {
				t.Fatalf("bucket %d contains wrong hint at %d", k, i)
			}
			seen[e.Position] = true
		}
		buckets = append(buckets, fmt.Sprintf("(%d, %d, %d)", b.Total, len(b.Slots), b.Overflow))
	}
	if slices.Contains(seen, false) {
		t.Fatal("missing hint")
	}
	return fmt.Sprintf("(%d, %s, %d)", h.Count, list(buckets), len(h.Overflow))
}

func traceHistory(t *testing.T, out *strings.Builder) {
	t.Helper()
	c := newRestoreChain(t)
	defer c.db.Close()
	tags := func(n int) []uint32 {
		v := make([]uint32, n)
		for i := range v {
			v[i] = uint32(i%8)<<21 | uint32(i*17+1)
		}
		return v
	}
	const full = ghosttree.PageLeaves
	c.block(tags(full), tags(full), full, 16)
	c.st.Finalise(true)
	for i := 1; i < ghosttree.PageSetPages; i++ {
		c.block(tags(full), nil, 0, 0)
		c.st.Finalise(true)
	}
	for len(c.headers) < SnapshotInterval {
		c.block(nil, nil, 0, 0)
	}
	c.block(tags(1), tags(1), 1, 1)
	c.sync()
	anchor := c.headers[SnapshotInterval].Hash()
	dbs, err := BuildDatabases(c.h, anchor)
	if err != nil {
		t.Fatal(err)
	}
	hints, err := snapshotHints(c.h, dbs)
	if err != nil {
		t.Fatal(err)
	}
	direct, err := BuildHintTables(c.h, anchor)
	if err != nil {
		t.Fatal(err)
	}
	if len(hints) != 2 || len(direct) != 2 || len(dbs.Notes) != 2 || len(dbs.Markers) != 2 {
		t.Fatal("missing trees or lists")
	}
	var notes, paths, buckets []string
	for i, k := range []ghosttree.Kind{ghosttree.Coin, ghosttree.Data} {
		tr, err := readTree(c.h, k, 0, anchor)
		if err != nil {
			t.Fatal(err)
		}
		if !reflect.DeepEqual(tr.pages, priorPages(t, c.h, k, anchor)) {
			t.Fatal("different pages after replacing the overlapping last set")
		}
		leaves := compareNotes(t, tr.pages, dbs.Notes[i], &notes)
		witnesses := dbs.CoinWitnesses[0]
		if k == ghosttree.Data {
			witnesses = dbs.Lookups[0]
		}
		paths = append(paths, comparePaths(t, treeMerkle(k, ghosttree.Release.Depth), leaves, witnesses, k == ghosttree.Data))
		buckets = append(buckets, compareHints(t, hints[i], direct[i], dbs.Notes[i]))
	}
	for i, k := range []ghosttree.Kind{ghosttree.CoinMarkers, ghosttree.DataMarkers} {
		lists, err := readMarkerLists(c.h, k, anchor)
		if err != nil || len(lists) != 1 {
			t.Fatalf("marker list %v: %v", k, err)
		}
		paths = append(paths, comparePaths(t, markerMerkle(ghosttree.Release.Depth), lists[0], dbs.Markers[i], true))
	}
	projectionRows(out, "noteRows", "Bytes × Bytes × Bool × Nat × Nat", notes)
	projectionRows(out, "pathRows", "Nat × Bool × List Nat × Nat × Nat × Nat", paths)
	projectionRows(out, "bucketRows", "Nat × List (Nat × Nat × Nat) × Nat", buckets)
}

func TestSnapshotPageProjection(t *testing.T) {
	var out strings.Builder
	out.WriteString("-- Compiled restore page observations generated by record_test.go.\nimport PageEquivalence\n\nnamespace Ghost.SnapshotPages\n\n")
	tracePartitions(t, &out)
	traceHistory(t, &out)
	out.WriteString("end Ghost.SnapshotPages\n")
	if err := os.WriteFile(os.Getenv("GHOST_PAGE_ROWS"), []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
}
