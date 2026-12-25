package ghostpir

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"slices"
	"testing"
	"time"

	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/log"
)

func pirBoolLean(b bool) string {
	if b {
		return "true"
	}
	return "false"
}

func pirErrorCode(err error) int {
	switch {
	case err == nil:
		return 0
	case errors.Is(err, ErrQueryShape):
		return 1
	case errors.Is(err, ErrStaleSnapshot):
		return 2
	case errors.Is(err, ErrQueryCoefficient):
		return 3
	default:
		return 99
	}
}

func TestPIRProtocolObservations(t *testing.T) {
	outPath := os.Getenv("GHOST_PIR_RECORD")
	if outPath == "" {
		t.Fatal("set GHOST_PIR_RECORD")
	}

	var buf bytes.Buffer
	fmt.Fprintln(&buf, "-- Recorded from live core/ghostpir execution via Go test overlay.")
	fmt.Fprintln(&buf, "namespace Ghost.PIRProtocol")
	fmt.Fprintln(&buf)

	// 1. Shape & wire size bounds across representative and maximum grids.
	fmt.Fprintln(&buf, "structure ObservedShape where")
	fmt.Fprintln(&buf, "  recordSize : Nat")
	fmt.Fprintln(&buf, "  records : Nat")
	fmt.Fprintln(&buf, "  recordsPerCell : Nat")
	fmt.Fprintln(&buf, "  cellsPerRecord : Nat")
	fmt.Fprintln(&buf, "  rows : Nat")
	fmt.Fprintln(&buf, "  cols : Nat")
	fmt.Fprintln(&buf, "  queryBytes : Nat")
	fmt.Fprintln(&buf, "  answerBytes : Nat")
	fmt.Fprintln(&buf)
	fmt.Fprintln(&buf, "def observedShapes : List ObservedShape := [")
	seed := testSeed("pir-shapes")
	shapeInputs := []struct{ size, n int }{
		{380, 1},
		{380, 300},
		{CellBytes, 7},
		{CellBytes + 904, 30},
		{NoteRecordSize, 1000},
		{HintBucketRecordSize, 64},
		{CellBytes, MaxRows * MaxCols},
	}
	for i, tc := range shapeInputs {
		s, err := NewShape(seed, tc.size, tc.n)
		if err != nil {
			t.Fatalf("NewShape(%d, %d): %v", tc.size, tc.n, err)
		}
		if err := s.Validate(); err != nil {
			t.Fatalf("Validate(%+v): %v", s, err)
		}
		if i > 0 {
			fmt.Fprintln(&buf, ",")
		}
		fmt.Fprintf(&buf, "  ⟨%d, %d, %d, %d, %d, %d, %d, %d⟩",
			s.RecordSize, s.Records, s.RecordsPerCell, s.CellsPerRecord,
			s.Rows, s.Cols, s.QueryBytes(), s.AnswerBytes())
	}
	fmt.Fprintln(&buf, "]")
	fmt.Fprintln(&buf)
	if _, err := NewShape(seed, CellBytes, MaxRows*MaxCols+1); !errors.Is(err, ErrTooLarge) {
		t.Fatalf("oversized grid accepted: %v", err)
	}

	// 2. Wire decoding refusal cases (length, magic, stale seed, count, coeff >= Q).
	srvRef, clRef, _, logsRef := newTestServer(t, "pir-refusal", 380, 300)
	sRef := srvRef.Shape()
	validQ, _, err := clRef.Query(7, rand.NewChaCha8([32]byte{1, 2, 3}))
	if err != nil {
		t.Fatal(err)
	}
	otherShape, err := NewShape(testSeed("pir-other-snapshot"), 380, 300)
	if err != nil {
		t.Fatal(err)
	}
	otherClient, err := NewClient(otherShape)
	if err != nil {
		t.Fatal(err)
	}
	staleQ, _, err := otherClient.Query(7, rand.NewChaCha8([32]byte{4, 5, 6}))
	if err != nil {
		t.Fatal(err)
	}
	shortQ := slices.Clone(validQ[:len(validQ)-1])
	longQ := append(slices.Clone(validQ), 0)
	badMagicQ := slices.Clone(validQ)
	badMagicQ[3] = '9'
	badCountQ := slices.Clone(validQ)
	binary.BigEndian.PutUint32(badCountQ[36:40], uint32(sRef.Cols+1))
	badCoeffQ := slices.Clone(validQ)
	for k := 0; k < 7; k++ {
		badCoeffQ[headerBytes+k] = 0xff
	}

	fmt.Fprintln(&buf, "structure ObservedRefusal where")
	fmt.Fprintln(&buf, "  expectedCols : Nat")
	fmt.Fprintln(&buf, "  wireLen : Nat")
	fmt.Fprintln(&buf, "  magicOk : Bool")
	fmt.Fprintln(&buf, "  seedOk : Bool")
	fmt.Fprintln(&buf, "  headerCount : Nat")
	fmt.Fprintln(&buf, "  coeffTooBig : Bool")
	fmt.Fprintln(&buf, "  errCode : Nat")
	fmt.Fprintln(&buf, "  answered : Bool")
	fmt.Fprintln(&buf)
	fmt.Fprintln(&buf, "def observedRefusals : List ObservedRefusal := [")
	refusals := []struct {
		name       string
		msg        []byte
		magicOk    bool
		seedOk     bool
		count      int
		coeffBig   bool
		wantErr    error
	}{
		{"short", shortQ, true, true, sRef.Cols, false, ErrQueryShape},
		{"long", longQ, true, true, sRef.Cols, false, ErrQueryShape},
		{"bad-magic", badMagicQ, false, true, sRef.Cols, false, ErrQueryShape},
		{"stale-seed", staleQ, true, false, sRef.Cols, false, ErrStaleSnapshot},
		{"bad-count", badCountQ, true, true, sRef.Cols + 1, false, ErrQueryShape},
		{"bad-coeff", badCoeffQ, true, true, sRef.Cols, true, ErrQueryCoefficient},
	}
	for i, tc := range refusals {
		ans, err := srvRef.Answer("probe", tc.msg)
		if !errors.Is(err, tc.wantErr) || ans != nil {
			t.Fatalf("refusal %s: ans=%v err=%v want=%v", tc.name, ans != nil, err, tc.wantErr)
		}
		if i > 0 {
			fmt.Fprintln(&buf, ",")
		}
		fmt.Fprintf(&buf, "  ⟨%d, %d, %s, %s, %d, %s, %d, %s⟩",
			sRef.Cols, len(tc.msg), pirBoolLean(tc.magicOk), pirBoolLean(tc.seedOk),
			tc.count, pirBoolLean(tc.coeffBig), pirErrorCode(err), pirBoolLean(ans != nil))
	}
	_ = logsRef.take()
	fmt.Fprintln(&buf, "]")
	fmt.Fprintln(&buf)

	// 3. Equal-shape query privacy observations across distinct target indices.
	fmt.Fprintln(&buf, "structure ObservedPair where")
	fmt.Fprintln(&buf, "  recordSize : Nat")
	fmt.Fprintln(&buf, "  records : Nat")
	fmt.Fprintln(&buf, "  rows : Nat")
	fmt.Fprintln(&buf, "  cols : Nat")
	fmt.Fprintln(&buf, "  idxA : Nat")
	fmt.Fprintln(&buf, "  idxB : Nat")
	fmt.Fprintln(&buf, "  colA : Nat")
	fmt.Fprintln(&buf, "  rowA : Nat")
	fmt.Fprintln(&buf, "  colB : Nat")
	fmt.Fprintln(&buf, "  rowB : Nat")
	fmt.Fprintln(&buf, "  queryBytesA : Nat")
	fmt.Fprintln(&buf, "  queryBytesB : Nat")
	fmt.Fprintln(&buf, "  answerBytesA : Nat")
	fmt.Fprintln(&buf, "  answerBytesB : Nat")
	fmt.Fprintln(&buf, "  queryHeaderEq : Bool")
	fmt.Fprintln(&buf, "  answerHeaderEq : Bool")
	fmt.Fprintln(&buf, "  logEq : Bool")
	fmt.Fprintln(&buf, "  decodedEq : Bool")
	fmt.Fprintln(&buf)
	fmt.Fprintln(&buf, "def observedPairs : List ObservedPair := [")
	pairSpecs := []struct {
		label string
		size  int
		n     int
		a, b  int
	}{
		{"notes-pair", 380, 300, 0, 299},
		{"notes-mid", 380, 300, 17, 211},
		{"witness-span", CellBytes + 904, 30, 0, 29},
		{"witness-mid", CellBytes + 904, 30, 3, 22},
	}
	rng := rand.NewChaCha8([32]byte{'p', 'i', 'r', 'p', 'a', 'i', 'r'})
	for i, ps := range pairSpecs {
		srv, cl, recs, logs := newTestServer(t, ps.label, ps.size, ps.n)
		s := srv.Shape()
		colA, rowA, err := s.Locate(ps.a)
		if err != nil {
			t.Fatal(err)
		}
		colB, rowB, err := s.Locate(ps.b)
		if err != nil {
			t.Fatal(err)
		}
		if colA == colB || rowA == rowB {
			t.Fatalf("%s: expected distinct col and row, got (%d,%d) and (%d,%d)", ps.label, colA, rowA, colB, rowB)
		}
		decA, qA, aA := fetch(t, srv, cl, ps.a, rng)
		logA := logs.take()
		decB, qB, aB := fetch(t, srv, cl, ps.b, rng)
		logB := logs.take()
		decOK := slices.Equal(decA, recs[ps.a]) && slices.Equal(decB, recs[ps.b])
		qHdrEq := bytes.Equal(qA[:headerBytes], qB[:headerBytes])
		aHdrEq := bytes.Equal(aA[:headerBytes], aB[:headerBytes])
		logEq := len(logA) == 1 && len(logB) == 1 && logA[0] == logB[0]
		if !decOK || !qHdrEq || !aHdrEq || !logEq || len(qA) != len(qB) || len(aA) != len(aB) {
			t.Fatalf("%s: privacy shape check failed: dec=%v qHdr=%v aHdr=%v log=%v", ps.label, decOK, qHdrEq, aHdrEq, logEq)
		}
		if i > 0 {
			fmt.Fprintln(&buf, ",")
		}
		fmt.Fprintf(&buf, "  ⟨%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %s, %s, %s, %s⟩",
			s.RecordSize, s.Records, s.Rows, s.Cols,
			ps.a, ps.b, colA, rowA, colB, rowB,
			len(qA), len(qB), len(aA), len(aB),
			pirBoolLean(qHdrEq), pirBoolLean(aHdrEq), pirBoolLean(logEq), pirBoolLean(decOK))
	}
	fmt.Fprintln(&buf, "]")
	fmt.Fprintln(&buf)

	// 4. Snapshot lifecycle, single-slot eviction, reorg, and restart recovery observations.
	fmt.Fprintln(&buf, "structure ObservedLifecycle where")
	fmt.Fprintln(&buf, "  head : Nat")
	fmt.Fprintln(&buf, "  anchor : Nat")
	fmt.Fprintln(&buf, "  rebuilt : Bool")
	fmt.Fprintln(&buf, "  rebuilds : Nat")
	fmt.Fprintln(&buf, "  retainedCount : Nat")
	fmt.Fprintln(&buf, "  oldEvicted : Bool")
	fmt.Fprintln(&buf)
	fmt.Fprintln(&buf, "def observedLifecycle : List ObservedLifecycle := [")
	db := rawdb.NewMemoryDatabase()
	h := ghosttree.NewHistory(db)
	quiet := log.NewLogger(new(recordingHandler))
	specA := branchSpecs(1, 26, 0)
	chainA := replay(t, db, h, specA)
	chainA.sync()
	snapper := NewSnapshotter(db, h, quiet)
	if snapper.Current() != nil {
		t.Fatal("snapshot present before first Update")
	}

	type lifeRow struct {
		head, anchor  uint64
		rebuilt       bool
		rebuilds      uint64
		retainedCount int
		oldEvicted    bool
	}
	var lifeRows []lifeRow

	s19, reb19, err := snapper.Update(chainA.headers[19])
	if err != nil {
		t.Fatal(err)
	}
	lifeRows = append(lifeRows, lifeRow{19, s19.Header.Number, reb19, snapper.Rebuilds(), 1, false})

	s20, reb20, err := snapper.Update(chainA.headers[20])
	if err != nil {
		t.Fatal(err)
	}
	lifeRows = append(lifeRows, lifeRow{20, s20.Header.Number, reb20, snapper.Rebuilds(), 1, snapper.Current().ID != s19.ID})

	s25, reb25, err := snapper.Update(chainA.headers[25])
	if err != nil {
		t.Fatal(err)
	}
	lifeRows = append(lifeRows, lifeRow{25, s25.Header.Number, reb25, snapper.Rebuilds(), 1, false})

	// Reorg replacing anchor 20: old branch snapshot must be evicted and replaced.
	specB := append(slices.Clone(specA[:12]), branchSpecs(13, 28, 1)...)
	chainB := replay(t, db, h, specB)
	chainB.sync()
	sB, rebB, err := snapper.Update(chainB.headers[27])
	if err != nil {
		t.Fatal(err)
	}
	lifeRows = append(lifeRows, lifeRow{27, sB.Header.Number, rebB, snapper.Rebuilds(), 1, snapper.Current().ID != s20.ID})

	for i, r := range lifeRows {
		if i > 0 {
			fmt.Fprintln(&buf, ",")
		}
		fmt.Fprintf(&buf, "  ⟨%d, %d, %s, %d, %d, %s⟩",
			r.head, r.anchor, pirBoolLean(r.rebuilt), r.rebuilds, r.retainedCount, pirBoolLean(r.oldEvicted))
	}
	fmt.Fprintln(&buf, "]")
	fmt.Fprintln(&buf)

	// Restart recovery observations on BulkServer with pruned anchor state.
	fmt.Fprintln(&buf, "structure ObservedRestart where")
	fmt.Fprintln(&buf, "  head : Nat")
	fmt.Fprintln(&buf, "  expectedAnchor : Nat")
	fmt.Fprintln(&buf, "  served : Bool")
	fmt.Fprintln(&buf, "  servedAnchor : Nat")
	fmt.Fprintln(&buf, "  tailBlocks : Nat")
	fmt.Fprintln(&buf, "  stateReadsDelta : Nat")
	fmt.Fprintln(&buf)
	fmt.Fprintln(&buf, "def observedRestart : List ObservedRestart := [")
	sc := newStateChain(t, 47)
	kept := func(n uint64) bool { return n >= 46 }
	nd := &node{c: sc, has: kept}
	rsrv, _ := newRestartServer(t, sc, nd)

	type restartRow struct {
		head, expAnchor uint64
		served          bool
		servedAnchor    uint64
		tailBlocks      int
		readsDelta      int
	}
	var restartRows []restartRow

	// Head 47 with anchor 40 state pruned: refuses cleanly, serves nothing.
	readsBefore := nd.reads
	err = rsrv.Update(sc.headers[47])
	if !errors.Is(err, ErrStateUnavailable) {
		t.Fatalf("expected ErrStateUnavailable at head 47, got %v", err)
	}
	_, hdrErr := rsrv.Header("wallet")
	if !errors.Is(hdrErr, ErrNoSnapshot) {
		t.Fatalf("expected ErrNoSnapshot after failed restart update, got %v", hdrErr)
	}
	restartRows = append(restartRows, restartRow{47, 40, false, 0, 0, nd.reads - readsBefore})

	// Head 48..59 in same pruned interval: waiting suppresses retries, still serves nothing.
	sc.extend(61)
	nd.has = func(n uint64) bool { return kept(n) || n >= 48 }
	readsBefore = nd.reads
	err = rsrv.Update(sc.headers[59])
	if !errors.Is(err, ErrStateUnavailable) || rsrv.Snapshot() != nil {
		t.Fatalf("expected waiting refusal at head 59, got %v", err)
	}
	restartRows = append(restartRows, restartRow{59, 40, false, 0, 0, nd.reads - readsBefore})

	// Head 60 reaches next anchor: recovers and serves anchor 60 with 0 tail blocks.
	readsBefore = nd.reads
	if err := rsrv.Update(sc.headers[60]); err != nil {
		t.Fatalf("head 60 recovery failed: %v", err)
	}
	hd60, err := rsrv.Header("wallet")
	if err != nil {
		t.Fatal(err)
	}
	bl60, err := rsrv.Blocks("wallet", 0)
	if err != nil {
		t.Fatal(err)
	}
	restartRows = append(restartRows, restartRow{60, 60, true, hd60.Number, len(bl60), nd.reads - readsBefore})

	// Head 61 stays on anchor 60 with 1 tail block (61).
	readsBefore = nd.reads
	if err := rsrv.Update(sc.headers[61]); err != nil {
		t.Fatalf("head 61 failed: %v", err)
	}
	hd61, err := rsrv.Header("wallet")
	if err != nil {
		t.Fatal(err)
	}
	bl61, err := rsrv.Blocks("wallet", 0)
	if err != nil {
		t.Fatal(err)
	}
	restartRows = append(restartRows, restartRow{61, 60, true, hd61.Number, len(bl61), nd.reads - readsBefore})

	for i, r := range restartRows {
		if i > 0 {
			fmt.Fprintln(&buf, ",")
		}
		fmt.Fprintf(&buf, "  ⟨%d, %d, %s, %d, %d, %d⟩",
			r.head, r.expAnchor, pirBoolLean(r.served), r.servedAnchor, r.tailBlocks, r.readsDelta)
	}
	fmt.Fprintln(&buf, "]")
	fmt.Fprintln(&buf)

	// 5. Bulk fallback block-range bounds and hint table overflow bounds.
	bc, btags := bulkTestChain(t)
	bsrv, _ := newTestBulkServer(t, bc, Budget{Window: time.Minute, PerClient: 1000, Total: 1000})
	if err := bsrv.Update(bc.headers[23]); err != nil {
		t.Fatal(err)
	}
	fmt.Fprintln(&buf, "structure ObservedBulk where")
	fmt.Fprintln(&buf, "  anchor : Nat")
	fmt.Fprintln(&buf, "  head : Nat")
	fmt.Fprintln(&buf, "  after : Nat")
	fmt.Fprintln(&buf, "  returned : Nat")
	fmt.Fprintln(&buf, "  firstBlock : Nat")
	fmt.Fprintln(&buf, "  lastBlock : Nat")
	fmt.Fprintln(&buf)
	fmt.Fprintln(&buf, "def observedBulk : List ObservedBulk := [")
	afters := []uint64{0, 19, 20, 21, 22, 23, 100}
	for i, after := range afters {
		blks, err := bsrv.Blocks("wallet", after)
		if err != nil {
			t.Fatal(err)
		}
		first, last := uint64(0), uint64(0)
		if len(blks) > 0 {
			first = blks[0].Number
			last = blks[len(blks)-1].Number
		}
		if i > 0 {
			fmt.Fprintln(&buf, ",")
		}
		fmt.Fprintf(&buf, "  ⟨20, 23, %d, %d, %d, %d⟩", after, len(blks), first, last)
	}
	fmt.Fprintln(&buf, "]")
	fmt.Fprintln(&buf)

	// Hint table bounds from live NewHintTable.
	tagList := make([][ghosttree.TagBytes]byte, 59)
	for i := range tagList {
		tagList[i] = tagBytes(btags[i])
	}
	ht, err := NewHintTable(ghosttree.Coin, 0, tagList)
	if err != nil {
		t.Fatal(err)
	}
	if len(ht.Buckets) != 1 {
		t.Fatalf("unexpected hint bucket count: got %d, want 1", len(ht.Buckets))
	}
	if ht.Buckets[0].Total != 59 || len(ht.Buckets[0].Slots) != HintSlots || len(ht.Overflow) != 59-HintSlots {
		t.Fatalf("unexpected hint table: buckets=%d total=%d slots=%d overflow=%d",
			len(ht.Buckets), ht.Buckets[0].Total, len(ht.Buckets[0].Slots), len(ht.Overflow))
	}
	fmt.Fprintln(&buf, "structure ObservedHint where")
	fmt.Fprintln(&buf, "  leafCount : Nat")
	fmt.Fprintln(&buf, "  bucketCount : Nat")
	fmt.Fprintln(&buf, "  bucketTotal : Nat")
	fmt.Fprintln(&buf, "  inlineSlots : Nat")
	fmt.Fprintln(&buf, "  overflowOffset : Nat")
	fmt.Fprintln(&buf, "  overflowCount : Nat")
	fmt.Fprintln(&buf, "  totalOverflow : Nat")
	fmt.Fprintln(&buf)
	fmt.Fprintf(&buf, "def observedHint : ObservedHint := ⟨%d, %d, %d, %d, %d, %d, %d⟩\n",
		ht.Count, len(ht.Buckets), ht.Buckets[0].Total, len(ht.Buckets[0].Slots),
		ht.Buckets[0].Overflow, ht.Buckets[0].overflowCount(), len(ht.Overflow))
	fmt.Fprintln(&buf)
	fmt.Fprintln(&buf, "end Ghost.PIRProtocol")

	if err := os.WriteFile(outPath, buf.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
}
