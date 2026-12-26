package core

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
)

var (
	restoreFailed = errors.New("restore failed")
	importFailed  = errors.New("insertion failed")
	forkFailed    = errors.New("fork check failed")
)

func ancestorError(e error) string {
	switch e {
	case nil:
		return "none"
	case errInsertionInterrupted:
		return "some interrupted"
	case restoreFailed:
		return "fixtureError 710"
	case importFailed:
		return "fixtureError 711"
	case forkFailed:
		return "fixtureError 712"
	}
	switch e.Error() {
	case "missing parent":
		return "some missing"
	case "sidechain ghost-state attack":
		return "some repeatedRoot"
	}
	panic(e)
}

type ancestorInput struct {
	size        uint64
	state, lane string
}

type ancestorTrial struct {
	index                            int             // -1 for detached recovery
	inputs                           []ancestorInput // oldest first
	reorg                            bool
	forkError                        error
	stopWalk, stopReplay, failReplay int // one-based, zero for no interruption
}

type ancestorBackend struct {
	trial                       ancestorTrial
	forker, triedb              *ancestorBackend
	head                        *types.Block
	blocks                      types.Blocks
	probingCanonical, replaying bool
	lastState, calls            int
	trace                       []string
	sizes                       []int
	submitted                   []int
}

func newAncestorBackend(sample ancestorTrial) *ancestorBackend {
	bc := &ancestorBackend{trial: sample}
	bc.forker, bc.triedb = bc, bc
	var parent common.Hash
	for i := range sample.inputs {
		b := routeBlock(i+1, parent, common.BigToHash(big.NewInt(int64(i+1))), 1, false)
		bc.blocks = append(bc.blocks, b)
		parent = b.Hash()
	}
	bc.head = routeBlock(len(bc.blocks)+1, parent, types.EmptyRootHash, 2, false)
	return bc
}

func ancestorKey(i int) string { return fmt.Sprintf("⟨%d, %d⟩", i, i) }

func (bc *ancestorBackend) note(format string, args ...any) {
	if len(bc.blocks) < 100 {
		bc.trace = append(bc.trace, fmt.Sprintf(format, args...))
	}
}

func (bc *ancestorBackend) block(hash common.Hash, number uint64) *types.Block {
	if number == 0 && hash == (common.Hash{}) {
		return nil
	}
	b := bc.blocks[number-1]
	if b.Hash() != hash {
		panic("hash and number disagree")
	}
	return b
}

func (bc *ancestorBackend) GetBlock(hash common.Hash, number uint64) *types.Block {
	key := ancestorKey(int(number))
	if bc.replaying {
		bc.note(".load %s", key)
	} else {
		bc.note(".parent .blocks %s", key)
	}
	return bc.block(hash, number)
}

func (bc *ancestorBackend) GetHeader(hash common.Hash, number uint64) *types.Header {
	bc.note(".parent .headers %s", ancestorKey(int(number)))
	b := bc.block(hash, number)
	if b == nil {
		return nil
	}
	return b.Header()
}

func (bc *ancestorBackend) CurrentBlock() *types.Header { return bc.head.Header() }
func (bc *ancestorBackend) GetBlockByNumber(n uint64) *types.Block {
	b := bc.blocks[n-1]
	switch bc.trial.inputs[n-1].lane {
	case "canonical":
		bc.probingCanonical = true
		return b
	case "sameRoot":
		return routeBlock(int(n), b.ParentHash(), b.Root(), 9, false)
	}
	return nil
}

func (bc *ancestorBackend) GetTd(hash common.Hash, n uint64) *big.Int {
	if hash != bc.head.Hash() {
		bc.block(hash, n)
		if bc.probingCanonical {
			bc.note(".canonicalTd %s", ancestorKey(int(n)))
			bc.probingCanonical = false
		} else {
			bc.note(".parentTd %s", ancestorKey(int(n)))
		}
	}
	return new(big.Int).SetUint64(n * 10)
}

func (bc *ancestorBackend) HasBlock(hash common.Hash, n uint64) bool {
	bc.block(hash, n)
	return bc.trial.inputs[n-1].lane == "stored"
}

func (bc *ancestorBackend) writeBlockWithoutState(b *types.Block, td *big.Int) error {
	n := int(b.NumberU64())
	if bc.trial.inputs[n-1].lane == "stoppedWrite" {
		return errInsertionInterrupted
	}
	bc.note(".write %s %d", ancestorKey(n), td.Uint64())
	return nil
}

func (bc *ancestorBackend) ReorgNeeded(current, candidate *types.Header) (bool, error) {
	if current.Hash() != bc.head.Hash() {
		panic("unexpected current head")
	}
	bc.block(candidate.Hash(), candidate.Number.Uint64())
	bc.note(".fork %s", ancestorKey(int(candidate.Number.Uint64())))
	return bc.trial.reorg, bc.trial.forkError
}

func (bc *ancestorBackend) HasState(root common.Hash) bool {
	n := int(root.Big().Uint64())
	bc.note(".state %s", ancestorKey(n))
	bc.lastState = n
	bc.replaying = bc.trial.inputs[n-1].state == "available"
	return bc.replaying
}

func (bc *ancestorBackend) stateRecoverable(root common.Hash) bool {
	if int(root.Big().Uint64()) != bc.lastState {
		panic("inconsistent root")
	}
	s := bc.trial.inputs[bc.lastState-1].state
	return s == "recoverable" || s == "cannotRestore"
}

func (bc *ancestorBackend) Recover(root common.Hash) error {
	n := int(root.Big().Uint64())
	bc.note(".restore %s", ancestorKey(n))
	if bc.trial.inputs[n-1].state == "cannotRestore" {
		return restoreFailed
	}
	bc.replaying = true
	return nil
}

func (bc *ancestorBackend) insertStopped() bool {
	if !bc.replaying {
		return bc.lastState == bc.trial.stopWalk
	}
	if bc.trial.index < 0 {
		return bc.lastState+1 == bc.trial.stopReplay
	}
	return bc.calls == bc.trial.stopReplay
}

func (bc *ancestorBackend) blockSize(b *types.Block) uint64 {
	return bc.trial.inputs[b.NumberU64()-1].size
}

func (bc *ancestorBackend) insertChain(rows types.Blocks, seals, setHead bool) (int, error) {
	if seals || setHead != (bc.trial.index >= 0) || len(rows) == 0 {
		panic("wrong import arguments")
	}
	bc.calls++
	bc.sizes = append(bc.sizes, len(rows))
	var keys []string
	for _, b := range rows {
		n := int(b.NumberU64())
		if bc.blocks[n-1] != b {
			panic("incorrect replay block")
		}
		bc.lastState = n
		keys = append(keys, ancestorKey(n))
		bc.submitted = append(bc.submitted, n)
	}
	bc.note(".submit %s %t %t", routeList(keys), seals, setHead)
	var err error
	if setHead && bc.calls == bc.trial.failReplay || !setHead && bc.lastState == bc.trial.failReplay {
		err = importFailed
	}
	return 40 + len(rows), err
}

func (bc *ancestorBackend) run() (int, error) {
	if bc.trial.index < 0 {
		hash, err := bc.recoverAncestors(bc.blocks[len(bc.blocks)-1])
		if hash == (common.Hash{}) {
			return 0, err
		}
		for i, b := range bc.blocks {
			if b.Hash() == hash {
				return i + 1, err
			}
		}
		panic("unexpected returned hash")
	}
	results := make(chan error, len(bc.blocks))
	for _, row := range bc.trial.inputs {
		err := consensus.ErrPrunedAncestor
		if row.lane == "otherError" {
			err = consensus.ErrUnknownAncestor
		}
		results <- fmt.Errorf("ancestor: %w", err)
	}
	it := newInsertIterator(bc.blocks, results, nil)
	for range bc.trial.index {
		it.next()
	}
	block, _ := it.next()
	return bc.insertSideChain(block, it)
}

func TestAncestorRecord(t *testing.T) {
	base := ancestorInput{1, "available", "canonical"}
	cold := ancestorInput{1, "cold", "newBlock"}
	cached := ancestorInput{2, "cold", "stored"}
	restored := ancestorInput{1, "recoverable", "newBlock"}
	failed := ancestorInput{1, "cannotRestore", "newBlock"}
	equal := ancestorInput{1, "cold", "sameRoot"}
	stopped := ancestorInput{1, "cold", "stoppedWrite"}
	unrelated := ancestorInput{1, "cold", "otherError"}
	same := ancestorInput{1, "cold", "canonical"}
	threshold := ancestorInput{64 * 1024 * 1024, "cold", "newBlock"}
	huge := ancestorInput{math.MaxUint64, "cold", "newBlock"}
	path := []ancestorInput{base, cold, cold, cold}
	heavy := []ancestorInput{base, threshold, cold, threshold, cold, cold}
	var rows []string
	for _, sample := range []ancestorTrial{
		{index: -1, inputs: []ancestorInput{base}},
		{index: -1, inputs: []ancestorInput{cold, restored}},
		{index: -1, inputs: []ancestorInput{cold, failed, cold}},
		{index: -1, inputs: []ancestorInput{cold, cold}},
		{index: -1, inputs: []ancestorInput{cold, cold}, stopWalk: 1},
		{index: -1, inputs: path},
		{index: -1, inputs: path, stopWalk: 3},
		{index: -1, inputs: path, stopReplay: 3},
		{index: -1, inputs: path, failReplay: 2},
		{index: -1, inputs: path, failReplay: 3},
		{index: -1, inputs: path, failReplay: 4},
		{index: -1, inputs: []ancestorInput{base, restored, cold, cold}},
		{inputs: []ancestorInput{base}},
		{inputs: []ancestorInput{cold, cold, cached, cold}},
		{inputs: []ancestorInput{cold, same, cold, cached, unrelated, cold}},
		{inputs: []ancestorInput{cold, same, same, unrelated}, reorg: true},
		{inputs: []ancestorInput{base, equal, cold}},
		{inputs: []ancestorInput{cold, stopped, cached}},
		{inputs: []ancestorInput{base, cached, cold}, forkError: forkFailed, reorg: true},
		{inputs: []ancestorInput{cold, cold}, reorg: true},
		{inputs: []ancestorInput{failed, cold}, reorg: true},
		{inputs: []ancestorInput{restored, cold}, reorg: true},
		{inputs: path, index: 3, reorg: true},
		{inputs: path, index: 3, reorg: true, failReplay: 1},
		{inputs: []ancestorInput{base, threshold}, index: 1, reorg: true},
		{inputs: []ancestorInput{base, threshold, cold}, index: 2, reorg: true},
		{inputs: heavy, index: 5, reorg: true},
		{inputs: heavy, index: 5, reorg: true, stopReplay: 1},
		{inputs: heavy, index: 5, reorg: true, failReplay: 2},
		{inputs: heavy, index: 5, reorg: true, failReplay: 3},
		{inputs: []ancestorInput{base, cold, huge, cold}, index: 3, reorg: true},
	} {
		bc := newAncestorBackend(sample)
		value, err := bc.run()
		var inputs []string
		for _, row := range sample.inputs {
			inputs = append(inputs, fmt.Sprintf("⟨%d, .%s, .%s⟩", row.size, row.state, row.lane))
		}
		start := "none"
		if sample.index >= 0 {
			start = fmt.Sprintf("some %d", sample.index)
		}
		rows = append(rows, fmt.Sprintf("  (⟨%s, %s,\n    ⟨%t, %s⟩, %d, %d, %d⟩,\n   (%s,\n    %d, %s))",
			start, routeList(inputs), sample.reorg, ancestorError(sample.forkError), sample.stopWalk,
			sample.stopReplay, sample.failReplay, routeList(bc.trace), value, ancestorError(err)))
	}
	src := "-- Recorded by TestAncestorRecord on the selected Go helper bodies.\nimport AncestorFixtures\n\nnamespace Ghost.Ancestors\n\n" +
		"def trials : List (Trial × (List Action × Nat × Routing.Err)) := [\n" + strings.Join(rows, ",\n") + "]\n\nend Ghost.Ancestors\n"
	if err := os.WriteFile(os.Getenv("GHOST_ANCESTOR_ROWS"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d helper traces", len(rows))
}

// Exercise real loop counts without allocating large block payloads.
func TestAncestorSegments(t *testing.T) {
	for _, row := range []struct {
		n       int
		batches []int
	}{
		{2047, []int{2047}}, {2048, []int{2048}}, {2049, []int{2048, 1}},
		{4096, []int{2048, 2048}}, {4097, []int{2048, 2048, 1}},
	} {
		entries := make([]ancestorInput, row.n+1)
		entries[0] = ancestorInput{1, "available", "canonical"}
		for i := 1; i <= row.n; i++ {
			entries[i] = ancestorInput{1, "cold", "newBlock"}
		}
		bc := newAncestorBackend(ancestorTrial{index: row.n, inputs: entries, reorg: true})
		value, err := bc.run()
		want := 0
		if row.n%2048 != 0 {
			want = 40 + row.n%2048
		}
		if err != nil || value != want || !slices.Equal(bc.sizes, row.batches) || len(bc.submitted) != row.n {
			t.Fatalf("replay of %d blocks gave %v and (%d,%v)", row.n, bc.sizes, value, err)
		}
		for i, n := range bc.submitted {
			if n != i+2 {
				t.Fatalf("expected label %d at %d, got %d", i+2, i, n)
			}
		}
	}
}

// Run both untouched helper methods with the routing package's memory
// database. Only the verifier outcomes are injected for recursive imports.
func TestAncestorDirect(t *testing.T) {
	fresh := func(result error, td int64) *BlockChain {
		bc := routeChain(t, []error{result})
		head := routeBlock(64, common.Hash{}, types.EmptyRootHash, 1, false)
		bc.currentBlock.Store(head.Header())
		rawdb.WriteTd(bc.db, head.Hash(), 64, big.NewInt(td))
		return bc
	}
	for _, mode := range []string{"stored", "reorg", "stopped", "sameRoot"} {
		td := int64(100)
		if mode == "reorg" {
			td = 1
		}
		bc := fresh(nil, td)
		first := routeBlock(1, bc.genesisBlock.Hash(), types.EmptyRootHash, 1, false)
		second := routeBlock(2, first.Hash(), types.EmptyRootHash, 1, false)
		third := routeBlock(3, second.Hash(), types.EmptyRootHash, 1, false)
		blocks := types.Blocks{first, second, third}
		if mode == "stopped" {
			bc.StopInsert()
		}
		if mode == "sameRoot" {
			alt := routeBlock(1, bc.genesisBlock.Hash(), first.Root(), 2, false)
			rawdb.WriteBlock(bc.db, alt)
			rawdb.WriteCanonicalHash(bc.db, alt.Hash(), 1)
		}
		stream := make(chan error, 3)
		stream <- consensus.ErrPrunedAncestor
		stream <- fmt.Errorf("nested: %w", consensus.ErrPrunedAncestor)
		stream <- consensus.ErrUnknownAncestor
		it := newInsertIterator(blocks, stream, nil)
		block, _ := it.next()
		idx, err := bc.insertSideChain(block, it)
		switch mode {
		case "stored":
			if idx != 2 || err != nil {
				t.Fatalf("expected index 2, got %d %v", idx, err)
			}
		case "reorg":
			if idx != 0 || err != nil {
				t.Fatalf("unexpected anchored result %d %v", idx, err)
			}
		case "stopped":
			if idx != 0 || err != errInsertionInterrupted {
				t.Fatalf("unexpected insertion stop %d %v", idx, err)
			}
		case "sameRoot":
			if idx != 0 || err == nil || ancestorError(err) != "some repeatedRoot" {
				t.Fatalf("unexpected root decision %d %v", idx, err)
			}
		}
		for i, b := range blocks {
			n := b.NumberU64()
			written := i < 2 && (mode == "stored" || mode == "reorg")
			total := rawdb.ReadTd(bc.db, b.Hash(), n)
			if (total != nil) != written || rawdb.HasBody(bc.db, b.Hash(), n) != written ||
				(written && total.Cmp(big.NewInt(int64(i+2))) != 0) {
				t.Fatalf("unexpected stored block %d in %s", i, mode)
			}
		}
	}
	for _, mode := range []string{"present", "missing", "stopped", "failed", "passed"} {
		verdict := importFailed
		if mode == "passed" {
			verdict = ErrKnownBlock
		}
		bc := fresh(verdict, 100)
		parent, root := bc.genesisBlock.Hash(), common.Hash{1}
		if mode == "present" {
			root = types.EmptyRootHash
		}
		if mode == "missing" {
			parent = common.Hash{99}
		}
		if mode == "stopped" {
			bc.StopInsert()
		}
		tip := routeBlock(1, parent, root, 1, false)
		if mode == "passed" {
			rawdb.WriteBlock(bc.db, tip)
			rawdb.WriteTd(bc.db, tip.Hash(), 1, big.NewInt(2))
		}
		hash, err := bc.recoverAncestors(tip)
		switch mode {
		case "passed", "present":
			if err != nil || hash != tip.Hash() {
				t.Fatalf("unexpected recovery %s %v", mode, err)
			}
		case "missing":
			if hash != (common.Hash{}) || err == nil || ancestorError(err) != "some missing" {
				t.Fatal("unexpected missing ancestor result")
			}
		case "stopped":
			if hash != (common.Hash{}) || err != errInsertionInterrupted {
				t.Fatal("unexpected stopped recovery")
			}
		case "failed":
			if hash != parent || err != importFailed {
				t.Fatal("failed replay did not return its parent and error")
			}
		}
	}
}
