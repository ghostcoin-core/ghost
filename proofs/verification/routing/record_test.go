package core

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/common/lru"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/state/snapshot"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/types/goethereum"
	"github.com/ethereum/go-ethereum/triedb"
)

const (
	routeKnown = 1 << iota
	routePruned
	routeFuture
	routeUnknown
	routeOther
)

func routeError(mask int) error {
	var matches []error
	for i, e := range []error{ErrKnownBlock, consensus.ErrPrunedAncestor, consensus.ErrFutureBlock, consensus.ErrUnknownAncestor, errors.New("other")} {
		if mask&(1<<i) != 0 {
			matches = append(matches, e)
		}
	}
	if len(matches) == 0 {
		return nil
	}
	return fmt.Errorf("route: %w", errors.Join(matches...))
}

func routeLabel(tag int, err error) string {
	if err == nil {
		return "none"
	}
	return fmt.Sprintf("some (.supplied %d ⟨%t, %t, %t, %t⟩)", tag,
		errors.Is(err, ErrKnownBlock), errors.Is(err, consensus.ErrPrunedAncestor),
		errors.Is(err, consensus.ErrFutureBlock), errors.Is(err, consensus.ErrUnknownAncestor))
}

func routeList[T any](xs []T) string {
	out := make([]string, len(xs))
	for i, x := range xs {
		out[i] = fmt.Sprint(x)
	}
	return "[" + strings.Join(out, ", ") + "]"
}

func routeBlock(n int, parent, root common.Hash, stamp uint64, zero bool) *types.Block {
	diff := big.NewInt(1)
	if zero {
		diff.SetUint64(0)
	}
	header := &types.Header{Number: big.NewInt(int64(n)), Difficulty: diff, ParentHash: parent, Root: root, Time: stamp}
	return types.NewBlockWithHeader(header)
}

type routeEngine struct {
	consensus.Engine
	results []error
}

func (e *routeEngine) VerifyHeaders(_ consensus.ChainHeaderReader, _ []*types.Header, _ []bool) (chan<- struct{}, <-chan error) {
	out := make(chan error, len(e.results))
	for _, err := range e.results {
		out <- err
	}
	return make(chan struct{}), out
}

type routeValidator struct {
	Validator
	bodies []error
	stop   func()
}

func (v *routeValidator) ValidateBody(b *types.Block) error {
	if v.stop != nil {
		v.stop()
	}
	return v.bodies[b.NumberU64()-1]
}

func routeChain(t *testing.T, errs []error) *BlockChain {
	t.Helper()
	db := rawdb.NewMemoryDatabase()
	genesis := routeBlock(0, common.Hash{}, types.EmptyRootHash, 0, false)
	rawdb.WriteBlock(db, genesis)
	rawdb.WriteCanonicalHash(db, genesis.Hash(), 0)
	rawdb.WriteTd(db, genesis.Hash(), 0, big.NewInt(1))
	cfg := &goethereum.ChainConfig{ChainID: big.NewInt(17)}
	engine := &routeEngine{results: make([]error, len(errs))}
	body := &routeValidator{bodies: make([]error, len(errs))}
	for i, err := range errs {
		if i%2 == 0 {
			engine.results[i] = err
		} else {
			body.bodies[i] = err
		}
	}
	hc, err := NewHeaderChain(db, cfg, engine, func() bool { return false })
	if err != nil {
		t.Fatal(err)
	}
	bc := &BlockChain{genesisBlock: genesis, db: db, hc: hc, chainConfig: cfg, engine: engine, validator: body,
		futureBlocks: lru.NewCache[common.Hash, *types.Block](16),
		blockCache:   lru.NewCache[common.Hash, *types.Block](16)}
	bc.forker = &ForkChoice{chain: bc}
	bc.triedb = triedb.NewDatabase(db, nil)
	bc.stateCache = state.NewDatabaseWithNodeDB(db, bc.triedb)
	t.Cleanup(func() { bc.triedb.Close(); db.Close() })
	return bc
}

func routeSkipCases(t *testing.T) string {
	bc := routeChain(t, nil)
	snap, err := snapshot.New(snapshot.Config{CacheSize: 1}, bc.db, bc.triedb, types.EmptyRootHash)
	if err != nil {
		t.Fatal(err)
	}
	roots := []common.Hash{{}, {}, types.EmptyRootHash, {33}}
	labels := []string{"none", "some .zero", "some .present", "some .absent"}
	var kinds, rows []string
	for mask := 0; mask < 32; mask++ {
		kinds = append(kinds, routeLabel(mask, routeError(mask)))
	}
	for i, pair := range [][2]int{{0, 0}, {0, 0}, {0, 0}, {0, 1}, {0, 2}, {0, 3}, {1, 0}, {2, 0}, {3, 0}} {
		prev, lookup := pair[0], pair[1]
		enabled, available := i != 0, i == 1
		if enabled {
			bc.snaps = snap
		}
		root := common.Hash{66}
		if available {
			root = types.EmptyRootHash
		}
		parent := routeBlock(1, bc.genesisBlock.Hash(), roots[max(prev, lookup)], uint64(i+1), false)
		if lookup != 0 {
			rawdb.WriteHeader(bc.db, parent.Header())
		}
		block := routeBlock(2, parent.Hash(), root, 10, false)
		batch := types.Blocks{block}
		if prev != 0 {
			batch = types.Blocks{parent, block}
		}
		it := newInsertIterator(batch, nil, nil)
		it.index = len(batch) - 1
		var results []bool
		for mask := 0; mask < 32; mask++ {
			got := bc.skipBlock(routeError(mask), it)
			expect := mask&routeKnown != 0 && (!enabled || available || max(prev, lookup) == 3)
			if got != expect {
				t.Fatalf("skip mismatch view=%d mask=%d", i, mask)
			}
			results = append(results, got)
		}
		rows = append(rows, fmt.Sprintf("  ⟨⟨%t, %t, %s, %s⟩,\n    %s⟩", enabled, available, labels[prev], labels[lookup], routeList(results)))
	}
	return "def kinds : List Err := [\n  " + strings.Join(kinds, ",\n  ") + "]\n\ndef skipRows : List SkipCase := [\n" + strings.Join(rows, ",\n") + "]\n"
}

func routeClocks(t *testing.T) string {
	var rows []string
	for _, clock := range []int64{-31, -30, -1, 0, 987654321, math.MaxInt64, math.MinInt64} {
		limit := uint64(clock) + 30
		for _, stamp := range []uint64{limit - 1, limit, limit + 1} {
			for _, zero := range []bool{false, true} {
				bc := &BlockChain{futureBlocks: lru.NewCache[common.Hash, *types.Block](1)}
				b := routeBlock(1, common.Hash{}, types.EmptyRootHash, stamp, zero)
				err := bc.routingTimed(b, clock)
				queued := bc.futureBlocks.Contains(b.Hash())
				if (err != nil) != (stamp > limit) || queued != (stamp <= limit && !zero) {
					t.Fatal("clock mismatch")
				}
				result := ".ignore"
				if err != nil {
					if err.Error() != fmt.Sprintf("future block timestamp %v > allowed %v", stamp, limit) {
						t.Fatal(err)
					}
					result = fmt.Sprintf(".reject (.late %d %d)", stamp, limit)
				} else if queued {
					result = ".enqueue"
				}
				rows = append(rows, fmt.Sprintf("  ⟨⟨%d, %d, %t⟩, %s⟩", uint64(clock), stamp, zero, result))
			}
		}
	}
	return "\ndef clockRows : List ClockCase := [\n" + strings.Join(rows, ",\n") + "]\n"
}

// late and zero use one-based positions. post is the number of blocks
// already consumed by the normal loop when the tail fixture begins.
type routeSample struct {
	priorRejected                                           bool
	masks                                                   []int
	parentQueued, detached, missingTD, missingParent, reorg bool
	late, zero                                              int
	post                                                    int
}

func (s routeSample) setup(t *testing.T, errs []error) (*BlockChain, types.Blocks, []string) {
	bc := routeChain(t, errs)
	parent := bc.genesisBlock.Hash()
	if s.missingParent {
		parent = common.Hash{98}
	}
	if s.parentQueued {
		bc.futureBlocks.Add(parent, bc.genesisBlock)
	}
	head := routeBlock(64, common.Hash{}, types.EmptyRootHash, 0, false)
	bc.currentBlock.Store(head.Header())
	rawdb.WriteTd(bc.db, head.Hash(), 64, big.NewInt(100))
	var blocks types.Blocks
	var rows []string
	for i, err := range errs {
		stamp := uint64(1)
		if s.late == i+1 {
			stamp = math.MaxUint64
		}
		root := types.EmptyRootHash
		if s.missingParent {
			root = common.Hash{99}
		}
		b := routeBlock(i+1, parent, root, stamp, s.zero == i+1)
		blocks = append(blocks, b)
		parent = b.Hash()
		rawdb.WriteBlock(bc.db, b)
		props := []string{"err := " + routeLabel(i+1, err)}
		if !s.missingTD {
			td := int64(i + 2)
			if s.reorg {
				td += 100
			}
			rawdb.WriteTd(bc.db, b.Hash(), b.NumberU64(), big.NewInt(td))
		} else {
			props = append(props, "forkErr := some (.supplied 98 {})")
		}
		if s.reorg {
			props = append(props, "reorg := true", "canonical := false")
		} else {
			rawdb.WriteCanonicalHash(bc.db, b.Hash(), b.NumberU64())
		}
		if stamp != 1 || s.zero == i+1 {
			props = append(props, fmt.Sprintf("time := ⟨0, %d, %t⟩", stamp, s.zero == i+1))
		}
		rows = append(rows, "{ "+strings.Join(props, ", ")+" }")
	}
	if s.priorRejected {
		bc.futureBlocks.Add(blocks[0].Hash(), blocks[0])
	}
	return bc, blocks, rows
}

func routeTag(t *testing.T, err error, errs []error) int {
	if err == nil {
		return 0
	}
	for i, input := range errs {
		if err == input {
			return i + 1
		}
	}
	switch err.Error() {
	case "missing td":
		return 98
	case "missing parent":
		return 99
	}
	if strings.HasPrefix(err.Error(), "future block timestamp ") {
		return 100
	}
	t.Fatalf("unrecognized return error %v", err)
	return 0
}

func routeEffects(bc *BlockChain, blocks types.Blocks) (string, string) {
	var queued, bad []int
	for _, hash := range bc.futureBlocks.Keys() {
		for i, b := range blocks {
			if b.Hash() == hash {
				queued = append(queued, i)
			}
		}
	}
	for i, b := range blocks {
		if rawdb.ReadBadBlock(bc.db, b.Hash()) != nil {
			bad = append(bad, i)
		}
	}
	return routeList(queued), routeList(bad)
}

func (s routeSample) run(t *testing.T) (string, bool) {
	t.Helper()
	var errs []error
	for _, mask := range s.masks {
		errs = append(errs, routeError(mask))
	}
	bc, blocks, inputs := s.setup(t, errs)
	_, stream := bc.engine.VerifyHeaders(bc, nil, nil)
	var (
		normal bool
		stats  insertStats
		index  int
		err    error
	)
	phase := "none"
	if s.post > 0 {
		phase = fmt.Sprintf("some %d", s.post)
		it := newInsertIterator(blocks, stream, bc.validator)
		for range s.post {
			it.next()
		}
		b, e := it.next()
		index, err = bc.routingTail(it, b, e, &stats)
	} else {
		index, err = bc.routingFront(blocks, stream, !s.detached, &stats, &normal)
	}
	added, bad := routeEffects(bc, blocks)
	tag := routeTag(t, err, errs)
	// Compare each front fixture with the untouched node method on a fresh
	// memory DB. For a nonempty handoff request a stop during the first
	// body check, so the normal loop exits before state processing.
	direct := s.post == 0
	if direct {
		live, chain, _ := s.setup(t, errs)
		if normal && index < len(chain) {
			live.engine.(*routeEngine).results[index] = nil
			validator := live.validator.(*routeValidator)
			validator.bodies[index] = errs[index]
			validator.stop = live.StopInsert
		}
		i, e := live.insertChain(chain, true, !s.detached)
		puts, reports := routeEffects(live, chain)
		if i != index || routeTag(t, e, errs) != tag || puts != added || reports != bad {
			t.Fatalf("routing wrapper differs from insertChain for %+v", s)
		}
	}
	sideErr, recovery := "none", "none"
	if s.missingTD {
		sideErr = "some (.supplied 98 {})"
	}
	if s.missingParent {
		recovery = "some (.supplied 99 {})"
	}
	ctx := fmt.Sprintf("{ setHead := %t, firstParentQueued := %t, side := ⟨%d, %s⟩, recovery := %s }",
		!s.detached, s.parentQueued, len(blocks), sideErr, recovery)
	row := fmt.Sprintf("  ⟨%s, %s,\n   %s,\n   ⟨%t, %d, %d, %d, %d, %s, %s⟩⟩",
		ctx, phase, routeList(inputs), normal, index, tag, stats.queued, stats.ignored, added, bad)
	return row, direct
}

func TestRoutingRecord(t *testing.T) {
	src := "-- Recorded on the selected node by TestRoutingRecord.\nimport RoutingFixtures\n\nnamespace Ghost.Routing\n\n"
	src += routeSkipCases(t)
	src += routeClocks(t)
	var rows []string
	direct := 0
	const k, p, f, u, x = routeKnown, routePruned, routeFuture, routeUnknown, routeOther
	for _, sample := range []routeSample{
		{}, {masks: []int{0}}, {masks: []int{x}, priorRejected: true}, {masks: []int{u}},
		{masks: []int{k, k, k}}, {masks: []int{k, k, x}},
		{masks: []int{k, f, u}}, {masks: []int{k, u, u}, parentQueued: true},
		{masks: []int{k, k}, missingTD: true}, {masks: []int{k}, reorg: true},
		{masks: []int{f}}, {masks: []int{f, u, u}}, {masks: []int{f, u, u}, zero: 2},
		{masks: []int{f, u}, late: 1, zero: 1}, {masks: []int{f, u, u}, late: 2},
		{masks: []int{f, 0, u}}, {masks: []int{f, x}}, {masks: []int{f, f, u}},
		{masks: []int{u, u, u}, parentQueued: true}, {masks: []int{u, u, f}, parentQueued: true},
		{masks: []int{p}}, {masks: []int{p}, detached: true},
		{masks: []int{p}, missingTD: true}, {masks: []int{p}, missingParent: true, detached: true},
		{masks: []int{p | f | u}, parentQueued: true}, {masks: []int{f | u, u | x, u | p}},
		{masks: []int{k | x}}, {masks: []int{k, p}, detached: true},
		{masks: []int{0, f, u, u}, post: 1}, {masks: []int{0, f, u, x}, post: 1},
		{masks: []int{0, f, u, u}, post: 1, late: 4}, {masks: []int{0, f, u}, post: 1, zero: 2},
		{masks: []int{0, f, u}, post: 1, late: 2}, {masks: []int{0, u}, post: 1},
		{masks: []int{0, k | f, u | x}, post: 1}, {masks: []int{0}, post: 1},
	} {
		row, live := sample.run(t)
		rows = append(rows, row)
		if live {
			direct++
		}
	}
	if len(rows) != 36 || direct != 28 {
		t.Fatal("unexpected route coverage")
	}
	t.Logf("%d routes, %d direct insertChain comparisons", len(rows), direct)
	src += "\ndef routeRows : List RouteCase := [\n" + strings.Join(rows, ",\n") + "]\n\nend Ghost.Routing\n"
	if err := os.WriteFile(os.Getenv("GHOST_ROUTING_ROWS"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
}
