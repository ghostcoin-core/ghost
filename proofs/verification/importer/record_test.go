// Compiled with the pinned core package by project.py.
package core

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/consensus/ethash"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/trie"
)

// No sealing, rewards or network. Header acceptance is an observation.
// The ordinary iterator, processor, validator and chain writer run in core.
type importEngine struct {
	consensus.Engine
	refuse    uint64
	finalized int
}

func (e *importEngine) VerifyHeaders(_ consensus.ChainHeaderReader, hs []*types.Header, _ []bool) (chan<- struct{}, <-chan error) {
	results := make(chan error, len(hs))
	for _, h := range hs {
		if h.Number.Uint64() == e.refuse {
			results <- errors.New("header observation")
		} else {
			results <- nil
		}
	}
	return make(chan struct{}), results
}

func (e *importEngine) Finalize(consensus.ChainHeaderReader, *types.Header, *state.StateDB, []*types.Transaction, []*types.Header, []*types.Withdrawal) {
	e.finalized++
}

type importProbe struct {
	Validator
	Processor
	bodies, executions, states int
}

func (p *importProbe) ValidateBody(b *types.Block) error {
	p.bodies++
	return p.Validator.ValidateBody(b)
}

func (p *importProbe) Process(b *types.Block, st *state.StateDB, cfg vm.Config) (types.Receipts, []*types.Log, uint64, error) {
	p.executions++
	return p.Processor.Process(b, st, cfg)
}

func (p *importProbe) ValidateState(b *types.Block, st *state.StateDB, rs types.Receipts, gas uint64) error {
	p.states++
	return p.Validator.ValidateState(b, st, rs, gas)
}

func importFixture(t *testing.T, stage string, faultAt uint64, setHead bool) string {
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	engine := &importEngine{Engine: ethash.NewFullFaker()}
	if stage == "header" {
		engine.refuse = faultAt
	}
	bc, err := NewBlockChain(db, &CacheConfig{TrieDirtyDisabled: true, TrieCleanNoPrefetch: true}, ghost.InternalNetGenesis(), nil, engine, vm.Config{}, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer bc.Stop()
	p := &importProbe{Validator: bc.Validator(), Processor: bc.Processor()}
	bc.SetBlockValidatorAndProcessorForTesting(p, p)
	parent := bc.Genesis()
	st, err := bc.StateAt(parent.Root())
	if err != nil {
		t.Fatal(err)
	}
	var blocks types.Blocks
	for n := uint64(1); n <= 3; n++ {
		h := &types.Header{
			ParentHash: parent.Hash(), Number: new(big.Int).SetUint64(n), Time: parent.Time() + 30,
			GasLimit: 30000000, BaseFee: big.NewInt(1), Difficulty: big.NewInt(1), Root: parent.Root(),
		}
		roots, err := ghosttree.ReadHeaderFields(st, n)
		if err != nil {
			t.Fatal(err)
		}
		roots.SetOn(h)
		var txs types.Transactions
		if n == faultAt && stage == "processor" {
			txs = types.Transactions{types.NewTx(&types.LegacyTx{To: &common.Address{}})}
		}
		block := types.NewBlock(h, txs, nil, nil, trie.NewStackTrie(nil))
		if n == faultAt {
			h = block.Header()
			switch stage {
			case "tx":
				h.TxHash[0] ^= 1
			case "uncles":
				h.UncleHash[0] ^= 1
			case "gas":
				h.GasUsed = 1
			case "bloom":
				h.Bloom[0] = 1
			case "receipts":
				h.ReceiptHash[0] ^= 1
			case "root":
				h.Root[0] ^= 1
			case "coin":
				h.CoinTreeRoot[0] ^= 1
			case "data":
				h.DataTreeRoot[0] ^= 1
			case "dataMarker":
				h.DataMarkerRoot[0] ^= 1
			case "coinLookup":
				h.CoinLookupRoot[0] ^= 1
			case "dataLookup":
				h.DataLookupRoot[0] ^= 1
			case "coinMarker":
				h.CoinMarkerRoot[0] ^= 1
			case "digest":
				h.LookupDigest[0] ^= 1
			}
			block = block.WithSeal(h)
		}
		blocks = append(blocks, block)
		parent = block
	}
	cursor := "none"
	if setHead {
		var index int
		index, err = bc.InsertChain(blocks)
		cursor = fmt.Sprintf("some %d", index)
	} else {
		// The direct public call accepts exactly one block and returns only an error.
		err = bc.InsertBlockWithoutSetHead(blocks[0])
	}
	mask := 0
	for i, b := range blocks {
		if bc.HasBlock(b.Hash(), b.NumberU64()) {
			mask |= 1 << i
		}
	}
	if (stage == "valid") != (err == nil) {
		t.Fatalf("%s head=%v at %d, error %v", stage, setHead, faultAt, err)
	}
	return fmt.Sprintf("  ⟨.%s, %d, %t, ⟨%t, %s, %d, %d, %d, %d, %d, %d⟩⟩",
		stage, faultAt, setHead, err == nil, cursor, p.bodies, p.executions, engine.finalized, p.states, mask, bc.CurrentBlock().Number.Uint64())
}

func TestImportProjection(t *testing.T) {
	var rows []string
	for _, head := range []bool{true, false} {
		rows = append(rows, importFixture(t, "valid", 0, head))
		for _, stage := range []string{"header", "uncles", "tx", "processor", "gas", "bloom", "receipts", "coin", "data", "dataMarker", "coinLookup", "dataLookup", "coinMarker", "digest", "root"} {
			for n := uint64(1); n <= 3; n++ {
				if !head && n > 1 {
					break
				}
				rows = append(rows, importFixture(t, stage, n, head))
			}
		}
	}
	text := "-- Recorded by the compiled chain import test.\nimport ImportFixtures\n\nnamespace Ghost.Import\n\ndef observations : List Row := [\n" + strings.Join(rows, ",\n") + "]\n\nend Ghost.Import\n"
	if err := os.WriteFile(os.Getenv("IMPORT_ROWS"), []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("recorded %d in-memory imports", len(rows))
}
