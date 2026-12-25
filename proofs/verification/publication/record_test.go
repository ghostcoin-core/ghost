// A test-only overlay in the selected node. All blocks are synthetic and
// local to an empty in-memory chain. No transactions execute and no seals
// are computed. Only the publication routines are under test.
package core

import (
	"encoding/binary"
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
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/trie"
)

// Hide the TD only from the fork selector in one error fixture. The state
// writer still has the actual parent TD and succeeds before selection.
type publicationNoTD struct{ *BlockChain }

func (publicationNoTD) GetTd(common.Hash, uint64) *big.Int { return nil }

type publicationBlock struct {
	id       int
	block    *types.Block
	receipts types.Receipts
	logs     []*types.Log
}

func publicationChild(parent publicationBlock, id int, difficulty int64, n int) publicationBlock {
	p := parent.block
	h := &types.Header{
		Number: new(big.Int).Add(p.Number(), big.NewInt(1)), ParentHash: p.Hash(),
		Difficulty: big.NewInt(difficulty), Root: p.Root(), Time: p.Time() + 1,
		GasLimit: p.GasLimit(), BaseFee: big.NewInt(1), Extra: []byte{byte(id)},
	}
	ghosttree.GenesisHeaderFields().SetOn(h)
	var logs []*types.Log
	for i := 0; i < n; i++ {
		logs = append(logs, &types.Log{Data: binary.BigEndian.AppendUint64(nil, uint64(id*1000+i))})
	}
	var txs types.Transactions
	var receipts types.Receipts
	if len(logs) != 0 {
		// One inert transaction per receipt for the reorg log reader.
		txs = types.Transactions{types.NewTx(&types.LegacyTx{To: &common.Address{}, Nonce: uint64(id)})}
		receipts = types.Receipts{{Status: 1, Logs: logs}}
		receipts[0].Bloom = types.CreateBloom(receipts)
	}
	return publicationBlock{id, types.NewBlock(h, txs, nil, receipts, trie.NewStackTrie(nil)), receipts, logs}
}

func publicationLogs(logs []*types.Log, removed bool) string {
	if len(logs) == 0 {
		return "[]"
	}
	var spans []string
	var start, count uint64
	for _, l := range logs {
		if l.Removed != removed || len(l.Data) != 8 {
			panic("wrong log payload")
		}
		id := binary.BigEndian.Uint64(l.Data)
		if count != 0 && id != start+count {
			spans = append(spans, fmt.Sprintf("logSpan %d %d", start, count))
			count = 0
		}
		if count == 0 {
			start = id
		}
		count++
	}
	spans = append(spans, fmt.Sprintf("logSpan %d %d", start, count))
	return "(" + strings.Join(spans, " ++ ") + ")"
}

func publicationSegments(blocks []publicationBlock) string {
	var parts []string
	for _, b := range blocks {
		parts = append(parts, fmt.Sprintf("⟨%d, %s⟩", b.id, publicationLogs(b.logs, false)))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func publicationError(err error) string {
	switch {
	case err == nil:
		return "none"
	case errors.Is(err, errChainStopped):
		return "some .stopped"
	case errors.Is(err, consensus.ErrUnknownAncestor):
		return "some (.write 1)"
	case err.Error() == "missing td":
		return "some (.choice 2)"
	case errors.Is(err, errInvalidNewChain):
		return "some (.reorg 3)"
	default:
		panic(err)
	}
}

func TestPublicationProjection(t *testing.T) {
	var rows []string
	exercise := func(mode string) {
		db := rawdb.NewMemoryDatabase()
		defer db.Close()
		genesis := ghost.InternalNetGenesis()
		if len(genesis.Alloc) != 0 {
			t.Fatal("expected empty internal genesis")
		}
		bc, err := NewBlockChain(db, &CacheConfig{TrieDirtyDisabled: true}, genesis,
			nil, ethash.NewFullFaker(), vm.Config{}, nil, nil)
		if err != nil {
			t.Fatal(err)
		}
		defer bc.Stop()
		if mode == "choice" {
			bc.forker = NewForkChoice(publicationNoTD{bc}, nil)
		}
		g := publicationBlock{block: bc.Genesis()}
		ids := map[common.Hash]int{g.block.Hash(): 0}
		idOf := func(h common.Hash) int {
			id, ok := ids[h]
			if !ok {
				t.Fatal("unrecognized block")
			}
			return id
		}
		// Every send synchronously hands over its payload before the writer
		// can start the next send. Buffered subscriptions would lose order.
		chain := make(chan ChainEvent)
		logs := make(chan []*types.Log)
		head := make(chan ChainHeadEvent)
		side := make(chan ChainSideEvent)
		removed := make(chan RemovedLogsEvent)
		defer bc.SubscribeChainEvent(chain).Unsubscribe()
		defer bc.SubscribeLogsEvent(logs).Unsubscribe()
		defer bc.SubscribeChainHeadEvent(head).Unsubscribe()
		defer bc.SubscribeChainSideEvent(side).Unsubscribe()
		defer bc.SubscribeRemovedLogsEvent(removed).Unsubscribe()
		type result struct {
			status WriteStatus
			err    error
		}
		run := func(b publicationBlock, public, emit bool, dropped, prior []publicationBlock) {
			block := b.block
			ids[block.Hash()] = b.id
			current := bc.CurrentBlock()
			old, parent := idOf(current.Hash()), idOf(block.ParentHash())
			st, err := bc.State()
			if err != nil {
				t.Fatal(err)
			}
			// Inputs use the fixture's independently known TD ordering. There
			// are no ties. Omitted calls have irrelevant, default observations.
			writeErr, choiceErr, reorgErr := "none", "none", "none"
			selected := false
			ptd := bc.GetTd(block.ParentHash(), block.NumberU64()-1)
			switch {
			case ptd == nil:
				writeErr = "some 1"
			case mode == "choice":
				choiceErr = "some 2"
			default:
				local := bc.GetTd(current.Hash(), current.Number.Uint64())
				cmp := new(big.Int).Add(ptd, block.Difficulty()).Cmp(local)
				if cmp == 0 {
					t.Fatal("ambiguous selection fixture")
				}
				selected = cmp > 0
				if selected && parent != old && !bc.HasBlock(block.ParentHash(), block.NumberU64()-1) {
					reorgErr = "some 3"
				}
			}
			open := mode != "closed"
			if !open {
				bc.stopWithoutSaving()
			}
			bc.futureBlocks.Add(block.Hash(), block)
			done := make(chan result)
			go func() {
				var status WriteStatus
				var err error
				if public {
					status, err = bc.WriteBlockAndSetHead(block, b.receipts, b.logs, st, emit)
				} else {
					bc.chainmu.MustLock()
					status, err = bc.writeBlockAndSetHead(block, b.receipts, b.logs, st, emit)
					bc.chainmu.Unlock()
				}
				done <- result{status, err}
			}()
			var messages []string
			var r result
		receive:
			for {
				select {
				case e := <-chain:
					if e.Hash != e.Block.Hash() {
						t.Fatal("incorrect chain event hash")
					}
					messages = append(messages, fmt.Sprintf(".chain %d %d %s",
						idOf(e.Block.Hash()), 100+idOf(e.Hash), publicationLogs(e.Logs, false)))
				case l := <-logs:
					messages = append(messages, ".logs "+publicationLogs(l, false))
				case e := <-head:
					messages = append(messages, fmt.Sprintf(".head %d", idOf(e.Block.Hash())))
				case e := <-side:
					messages = append(messages, fmt.Sprintf(".side %d", idOf(e.Block.Hash())))
				case e := <-removed:
					messages = append(messages, ".removed "+publicationLogs(e.Logs, true))
				case r = <-done:
					break receive
				}
			}
			if bc.chainmu.TryLock() != open {
				t.Fatal("unexpected lock result")
			}
			if open {
				bc.chainmu.Unlock()
			}
			written := bc.HasBlock(block.Hash(), block.NumberU64())
			if written != (open && ptd != nil) {
				t.Fatal("unexpected block persistence in fixture")
			}
			evicted := !bc.futureBlocks.Contains(block.Hash())
			bc.futureBlocks.Remove(block.Hash())
			final := 100 + idOf(bc.CurrentBlock().Hash())
			input := fmt.Sprintf("⟨%d, %d, %d, %d, %s, %t, %s, %s, %t, %s, %s, %s⟩",
				b.id, 100+b.id, 100+parent, 100+old, publicationLogs(b.logs, false), emit,
				writeErr, choiceErr, selected, reorgErr, publicationSegments(dropped), publicationSegments(prior))
			rows = append(rows, fmt.Sprintf("⟨%t, %t, %s, %d, %s, %d, %t, [%s]⟩",
				public, open, input, r.status, publicationError(r.err), final, evicted, strings.Join(messages, ", ")))
		}
		switch mode {
		case "closed", "choice":
			run(publicationChild(g, 1, 4, 1), true, true, nil, nil)
		case "parent", "reorg":
			p := publicationChild(g, 1, 4, 0)
			ids[p.block.Hash()] = p.id
			if mode == "reorg" {
				// Header-only ancestry, with TD but without a body.
				rawdb.WriteHeader(db, p.block.Header())
				rawdb.WriteTd(db, p.block.Hash(), 1, big.NewInt(5))
			}
			run(publicationChild(p, 2, 6, 1), true, true, nil, nil)
		case "direct":
			parent := g
			for i := 0; i < 8; i++ {
				b := publicationChild(parent, i+1, 4, (i&1)*3)
				run(b, i&4 == 0, i&2 != 0, nil, nil)
				parent = b
			}
		case "switch":
			a := publicationChild(g, 1, 4, 512)
			b := publicationChild(a, 2, 4, 1)
			c := publicationChild(b, 3, 4, 2)
			run(a, true, true, nil, nil)
			run(b, true, false, nil, nil)
			run(c, true, false, nil, nil)
			d := publicationChild(g, 4, 1, 513)
			e := publicationChild(d, 5, 1, 0)
			f := publicationChild(e, 6, 1, 2)
			run(d, true, true, nil, nil)
			run(e, true, false, nil, nil)
			run(f, false, false, nil, nil)
			run(publicationChild(f, 7, 15, 2), true, true, []publicationBlock{c, b, a}, []publicationBlock{f, e, d})
		case "sibling":
			a := publicationChild(g, 1, 1, 0)
			run(a, false, false, nil, nil)
			run(publicationChild(g, 2, 2, 0), false, false, []publicationBlock{a}, nil)
		}
	}
	for _, mode := range []string{"closed", "parent", "choice", "reorg", "direct", "switch", "sibling"} {
		exercise(mode)
	}
	out := fmt.Sprintf(`-- Generated by the compiled node overlay.
import Publication

namespace Ghost.Publication

def logSpan (start count : Nat) := (List.range count).map (start + ·)

structure Observation where
  publicCall : Bool
  acquired : Bool
  input : Input
  status : Nat
  error : Option Failure
  finalHead : Nat
  evicted : Bool
  sends : List Message

def observations : List Observation :=
  [%s]

end Ghost.Publication
`, strings.Join(rows, ",\n   "))
	if err := os.WriteFile(os.Getenv("GHOST_PUBLICATION_ROWS"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
