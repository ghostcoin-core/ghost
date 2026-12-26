// Test-only comparison for ordinary account messages. Header acceptance is
// supplied. Assembly, finalization and the state and receipt checks run in
// the pinned node. There is no seal generation or network activity.
package core

import (
	"encoding/json"
	"math/big"
	"os"
	"testing"

	"github.com/cloudflare/circl/sign/mldsa/mldsa44"
	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/consensus/ghostrules"
	"github.com/ethereum/go-ethereum/consensus/randomx"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/trie"
)

type settlementEngine struct{ consensus.Engine }

func (e settlementEngine) VerifyHeaders(_ consensus.ChainHeaderReader, headers []*types.Header, _ []bool) (chan<- struct{}, <-chan error) {
	out := make(chan error, len(headers))
	for range headers {
		out <- nil
	}
	return make(chan struct{}), out
}

type settlementMove struct {
	From, To         int
	Value            int64
	Limit, Tip, Room uint64
}

type settlementStep struct {
	Miner int
	Moves []settlementMove
}

type settlementEvidence struct {
	Label, Parent, Prior, Head                                              int
	Height, Difficulty, ParentWork, PriorWork, StoredWork, Base, Limit, Gas uint64
	Step                                                                    settlementStep
	Charges                                                                 []uint64
	Heads                                                                   []int
	Balances, HeadBalances                                                  []string
}

type settlementRun struct {
	Keys    []string
	Genesis string
	Events  []settlementEvidence
}

func settlementOpen(t *testing.T, dir, backend string, engine settlementEngine) (*BlockChain, ethdb.Database) {
	t.Helper()
	var db ethdb.Database
	var err error
	switch backend {
	case "pebble":
		db, err = rawdb.NewPebbleDBDatabase(dir, 16, 16, "", false, false)
	case "level":
		db, err = rawdb.NewLevelDBDatabase(dir, 16, 16, "", false)
	default:
		t.Fatal("unknown database")
	}
	if err != nil {
		t.Fatal(err)
	}
	cache := &CacheConfig{StateScheme: rawdb.HashScheme, TrieDirtyDisabled: true, TrieCleanLimit: 1, TrieDirtyLimit: 2, TrieCleanNoPrefetch: true}
	bc, err := NewBlockChain(db, cache, ghost.TestNetGenesis(), nil, engine, vm.Config{}, nil, nil)
	if err != nil {
		db.Close()
		t.Fatal(err)
	}
	return bc, db
}

func settlementRead(t *testing.T, bc *BlockChain, b *types.Block, keys []common.Address) []string {
	t.Helper()
	state, err := bc.StateAt(b.Root())
	if err != nil {
		t.Fatal(err)
	}
	fields, err := ghosttree.ReadHeaderFields(state, b.NumberU64())
	if err != nil {
		t.Fatal(err)
	}
	checked := b.Header()
	fields.SetOn(checked)
	if checked.Hash() != b.Hash() {
		t.Fatal("tree fields changed on reopen")
	}
	var result []string
	for _, a := range keys {
		result = append(result, state.GetBalance(a).Dec())
	}
	if err := state.Error(); err != nil {
		t.Fatal(err)
	}
	return result
}

func settlementRows(t *testing.T, backend string, engine settlementEngine) settlementRun {
	t.Helper()
	signing := []*mldsa44.PrivateKey{ghostBlockKey(41), ghostBlockKey(42)}
	var keys []common.Address
	for _, k := range signing {
		pk := k.Public().(*mldsa44.PublicKey).Bytes()
		keys = append(keys, types.GhostAccountAddressOf(types.GhostSchemeMLDSA44, pk))
	}
	keys = append(keys, common.HexToAddress("0xbb"), common.HexToAddress("0xcc"))
	// The first block funds the sender. Both alternatives descend from that
	// same block. The last block on the slower fork overtakes the old head.
	old := []settlementStep{
		{0, nil},
		{1, []settlementMove{{0, 1, 400000000000000000, 150000, 2, 15}, {0, 0, 123, 160000, 7, 3}}},
		{0, []settlementMove{{1, 2, 2247, 120000, 1, 5}, {0, 1, 780, 190000, 0, 0}, {1, 0, 27, 120000, 3, 3}}},
		{2, []settlementMove{{1, 2, 0, 180000, 5, 5}}},
	}
	next := []settlementStep{
		old[0],
		{2, []settlementMove{{0, 1, 300000000000000000, 125000, 4, 2}}},
		{1, []settlementMove{{1, 1, 300, 150000, 3, 1}, {1, 0, 17, 120000, 5, 8}}},
		{0, nil},
		{1, []settlementMove{{0, 2, 809, 160000, 1, 0}, {1, 0, 907, 150000, 4, 4}}},
	}

	build := func(plan []settlementStep, slower bool) []*types.Block {
		genesis := ghost.TestNetGenesis()
		nonces := make([]uint64, len(signing))
		mem, blocks, _ := GenerateChainWithGenesis(genesis, engine, len(plan), func(i int, b *BlockGen) {
			step := plan[i]
			extra := int64(20)
			if slower && i > 0 {
				extra += 30
			}
			b.OffsetTime(extra)
			b.SetCoinbase(keys[step.Miner])
			signer := types.NewGhostAccountSigner(types.LatestSigner(genesis.Config), b.PrevBlock(-1).Hash())
			for _, row := range step.Moves {
				data := &types.GhostAccountTx{ChainID: genesis.Config.GetChainID(), Nonce: nonces[row.From],
					GasTipCap: new(big.Int).SetUint64(row.Tip),
					GasFeeCap: new(big.Int).Add(b.BaseFee(), new(big.Int).SetUint64(row.Room)),
					Gas:       row.Limit, To: &keys[row.To], Value: big.NewInt(row.Value)}
				tx, err := types.SignGhostAccountTx(signer, signing[row.From], data)
				if err != nil {
					t.Fatal(err)
				}
				b.AddTx(tx)
				nonces[row.From]++
			}
		})
		if err := mem.Close(); err != nil {
			t.Fatal(err)
		}
		return blocks
	}
	a, b := build(old, false), build(next, true)
	if a[0].Hash() != b[0].Hash() {
		t.Fatal("different anchors")
	}
	blocks := append(a, b[1:]...)
	plan := append(old, next[1:]...)
	dir := t.TempDir()
	var out settlementRun
	for _, a := range keys {
		out.Keys = append(out.Keys, a.Big().String())
	}
	labels := map[common.Hash]int{blocks[0].ParentHash(): 0}
	out.Genesis = blocks[0].ParentHash().Hex()
	label := func(hash common.Hash) int {
		v, ok := labels[hash]
		if !ok {
			t.Fatal("unknown block")
		}
		return v
	}
	word := func(n *big.Int) uint64 {
		if n == nil || !n.IsUint64() {
			t.Fatal("missing or wide fixture value")
		}
		return n.Uint64()
	}
	for i, blk := range blocks {
		bc, db := settlementOpen(t, dir, backend, engine)
		if _, already := labels[blk.Hash()]; already {
			t.Fatal("duplicate block")
		}
		labels[blk.Hash()] = i + 1
		prior := bc.CurrentBlock()
		num := blk.NumberU64()
		event := settlementEvidence{
			Label: i + 1, Parent: label(blk.ParentHash()), Prior: label(prior.Hash()), Height: num,
			Difficulty: word(blk.Difficulty()), ParentWork: word(bc.GetTd(blk.ParentHash(), num-1)),
			PriorWork: word(bc.GetTd(prior.Hash(), word(prior.Number))),
			Base:      word(blk.BaseFee()), Limit: blk.GasLimit(), Gas: blk.GasUsed(), Step: plan[i],
		}
		if n, err := bc.InsertChain(types.Blocks{blk}); err != nil {
			t.Fatalf("insertion %d at index %d: %v", i, n, err)
		}
		expected := bc.CurrentBlock().Hash()
		bc.Stop()
		if err := db.Close(); err != nil {
			t.Fatal(err)
		}
		bc, db = settlementOpen(t, dir, backend, engine)
		stored := bc.GetBlockByHash(blk.Hash())
		if stored == nil || stored.Hash() != blk.Hash() || stored.NumberU64() != num || stored.ParentHash() != blk.ParentHash() {
			t.Fatal("block or number index missing")
		}
		txs := stored.Transactions()
		if len(txs) != len(plan[i].Moves) || types.DeriveSha(txs, trie.NewStackTrie(nil)) != stored.TxHash() {
			t.Fatal("transaction sequence changed")
		}
		for j, tx := range txs {
			if tx.Hash() != blk.Transactions()[j].Hash() {
				t.Fatal("stored transaction changed")
			}
		}
		receipts := bc.GetReceiptsByHash(stored.Hash())
		if len(receipts) != len(txs) || types.DeriveSha(receipts, trie.NewStackTrie(nil)) != stored.ReceiptHash() ||
			types.CreateBloom(receipts) != stored.Bloom() {
			t.Fatal("receipt commitment changed")
		}
		for j, r := range receipts {
			if r.TxHash != txs[j].Hash() || r.Status != types.ReceiptStatusSuccessful ||
				r.Type != types.GhostAccountTxType || len(r.Logs) != 0 {
				t.Fatal("unexpected receipt")
			}
			event.Charges = append(event.Charges, r.CumulativeGasUsed)
		}
		event.StoredWork = word(bc.GetTd(stored.Hash(), num))
		head := bc.GetBlockByNumber(word(bc.CurrentBlock().Number))
		if head == nil || head.Hash() != expected {
			t.Fatal("selected head changed")
		}
		event.Head = label(head.Hash())
		// Check the entire canonical number mapping after every restart,
		// including the intermediate blocks reinstated by reorganization.
		for current := head; current.NumberU64() > 0; {
			index := current.NumberU64()
			parent := bc.GetBlockByNumber(index - 1)
			if parent == nil || current.ParentHash() != parent.Hash() {
				t.Fatalf("missing canonical parent at %d", index-1)
			}
			event.Heads = append(event.Heads, label(current.Hash()))
			current = parent
		}
		event.Balances = settlementRead(t, bc, stored, keys)
		event.HeadBalances = settlementRead(t, bc, head, keys)
		out.Events = append(out.Events, event)
		bc.Stop()
		if err := db.Close(); err != nil {
			t.Fatal(err)
		}
	}
	return out
}

func TestSettlementRows(t *testing.T) {
	rx, err := randomx.New(randomx.Config{Params: ghostrules.Launch30s()})
	if err != nil {
		t.Fatal(err)
	}
	defer rx.Close()
	var previous string
	for _, backend := range []string{"pebble", "level"} {
		rows := settlementRows(t, backend, settlementEngine{rx})
		data, err := json.Marshal(rows)
		if err != nil {
			t.Fatal(err)
		}
		if previous != "" && string(data) != previous {
			t.Fatal("different reopened traces")
		}
		previous = string(data)
	}
	if err := os.WriteFile(os.Getenv("SETTLEMENT_ROWS"), []byte(previous), 0600); err != nil {
		t.Fatal(err)
	}
}
