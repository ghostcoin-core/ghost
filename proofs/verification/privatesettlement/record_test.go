package ghostpriv_test

import (
	"encoding/binary"
	"encoding/json"
	"math/big"
	"os"
	"reflect"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

type privateAction struct {
	Payer, Recipient, Input, Output, Marker int
	Amount, Rest, Fee, Burn, Tip            uint64
	InitialGas, Cap, Premium, Seq           uint64
}

type privateStep struct {
	Label, Parent, Miner                                            int
	Height, Base, Limit, Gas, Nonce, Count, Start, Appends, Markers uint64
	Action                                                          privateAction
	Balances                                                        []string
	In, Out                                                         string
	Spent                                                           []int
	Entries                                                         []privatePosition
}

type privateRun struct {
	Keys                                  []string
	GenesisBase, GenesisGas, GenesisLimit uint64
	Steps                                 []privateStep
	Heads                                 [][]int
}

var privateKeys = []common.Address{addrA, addrB, addrC}
var privateMarks = []common.Hash{testMarker("deposit"), testMarker("old change"), testMarker("new change"), testMarker("second deposit")}

// Keys and markers are reported as one-based indices. A zero input denotes a
// deposit, and a zero output denotes a block without a transaction.
func privateBuild(t *testing.T, f *fixture, fork bool) ([]*types.Block, []privateAction) {
	n := 6
	if fork {
		n = 10
	}
	actions := make([]privateAction, n)
	first, second := testCoin("deposit", oneGhost), testCoin("second deposit", ghostAmount(1, 2))
	var change coin
	blocks, _ := f.generate(n, func(i int, b *core.BlockGen) {
		h := i + 1
		miner := 1
		if h >= 4 {
			miner = 2
		}
		if fork && h >= 5 {
			miner = 3
		}
		b.SetCoinbase(privateKeys[miner-1])
		switch {
		case h == 2 || h == 3:
			c := first
			if h == 3 {
				c = second
			}
			tx := f.commitTx(keyA, uint64(h-2), c)
			b.AddTx(tx)
			actions[i] = privateAction{Payer: 1, Output: h - 1, Amount: tx.Value().Uint64()}
		case !fork && (h == 5 || h == 6) || fork && h >= 8:
			fee, err := genWindowFee(t, b).Cover(b.BaseFee())
			if err != nil {
				t.Fatal(err)
			}
			input, marker, recipient, output := 1, 1, 2, 3
			src := first
			amount := u256(ghostAmount(3, 10))
			if fork {
				recipient, output, amount = 3, 5, u256(ghostAmount(1, 5))
			}
			if h == 6 || h == 9 {
				src, input, marker, recipient, output = change, output, 2, 1, output+1
				if fork {
					marker = 3
				}
				amount = new(uint256.Int).Sub(src.value, fee.Total)
			}
			if h == 10 {
				src, input, marker, recipient, output = second, 2, 4, 2, 7
				amount = new(uint256.Int).Sub(src.value, fee.Total)
			}
			if src.value.Cmp(new(uint256.Int).Add(amount, fee.Total)) < 0 || amount.IsZero() {
				t.Fatal("invalid test split")
			}
			rest := new(uint256.Int).Sub(src.value, amount)
			rest.Sub(rest, fee.Total)
			change = testCoin(privateNames[output], rest.ToBig())
			r := f.newReveal(genParentRoot(b), privateMarks[marker-1], change, privateKeys[recipient-1], amount, fee.Total)
			b.AddTx(revealTx(t, r))
			actions[i] = privateAction{
				Input: input, Marker: marker, Output: output,
				Recipient: recipient, Amount: r.Out.Uint64(), Rest: change.value.Uint64(),
				Fee: r.Fee.Uint64(), Burn: fee.Burn.Uint64(), Tip: fee.Tip.Uint64(),
			}
		}
	})
	return blocks, actions
}

var privateNames = []string{"", "deposit", "second deposit", "old change", "old zero", "new change", "new zero", "second zero"}

type privatePosition struct {
	Marker   int
	Position uint64
}

func privateLeaf(a privateAction) common.Hash {
	value := a.Rest
	if a.Payer != 0 {
		value = a.Amount
	}
	return testCoin(privateNames[a.Output], new(big.Int).SetUint64(value)).commitment()
}

func privateMarkerID(t *testing.T, m common.Hash) int {
	t.Helper()
	for i, k := range privateMarks {
		if k == m {
			return i + 1
		}
	}
	t.Fatal("unknown marker")
	return 0
}

func privateLog(t *testing.T, r *types.Receipt, a privateAction, height, start uint64) {
	t.Helper()
	if len(r.Logs) != 1 {
		t.Fatal("missing coin log")
	}
	log := r.Logs[0]
	if log.Address != ghosttree.TreeAccount(ghosttree.Coin) ||
		log.BlockNumber != height ||
		len(log.Data) < 40 ||
		binary.BigEndian.Uint64(log.Data[:8]) != start ||
		common.BytesToHash(log.Data[8:40]) != privateLeaf(a) {
		t.Fatal("wrong append in coin log")
	}
	if a.Payer != 0 {
		if len(log.Topics) != 1 ||
			log.Topics[0] != ghosttree.K(ghostpriv.TagCommitReceipt) ||
			len(log.Data) != 72+ghostpriv.NoteSize+ghostpriv.SaltSize ||
			new(big.Int).SetBytes(log.Data[40:72]).Cmp(new(big.Int).SetUint64(a.Amount)) != 0 {
			t.Fatal("wrong deposit log")
		}
	} else {
		if len(log.Topics) != 2 ||
			log.Topics[0] != ghosttree.K(ghostpriv.TagRevealReceipt) ||
			log.Topics[1] != privateMarks[a.Marker-1] ||
			len(log.Data) != 92+ghostpriv.NoteSize {
			t.Fatal("wrong spend log")
		}
		pos := len(log.Data) - 52
		if common.BytesToAddress(log.Data[pos:pos+20]) != privateKeys[a.Recipient-1] ||
			new(big.Int).SetBytes(log.Data[pos+20:]).Cmp(new(big.Int).SetUint64(a.Amount)) != 0 {
			t.Fatal("wrong beneficiary")
		}
	}
}

func privateRead(t *testing.T, signer types.Signer, bc *core.BlockChain, b *types.Block, label, parent int, a privateAction) privateStep {
	t.Helper()
	h := b.NumberU64()
	st, err := bc.StateAt(b.Root())
	if err != nil {
		t.Fatal(err)
	}
	fields, err := ghosttree.ReadHeaderFields(st, h)
	if err != nil {
		t.Fatal(err)
	}
	check := b.Header()
	fields.SetOn(check)
	if check.Hash() != b.Hash() {
		t.Fatal("stored tree fields differ")
	}
	lookup, err := ghosttree.ReadBlockLookup(st, h)
	if err != nil {
		t.Fatal(err)
	}
	in, out := totals(st)
	row := privateStep{
		Label: label, Parent: parent, Height: h,
		Base: b.BaseFee().Uint64(), Limit: b.GasLimit(), Gas: b.GasUsed(),
		Count: coinLeafCount(st), Start: lookup.CoinStart, Appends: uint64(len(lookup.CoinTags)),
		Markers: uint64(len(lookup.CoinMarkers)), In: in.String(), Out: out.String(),
		Spent: []int{}, Entries: []privatePosition{}, Nonce: st.GetNonce(addrA),
	}
	for i, k := range privateKeys {
		if k == b.Coinbase() {
			row.Miner = i + 1
		}
		if i != 0 && st.GetNonce(k) != 0 {
			t.Fatal("other account nonce changed")
		}
		row.Balances = append(row.Balances, st.GetBalance(k).ToBig().String())
	}
	if row.Miner == 0 {
		t.Fatal("miner outside fixture")
	}
	for i, m := range privateMarks {
		if ghosttree.IsSpent(st, ghosttree.Coin, m) {
			row.Spent = append(row.Spent, i+1)
		}
	}
	count := ghosttree.CoinMarkerSetCount(st)
	if count != uint64(len(row.Spent))+1 {
		t.Fatal("wrong marker count", count, row.Spent)
	}
	for i := uint64(1); i < count; i++ {
		m, _, _, pos, err := ghosttree.CoinMarkerSetLeaf(st, i)
		if err != nil {
			t.Fatal(err)
		}
		row.Entries = append(row.Entries, privatePosition{privateMarkerID(t, m), pos})
	}
	rs := bc.GetReceiptsByHash(b.Hash())
	txs := b.Transactions()
	if len(rs) != len(txs) || len(rs) > 1 || (len(txs) == 0) != (a.Output == 0) {
		t.Fatal("unexpected receipt count")
	}
	if len(txs) > 0 {
		tx, r := txs[0], rs[0]
		if r.Status != types.ReceiptStatusSuccessful ||
			r.GasUsed != row.Gas ||
			r.CumulativeGasUsed != row.Gas ||
			r.TxHash != tx.Hash() ||
			r.Type != tx.Type() {
			t.Fatal("invalid receipt")
		}
		privateLog(t, r, a, h, row.Start)
		if len(lookup.CoinTags) != 1 {
			t.Fatal("missing coin tag")
		}
		tag, ok, err := ghosttree.LookupEntry(st, ghosttree.Coin, row.Start)
		if err != nil || !ok || tag != lookup.CoinTags[0] {
			t.Fatal("lookup readback", err)
		}
		if a.Payer != 0 {
			sender, err := types.Sender(signer, tx)
			if err != nil || sender != privateKeys[a.Payer-1] {
				t.Fatal("unexpected payer", err)
			}
			c, err := ghostpriv.ParseCommit(tx.Data(), tx.Value())
			if err != nil || c.Commitment() != privateLeaf(a) || c.Tag != tag {
				t.Fatal("wrong commitment", err)
			}
			a.InitialGas = tx.Gas()
			a.Cap = tx.GasFeeCap().Uint64()
			a.Premium = tx.GasTipCap().Uint64()
			a.Seq = tx.Nonce()
			if tx.Value().Uint64() != a.Amount || tx.To() == nil || *tx.To() != ghost.CommitEntryAddress {
				t.Fatal("deposit changed")
			}
			a.Fee = new(big.Int).Mul(r.EffectiveGasPrice, new(big.Int).SetUint64(row.Gas)).Uint64()
			a.Burn = row.Base * row.Gas
			a.Tip = a.Fee - a.Burn
		} else {
			p, err := ghostpriv.DecodeReveal(tx.GhostRevealEnvelope())
			if err != nil {
				t.Fatal(err)
			}
			if p.Remainder != privateLeaf(a) ||
				p.RemainderTag != tag ||
				p.Marker != privateMarks[a.Marker-1] ||
				p.Recipient != privateKeys[a.Recipient-1] ||
				p.Fee.Uint64() != a.Fee ||
				p.Out.Uint64() != a.Amount ||
				p.Gas() != row.Gas ||
				p.Root != *bc.GetHeaderByHash(b.ParentHash()).CoinTreeRoot {
				t.Fatal("reveal changed")
			}
			if len(lookup.CoinMarkers) != 1 || lookup.CoinMarkers[0] != p.Marker {
				t.Fatal("wrong marker in history")
			}
		}
	}
	row.Action = a
	return row
}

func privateOpen(t *testing.T, f *fixture, dir, backend string) (*core.BlockChain, ethdb.Database) {
	t.Helper()
	var db ethdb.Database
	var err error
	if backend == "pebble" {
		db, err = rawdb.NewPebbleDBDatabase(dir, 16, 16, "", false, false)
	} else {
		db, err = rawdb.NewLevelDBDatabase(dir, 16, 16, "", false)
	}
	if err != nil {
		t.Fatal(err)
	}
	cache := &core.CacheConfig{
		StateScheme: rawdb.HashScheme, TrieDirtyDisabled: true, TrieCleanLimit: 1,
		TrieDirtyLimit: 2, TrieCleanNoPrefetch: true,
	}
	bc, err := core.NewBlockChain(db, cache, f.gspec, nil, f.engine, vm.Config{}, nil, nil)
	if err != nil {
		db.Close()
		t.Fatal(err)
	}
	return bc, db
}

func privateImport(t *testing.T, f *fixture, backend string, blocks []*types.Block, actions []privateAction) privateRun {
	t.Helper()
	run := privateRun{
		GenesisBase:  f.genesis.BaseFee().Uint64(),
		GenesisGas:   f.genesis.GasUsed(),
		GenesisLimit: f.genesis.GasLimit(),
	}
	for _, key := range privateKeys {
		run.Keys = append(run.Keys, key.Big().String())
	}
	dir := t.TempDir()
	labels := map[common.Hash]int{f.genesis.Hash(): 0}
	for i, b := range blocks {
		labels[b.Hash()] = i + 1
	}
	bc, db := privateOpen(t, f, dir, backend)
	closeDB := func() {
		if bc == nil {
			return
		}
		bc.Stop()
		bc = nil
		if err := db.Close(); err != nil {
			t.Fatal(err)
		}
	}
	defer closeDB()
	for start, end := 0, 1; start < len(blocks); {
		// Import the three-block alternative in one batch to observe the head
		// only after it has strictly more work than the old two-block suffix.
		if start == 6 {
			end = 9
		}
		f.insert(bc, blocks[start:end])
		closeDB()
		bc, db = privateOpen(t, f, dir, backend)
		head := bc.CurrentBlock()
		idx := ghosttree.DBRootIndex{DB: db}
		height, hash, err := idx.RootIndexHead()
		if err != nil || height != head.Number.Uint64() || hash != head.Hash() || hash != blocks[end-1].Hash() {
			t.Fatal("unexpected canonical head", end, err)
		}
		path := []int{}
		var leaves []common.Hash
		roots := map[common.Hash]uint64{}
		for h := uint64(0); h <= height; h++ {
			b := bc.GetBlockByNumber(h)
			if b == nil {
				t.Fatal("canonical block missing")
			}
			label, ok := labels[b.Hash()]
			if !ok || bc.GetCanonicalHash(h) != b.Hash() {
				t.Fatal("inconsistent canonical block")
			}
			path = append(path, label)
			root := *b.Header().CoinTreeRoot
			if _, ok := roots[root]; !ok {
				roots[root] = h
			}
			if h == 0 {
				continue
			}
			a := actions[label-1]
			if a.Output != 0 {
				leaves = append(leaves, privateLeaf(a))
			}
			if len(leaves) > 0 && ghosttree.RootFromPageRoots(ghosttree.Coin, []common.Hash{ghosttree.PageRoot(ghosttree.Coin, leaves)}) != root {
				t.Fatal("coin root mismatch", label)
			}
			parent, ok := labels[b.ParentHash()]
			if !ok || parent != path[len(path)-2] {
				t.Fatal("parent absent from canonical path")
			}
			row := privateRead(t, f.signer, bc, b, label, parent, a)
			if label <= len(run.Steps) {
				if !reflect.DeepEqual(row, run.Steps[label-1]) {
					t.Fatal("prefix changed on reopen")
				}
			} else {
				if label != len(run.Steps)+1 {
					t.Fatal("unrecorded prefix")
				}
				run.Steps = append(run.Steps, row)
			}
		}
		for _, b := range blocks[:end] {
			root := *b.Header().CoinTreeRoot
			h, exists, err := idx.RootFirstHeight(ghosttree.Coin, root)
			want, present := roots[root]
			if err != nil || exists != present || exists && h != want {
				t.Fatalf("wrong root index %d %d %v %d %v %v", end, h, exists, want, present, err)
			}
		}
		run.Heads = append(run.Heads, path)
		start, end = end, end+1
	}
	return run
}

func TestPrivateSettlementRows(t *testing.T) {
	useStub(t)
	f := newFixture(t, ghost.InternalNetGasLimit, nil)
	f.gspec = ghost.TestNetGenesis()
	f.engine.params = ghost.TestNetParams()
	f.genesis = core.GenesisToBlock(f.gspec, nil)
	f.chainID = f.gspec.Config.GetChainID().Uint64()
	f.signer = types.NewGhostAccountSigner(types.LatestSigner(f.gspec.Config), f.genesis.Hash())
	if f.allocTotal().Sign() != 0 || f.genesis.Hash() != ghost.TestNetGenesisHash {
		t.Fatal("wrong starting state")
	}
	old, oa := privateBuild(t, f, false)
	alt, aa := privateBuild(t, f, true)
	if alt[3].Hash() != old[3].Hash() {
		t.Fatal("different fork point")
	}
	blocks, actions := append(old, alt[4:]...), append(oa, aa[4:]...)
	run := privateImport(t, f, "pebble", blocks, actions)
	if !reflect.DeepEqual(run, privateImport(t, f, "level", blocks, actions)) {
		t.Fatal("backend disagreement")
	}
	out, err := json.Marshal(run)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(os.Getenv("GHOST_PRIVATE_ROWS"), out, 0600); err != nil {
		t.Fatal(err)
	}
}
