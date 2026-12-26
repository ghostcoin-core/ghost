package ghostpriv_test

import (
	"bytes"
	"encoding/json"
	"math/big"
	"os"
	"reflect"
	"slices"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

// The account labels and disk backends come from the private settlement test.
// File labels are supplied by this fixture. A data commitment carries no file.
type mixedItem struct {
	Verifier                   int
	Coin                       privateAction
	File                       int
	Purpose                    byte
	Gas, Cumulative, Reference uint64
}

type mixedRow struct {
	Label, Parent, Miner            int
	Height, Base, Limit, Gas, Nonce uint64
	Incoming, Outgoing              string
	Balances                        []string
	Items                           []mixedItem
	CoinCount, DataCount            uint64
	CoinPositions                   []uint64
	CoinMarks, DataMarks            []int
}

type mixedRun struct {
	Genesis                               string
	Keys                                  []string
	GenesisBase, GenesisLimit, GenesisGas uint64
	Steps                                 []mixedRow
	Paths                                 [][]int
}

var files = []string{"", "first", "second", "third", "fourth"}

func mixedMarker(id int) common.Hash { return testDataMarker(files[id]) }

func mixedVerifier(purpose byte) common.Address {
	if purpose == ghostpriv.PurposeReveal {
		return addrB
	}
	return common.Address{}
}

func mixedBranch(t *testing.T, f *fixture, longer bool) ([]*types.Block, [][]mixedItem) {
	t.Helper()
	size := 8
	if longer {
		size = 16
	}
	plan := make([][]mixedItem, size)
	first := testCoin(privateNames[1], oneGhost)
	second := testCoin(privateNames[2], ghostAmount(1, 2))
	var change coin
	var nonce uint64
	blocks, _ := f.generate(size, func(i int, b *core.BlockGen) {
		h := i + 1
		miner := addrA
		if h >= 3 {
			miner = addrB
		}
		if longer && h >= 5 {
			miner = addrC
		}
		b.SetCoinbase(miner)
		add := func(tx *types.Transaction, item mixedItem) {
			b.AddTx(tx)
			plan[i] = append(plan[i], item)
		}
		fund := func(id int, c coin) {
			add(f.commitTx(keyA, nonce, c), mixedItem{Coin: privateAction{Payer: 1, Output: id, Amount: c.value.Uint64()}})
			nonce++
		}
		store := func(id int) {
			add(f.dataCommitTx(keyA, nonce, testDataFile(files[id]), reserve()),
				mixedItem{File: id, Coin: privateAction{Payer: 1, Amount: reserve().Uint64()}})
			nonce++
		}
		fee := func(gas uint64) ghostpriv.Fee {
			v, err := genWindowFeeGas(t, b, gas).CoverGas(b.BaseFee(), gas)
			if err != nil {
				t.Fatal(err)
			}
			return v
		}
		use := func(id int, purpose byte) {
			v := fee(ghostpriv.GasData)
			r := f.newDataReveal(genParentDataRoot(b), mixedMarker(id), purpose, mixedVerifier(purpose), v.Total)
			add(dataRevealTx(t, r), mixedItem{File: id, Purpose: purpose, Coin: privateAction{
				Fee: v.Total.Uint64(), Tip: v.Tip.Uint64(), Burn: v.Burn.Uint64(),
			}})
		}
		spend := func(src coin, input, marker, output, to int, amount *big.Int) {
			v := fee(ghostpriv.GasPriv)
			out := new(uint256.Int).Sub(src.value, v.Total)
			if amount != nil {
				out = u256(amount)
			}
			rest := new(uint256.Int).Sub(src.value, out)
			if rest.Lt(v.Total) {
				t.Fatal("test withdrawal exceeds input")
			}
			rest.Sub(rest, v.Total)
			change = testCoin(privateNames[output], rest.ToBig())
			r := f.newReveal(genParentRoot(b), privateMarks[marker-1], change, privateKeys[to-1], out, v.Total)
			add(revealTx(t, r), mixedItem{Coin: privateAction{
				Input: input, Marker: marker, Output: output, Recipient: to, Amount: out.Uint64(),
				Rest: rest.Uint64(), Fee: v.Total.Uint64(), Tip: v.Tip.Uint64(), Burn: v.Burn.Uint64(),
			}})
		}
		switch h {
		case 2:
			fund(1, first)
			store(1)
			store(2)
		case 3:
			store(3)
			fund(2, second)
		case 4:
			use(1, ghostpriv.PurposeReveal)
		case 5:
			if !longer {
				spend(first, 1, 1, 3, 2, ghostAmount(3, 10))
				store(4)
			}
		case 6:
			if !longer {
				use(3, ghostpriv.PurposeRevoke)
			}
		case 8:
			if !longer {
				spend(change, 3, 2, 4, 1, nil)
			}
		case 10:
			use(3, ghostpriv.PurposeReveal)
		case 11:
			spend(first, 1, 1, 5, 1, ghostAmount(1, 5))
			store(4)
		case 12:
			use(2, ghostpriv.PurposeRevoke)
		case 13:
			spend(change, 5, 4, 6, 3, nil)
		case 14:
			spend(second, 2, 3, 7, 2, nil)
		case 16:
			use(4, ghostpriv.PurposeReveal)
		}
	})
	return blocks, plan
}

// Re-read every receipt in transaction order, including blocks with both trees.
// Receipt gas is charged gas. The observed deposit is modeled with no refunds.
func mixedRead(t *testing.T, f *fixture, bc *core.BlockChain, b *types.Block, label, parent int, plan []mixedItem) mixedRow {
	t.Helper()
	st, err := bc.StateAt(b.Root())
	if err != nil {
		t.Fatal(err)
	}
	h := b.NumberU64()
	if !b.BaseFee().IsUint64() {
		t.Fatal("unexpected test base fee width")
	}
	fields, err := ghosttree.ReadHeaderFields(st, h)
	if err != nil {
		t.Fatal(err)
	}
	header := b.Header()
	fields.SetOn(header)
	if header.Hash() != b.Hash() {
		t.Fatal("tree field mismatch")
	}
	lookup, err := ghosttree.ReadBlockLookup(st, h)
	if err != nil {
		t.Fatal(err)
	}
	in, out := totals(st)
	v := mixedRow{
		Label: label, Parent: parent, Height: h,
		Base: b.BaseFee().Uint64(), Limit: b.GasLimit(), Gas: b.GasUsed(), Nonce: st.GetNonce(addrA),
		Incoming: in.String(), Outgoing: out.String(),
		CoinCount: coinLeafCount(st), DataCount: dataLeafCount(st),
		CoinPositions: []uint64{}, CoinMarks: []int{}, DataMarks: []int{}, Items: []mixedItem{},
	}
	for i, k := range privateKeys {
		if k == b.Coinbase() {
			v.Miner = i + 1
		}
		if i != 0 && st.GetNonce(k) != 0 {
			t.Fatal("unexpected beneficiary nonce")
		}
		v.Balances = append(v.Balances, st.GetBalance(k).ToBig().String())
	}
	// Read the append order from the stored sets, independently of the
	// fixture labels. The two test paths spend them in different orders.
	for i, count := uint64(1), ghosttree.CoinMarkerSetCount(st); i < count; i++ {
		m, _, _, pos, err := ghosttree.CoinMarkerSetLeaf(st, i)
		if err != nil || !ghosttree.IsSpent(st, ghosttree.Coin, m) {
			t.Fatal("stored coin spend missing", err)
		}
		v.CoinMarks = append(v.CoinMarks, privateMarkerID(t, m))
		v.CoinPositions = append(v.CoinPositions, pos)
	}
	for i, count := uint64(1), ghosttree.MarkerSetCount(st); i < count; i++ {
		m, _, _, err := ghosttree.MarkerSetLeaf(st, i)
		if err != nil || !ghosttree.IsSpent(st, ghosttree.Data, m) {
			t.Fatal("stored data spend missing", err)
		}
		id := 0
		for j := 1; j < len(files); j++ {
			if m == mixedMarker(j) {
				id = j
				break
			}
		}
		if id == 0 {
			t.Fatal("unknown data marker")
		}
		v.DataMarks = append(v.DataMarks, id)
	}
	for i, m := range privateMarks {
		if ghosttree.IsSpent(st, ghosttree.Coin, m) != slices.Contains(v.CoinMarks, i+1) {
			t.Fatal("coin spend index mismatch")
		}
	}
	for i := 1; i < len(files); i++ {
		if ghosttree.IsSpent(st, ghosttree.Data, mixedMarker(i)) != slices.Contains(v.DataMarks, i) {
			t.Fatal("data spend index mismatch")
		}
	}
	rs := bc.GetReceiptsByHash(b.Hash())
	txs := b.Transactions()
	if len(rs) != len(txs) || len(txs) != len(plan) {
		t.Fatal("wrong transaction count")
	}
	var cumulative uint64
	var coinMarks, dataMarks []common.Hash
	coinPos, dataPos := lookup.CoinStart, lookup.DataStart
	for i, item := range plan {
		r, tx := rs[i], txs[i]
		cumulative += r.GasUsed
		if r.Type != tx.Type() || r.Status != types.ReceiptStatusSuccessful || r.TxHash != tx.Hash() ||
			r.CumulativeGasUsed != cumulative || r.TransactionIndex != uint(i) || len(r.Logs) != 1 {
			t.Fatal("unexpected transaction receipt", h, i)
		}
		item.Gas, item.Cumulative = r.GasUsed, r.CumulativeGasUsed
		a := &item.Coin
		if a.Payer != 0 {
			sender, err := types.Sender(f.signer, tx)
			if err != nil || sender != addrA || !tx.GasFeeCap().IsUint64() || !tx.GasTipCap().IsUint64() ||
				!tx.Value().IsUint64() || tx.Value().Uint64() != a.Amount || tx.To() == nil {
				t.Fatal("unexpected deposit", err)
			}
			a.Seq, a.InitialGas = tx.Nonce(), tx.Gas()
			a.Cap, a.Premium = tx.GasFeeCap().Uint64(), tx.GasTipCap().Uint64()
			paid := new(big.Int).Mul(r.EffectiveGasPrice, new(big.Int).SetUint64(item.Gas))
			if !paid.IsUint64() {
				t.Fatal("unexpected deposit fee width")
			}
			a.Fee = paid.Uint64()
			a.Burn = v.Base * item.Gas
			a.Tip = a.Fee - a.Burn
		} else {
			start := ghostpriv.WindowStart(h)
			item.Reference = bc.GetBlockByNumber(start).BaseFee().Uint64()
		}
		switch {
		case item.File == 0:
			privateLog(t, r, *a, h, coinPos)
			tag, ok, err := ghosttree.LookupEntry(st, ghosttree.Coin, coinPos)
			if err != nil || !ok {
				t.Fatal("coin tag missing")
			}
			if a.Payer != 0 {
				c, err := ghostpriv.ParseCommit(tx.Data(), tx.Value())
				if err != nil || *tx.To() != ghost.CommitEntryAddress || c.Commitment() != privateLeaf(*a) || c.Tag != tag {
					t.Fatal("coin deposit mismatch", err)
				}
			} else {
				p, err := ghostpriv.DecodeReveal(tx.GhostRevealEnvelope())
				if err != nil || p.Marker != privateMarks[a.Marker-1] || p.Remainder != privateLeaf(*a) || p.RemainderTag != tag ||
					!p.Fee.IsUint64() || p.Fee.Uint64() != a.Fee || !p.Out.IsUint64() || p.Out.Uint64() != a.Amount || p.Recipient != privateKeys[a.Recipient-1] {
					t.Fatal("coin payment mismatch", err)
				}
				coinMarks = append(coinMarks, p.Marker)
			}
			coinPos++
		case item.Purpose == 0:
			file := testDataFile(files[item.File])
			c, err := ghostpriv.ParseDataCommit(tx.Data(), tx.Value())
			if err != nil || *tx.To() != ghost.DataCommitEntryAddress || c.Commitment() != file.commitment() {
				t.Fatal("data commitment mismatch", err)
			}
			tag, ok, err := ghosttree.LookupEntry(st, ghosttree.Data, dataPos)
			if err != nil || !ok || c.Tag != tag {
				t.Fatal("data tag mismatch", err)
			}
			log := r.Logs[0]
			if log.Address != ghosttree.TreeAccount(ghosttree.Data) || len(log.Topics) != 1 ||
				log.Topics[0] != ghosttree.K(ghostpriv.TagDataCommitReceipt) ||
				!bytes.Equal(log.Data, zeroSaltDataCommitLog(0, uint32(dataPos), file)) {
				t.Fatal("data log mismatch")
			}
			dataPos++
		default:
			p, err := ghostpriv.DecodeDataReveal(tx.GhostDataRevealEnvelope())
			if err != nil || !p.Fee.IsUint64() || p.Fee.Uint64() != a.Fee || p.Marker != mixedMarker(item.File) ||
				p.Purpose != ghostpriv.PurposeField(item.Purpose) || p.Verifier != mixedVerifier(item.Purpose) ||
				!p.Out.IsZero() {
				t.Fatal("data use mismatch", err)
			}
			checkDataReceipt(t, r, tx, p.Marker, item.Purpose, p.Verifier)
			dataMarks = append(dataMarks, p.Marker)
			if p.Verifier == addrB {
				item.Verifier = 2
			} else if p.Verifier != (common.Address{}) {
				t.Fatal("unexpected verifier")
			}
		}
		v.Items = append(v.Items, item)
	}
	if !slices.Equal(lookup.CoinMarkers, coinMarks) || !slices.Equal(lookup.DataMarkers, dataMarks) ||
		lookup.CoinStart+uint64(len(lookup.CoinTags)) != coinPos || lookup.DataStart+uint64(len(lookup.DataTags)) != dataPos {
		t.Fatal("block lookup differs from receipts")
	}
	if cumulative != b.GasUsed() || coinPos != v.CoinCount || dataPos != v.DataCount {
		t.Fatal("end of block differs from receipt prefix")
	}
	return v
}

func mixedDatabase(t *testing.T, f *fixture, backend string, blocks []*types.Block, rows [][]mixedItem) mixedRun {
	t.Helper()
	run := mixedRun{
		Genesis:      f.genesis.Hash().Hex(),
		GenesisBase:  f.genesis.BaseFee().Uint64(),
		GenesisLimit: f.genesis.GasLimit(),
		GenesisGas:   f.genesis.GasUsed(),
	}
	for _, k := range privateKeys {
		run.Keys = append(run.Keys, k.Big().String())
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
		if start == 8 {
			end = 13
		}
		f.insert(bc, blocks[start:end])
		closeDB()
		bc, db = privateOpen(t, f, dir, backend)
		head := bc.CurrentBlock()
		idx := ghosttree.DBRootIndex{DB: db}
		height, hash, err := idx.RootIndexHead()
		if err != nil || height != head.Number.Uint64() || hash != head.Hash() || hash != blocks[end-1].Hash() {
			t.Fatal("wrong head after reopen", end, err)
		}
		path := []int{0}
		leaves := map[ghosttree.Kind][]common.Hash{ghosttree.Coin: nil, ghosttree.Data: nil}
		roots := map[ghosttree.Kind]map[common.Hash]uint64{ghosttree.Data: {}, ghosttree.Coin: {}}
		for h := uint64(0); h <= height; h++ {
			b := bc.GetBlockByNumber(h)
			if b == nil {
				t.Fatal("missing block")
			}
			for kind, first := range roots {
				root := *ghosttree.HeaderRoot(b.Header(), kind)
				if _, ok := first[root]; !ok {
					first[root] = h
				}
			}
			if h == 0 {
				continue
			}
			label, ok := labels[b.Hash()]
			parent, linked := labels[b.ParentHash()]
			if !ok || !linked || parent != path[len(path)-1] || bc.GetCanonicalHash(h) != b.Hash() {
				t.Fatal("wrong canonical path")
			}
			path = append(path, label)
			for _, a := range rows[label-1] {
				if a.File == 0 {
					leaves[ghosttree.Coin] = append(leaves[ghosttree.Coin], privateLeaf(a.Coin))
				} else if a.Purpose == 0 {
					leaves[ghosttree.Data] = append(leaves[ghosttree.Data], testDataFile(files[a.File]).commitment())
				}
			}
			for kind, list := range leaves {
				if len(list) > 0 && ghosttree.RootFromPageRoots(kind, []common.Hash{ghosttree.PageRoot(kind, list)}) != *ghosttree.HeaderRoot(b.Header(), kind) {
					t.Fatal("wrong commitment root", kind, label)
				}
			}
			seen := mixedRead(t, f, bc, b, label, parent, rows[label-1])
			if label <= len(run.Steps) {
				if !reflect.DeepEqual(seen, run.Steps[label-1]) {
					t.Fatal("changed block observations")
				}
			} else {
				if label != len(run.Steps)+1 {
					t.Fatal("missing block observations")
				}
				run.Steps = append(run.Steps, seen)
			}
		}
		for kind, first := range roots {
			for _, b := range blocks[:end] {
				root := *ghosttree.HeaderRoot(b.Header(), kind)
				h, present, err := idx.RootFirstHeight(kind, root)
				want, ok := first[root]
				if err != nil || ok != present || ok && h != want {
					t.Fatal("wrong canonical first height", kind, end, err)
				}
			}
		}
		run.Paths = append(run.Paths, path)
		start, end = end, end+1
	}
	return run
}

func TestDataFlowRows(t *testing.T) {
	useStub(t)
	f := newFixture(t, ghost.InternalNetGasLimit, nil)
	f.gspec = ghost.TestNetGenesis()
	f.engine.params = ghost.TestNetParams()
	f.genesis = core.GenesisToBlock(f.gspec, nil)
	f.chainID = f.gspec.Config.GetChainID().Uint64()
	f.signer = types.NewGhostAccountSigner(types.LatestSigner(f.gspec.Config), f.genesis.Hash())
	if f.allocTotal().Sign() != 0 || f.genesis.Hash() != ghost.TestNetGenesisHash {
		t.Fatal("unexpected genesis")
	}
	old, a := mixedBranch(t, f, false)
	next, b := mixedBranch(t, f, true)
	if old[3].Hash() != next[3].Hash() {
		t.Fatal("different fork point")
	}
	blocks, plans := append(old, next[4:]...), append(a, b[4:]...)
	run := mixedDatabase(t, f, "pebble", blocks, plans)
	if !reflect.DeepEqual(run, mixedDatabase(t, f, "level", blocks, plans)) {
		t.Fatal("backend mismatch")
	}
	payload, err := json.Marshal(run)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(os.Getenv("GHOST_DATA_FLOW"), payload, 0600); err != nil {
		t.Fatal(err)
	}
}
