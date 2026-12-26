// Public messages with a synthetic sender. Authentication is outside
// this overlay. The actual processor, EVM, StateDB and disk backends run.
package core

import (
	"bytes"
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/ethdb/pebble"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/triedb"
	"github.com/ethereum/go-ethereum/triedb/hashdb"
	"github.com/ethereum/go-ethereum/triedb/pathdb"
	"github.com/holiman/uint256"
)

var finalParent = common.Address{0x16}
var finalPeer = common.Address{18: 0x10, 19: 0x31}

type finalTrace struct {
	*flowTrace
	st                     *state.StateDB
	stores                 [2][]string
	cache, journal         [2]string
	cuts                   []string
	after, first, children int
}

func (x *finalTrace) CaptureEnter(op vm.OpCode, from, to common.Address, input []byte, gas uint64, value *big.Int) {
	if op != vm.CALL || from != finalParent || to != finalPeer || value == nil || value.Sign() != 0 {
		x.t.Fatal("unexpected call")
	}
	x.flowTrace.CaptureEnter(op, from, to, input, gas, value)
	x.first = len(x.events) - 1
}

func (x *finalTrace) CaptureExit(out []byte, used uint64, err error) {
	if x.active == nil || len(x.active.events) == 0 {
		x.t.Fatal("missing child")
	}
	x.cuts = append(x.cuts, fmt.Sprintf("(%d,%d)", x.first-x.after, len(x.active.events)-1))
	x.after = x.first + 1
	x.children += len(x.active.events)
	x.flowTrace.CaptureExit(out, used, err)
}

func (x *finalTrace) CaptureState(pc uint64, op vm.OpCode, gas, cost uint64, scope *vm.ScopeContext, data []byte, depth int, err error) {
	x.flowTrace.CaptureState(pc, op, gas, cost, scope, data, depth, err)
	if op != vm.SSTORE {
		return
	}
	addr := scope.Contract.Address()
	if err != nil || depth < 1 || depth > 2 || addr != [2]common.Address{finalParent, finalPeer}[depth-1] {
		x.t.Fatal("unexpected store dispatch")
	}
	key := common.Hash(scope.Stack.Back(0).Bytes32())
	x.stores[depth-1] = append(x.stores[depth-1], fmt.Sprintf("⟨%s,%s,%s,%s⟩", key.Big(), scope.Stack.Back(1).ToBig(),
		x.st.GetState(addr, key).Big(), x.st.GetCommittedState(addr, key).Big()))
}

func (x *finalTrace) CaptureEnd(out []byte, used uint64, err error) {
	x.flowTrace.CaptureEnd(out, used, err)
	for i, a := range []common.Address{finalParent, finalPeer} {
		x.cache[i] = x.st.FinalStorageCells(a)
		x.journal[i] = x.st.FinalStorageLog(a)
	}
}

// One stable parent program writes the same key before and after the
// children. Each call takes its own mode and word from the input.
// The final byte before the second value selects RETURN, REVERT or INVALID.
func finalCode() []byte {
	var c []byte
	word := func(i byte) { c = append(c, 0x60, i, 0x35, 0x5f, 0x1a) }
	store := func(i byte) { word(i); word(1); c = append(c, 0x55) }
	store(0)
	c = append(c, 0x60, 4, 0x60, 2, 0x5f, 0x37)
	for _, offset := range []byte{0, 2} {
		c = append(c, 0x60, 2, 0x60, 4+offset, 0x60, 2, 0x60, offset, 0x5f,
			0x61, 0x10, 0x31, 0x61, 0x9c, 0x40, 0xf1, 0x50)
	}
	store(7)
	c = append(c, 0x60, 4, 0x60, 4, 0xa0)
	word(6)
	c = append(c, 0x80, 0x15, 0x60, 0, 0x57)
	ret := len(c) - 2
	c = append(c, 0x60, 1, 0x14, 0x60, 0, 0x57, 0xfe)
	revert := len(c) - 3
	c[ret] = byte(len(c))
	c = append(c, 0x5b, 0x60, 4, 0x60, 4, 0xf3)
	c[revert] = byte(len(c))
	return append(c, 0x5b, 0x60, 4, 0x60, 4, 0xfd)
}

type finalDisk struct {
	*testing.T
	dir, scheme string
	disk        ethdb.Database
	backend     state.Database
	st          *state.StateDB
}

func (d *finalDisk) open(root common.Hash) {
	store, err := pebble.New(d.dir, 16, 16, "", false, false)
	if err != nil {
		d.Fatal(err)
	}
	d.disk = rawdb.NewDatabase(store)
	config := &triedb.Config{HashDB: &hashdb.Config{}}
	if d.scheme == rawdb.PathScheme {
		config = &triedb.Config{PathDB: &pathdb.Config{}}
	}
	d.backend = state.NewDatabaseWithConfig(d.disk, config)
	if d.backend.TrieDB().Scheme() != d.scheme {
		d.Fatal("wrong trie scheme")
	}
	d.st, err = state.New(root, d.backend, nil)
	if err != nil {
		d.Fatal(err)
	}
}

func (d *finalDisk) close() {
	if d.disk == nil {
		return
	}
	if err := d.backend.TrieDB().Close(); err != nil {
		d.Fatal(err)
	}
	if err := d.disk.Close(); err != nil {
		d.Fatal(err)
	}
	d.disk = nil
}

func (d *finalDisk) commit(height uint64) {
	root, err := d.st.Commit(height, true)
	if err != nil {
		d.Fatal(err)
	}
	if err = d.backend.TrieDB().Commit(root, false); err != nil {
		d.Fatal(err)
	}
	d.close()
	d.open(root)
}

func finalRows(t *testing.T, scheme string) string {
	g := ghost.TestNetGenesis()
	d := &finalDisk{T: t, dir: t.TempDir(), scheme: scheme}
	defer d.close()
	d.open(types.EmptyRootHash)
	sender, miner := common.Address{0x15}, common.Address{0x17}
	parent, guest := finalCode(), siblingCode()
	d.st.SetBalance(sender, uint256.NewInt(50_000_101))
	d.st.SetBalance(miner, uint256.NewInt(29))
	d.st.SetBalance(finalParent, uint256.NewInt(77))
	d.st.SetBalance(finalPeer, uint256.NewInt(41))
	d.st.SetCode(finalParent, parent)
	d.st.SetCode(finalPeer, guest)
	d.st.SetState(finalParent, common.Hash{}, common.Hash{31: 9})
	d.st.SetState(finalParent, common.Hash{31: 1}, common.Hash{31: 7})
	d.st.SetState(finalPeer, common.Hash{}, common.Hash{31: 11})
	d.st.SetState(finalPeer, common.Hash{31: 1}, common.Hash{31: 13})
	d.commit(256)
	data := [][8]byte{
		{44, 0, 1, 71, 2, 93, 0, 44}, // retain earlier child
		{0, 0, 1, 0, 1, 0, 1, 7},     // revert both changes
		{0, 0, 1, 0, 3, 88, 0, 0},    // delete and flush the pending values
		{5, 0, 1, 12, 1, 0, 2, 0},    // parent exception
		{71, 0, 1, 42, 1, 11, 0, 88}, // two writes from a clean zero
		{7, 1, 1, 11, 0, 0, 0, 7},    // no-ops and a read
		{0, 1, 2, 42, 2, 44, 0, 7},   // two reverts and a restored parent key
	}
	header := &types.Header{Number: big.NewInt(257), ParentHash: flowHeaderValue(256), Difficulty: big.NewInt(37),
		BaseFee: big.NewInt(7), GasLimit: 2_500_000, Time: g.Timestamp + 30}
	pool := new(GasPool).AddGas(header.GasLimit)
	ctx := NewEVMBlockContext(header, flowChain{}, &miner)
	block := common.Hash{31: 73}
	used := uint64(0)
	var messages, observations []string
	var parentCount, childCount, stores int
	if !g.Config.IsEnabled(g.Config.GetEIP658Transition, header.Number) || !g.Config.IsEnabled(g.Config.GetEIP161dTransition, header.Number) {
		t.Fatal("expected active receipt and finalization rules")
	}
	// Match Process by reusing one EVM and the same gas pool throughout.
	trace := new(finalTrace)
	evm := vm.NewEVM(ctx, vm.TxContext{}, d.st, g.Config, vm.Config{Tracer: trace})
	for i, words := range data {
		var access types.AccessList
		warm := i%2 == 1
		if warm {
			access = types.AccessList{{Address: finalParent, StorageKeys: []common.Hash{{}}},
				{Address: finalPeer, StorageKeys: []common.Hash{{}}}}
		}
		msg := &Message{From: sender, To: &finalParent, Nonce: uint64(i), Value: new(big.Int), GasPrice: big.NewInt(11),
			GasFeeCap: big.NewInt(20), GasTipCap: big.NewInt(4), GasLimit: 220000,
			Data: words[:], AccessList: access, ExtraIntrinsicGas: 62744}
		tx := types.NewTx(&types.GhostAccountTx{ChainID: g.Config.GetChainID(), Nonce: msg.Nonce, To: msg.To,
			Value: msg.Value, Gas: msg.GasLimit, GasTipCap: msg.GasTipCap, GasFeeCap: msg.GasFeeCap, Data: msg.Data, AccessList: access})
		before := d.st
		before.SetTxContext(tx.Hash(), i)
		*trace = finalTrace{flowTrace: &flowTrace{t: t}, st: before}
		receipt, err := applyTransaction(msg, g.Config, pool, before, header.Number, block, tx, &used, evm)
		if err != nil {
			t.Fatal(err)
		}
		if trace.why == "" || len(trace.contacts) != 2 || len(trace.cuts) != 2 || evm.Cancelled() || len(trace.events) <= trace.after ||
			receipt.Type != tx.Type() || receipt.TransactionIndex != uint(i) || receipt.CumulativeGasUsed != used ||
			receipt.TxHash != tx.Hash() || before.GetNonce(sender) != uint64(i+1) || !before.FinalCleared() || before.Error() != nil {
			t.Fatalf("bad transaction %d", i)
		}
		var logs []string
		for _, l := range receipt.Logs {
			if l.Removed || l.TxHash != tx.Hash() || len(l.Topics) != 0 {
				t.Fatal("unexpected log")
			}
			logs = append(logs, fmt.Sprintf("⟨%s,⟨[],%s⟩,%d,%d,%d,%s,%d⟩",
				l.Address.Big(), flowBytes(l.Data), l.BlockNumber, i+1, l.TxIndex, l.BlockHash.Big(), l.Index))
		}
		finalised := [2]string{before.FinalStorageCells(finalParent), before.FinalStorageCells(finalPeer)}
		atEnd := "next"
		if i == 2 {
			before.IntermediateRoot(true)
			atEnd = "root"
		}
		if i+1 == len(data) {
			d.commit(257)
			atEnd = "commit"
		}
		var parts []string
		for j, a := range []common.Address{finalParent, finalPeer} {
			if d.st.FinalStorageLog(a) != "[]" {
				t.Fatal("journal retained after finalization")
			}
			parts = append(parts, fmt.Sprintf("⟨%s,%s,%s,%s,%s⟩", flowList(trace.stores[j]), trace.journal[j],
				trace.cache[j], finalised[j], d.st.FinalStorageCells(a)))
			stores += len(trace.stores[j])
		}
		if d.st.Error() != nil || d.st.GetNonce(sender) != uint64(i+1) || !bytes.Equal(d.st.GetCode(finalParent), parent) ||
			!bytes.Equal(d.st.GetCode(finalPeer), guest) || !d.st.GetBalance(finalParent).Eq(uint256.NewInt(77)) || !d.st.GetBalance(finalPeer).Eq(uint256.NewInt(41)) {
			t.Fatalf("state readback after %d", i)
		}
		messages = append(messages, fmt.Sprintf("  message %s %t %d %s %d .%s", flowBytes(msg.Data), warm, msg.GasLimit,
			flowList(trace.cuts), len(trace.events)-trace.after-1, atEnd))
		observations = append(observations, fmt.Sprintf("  ⟨.%s,%d,%d,%d,%s,%t,%d,%d,%d,%d,%s,%s,%d,%s,%s,%s,%s,%s⟩",
			trace.why, trace.gas, trace.left, trace.counter, flowBytes(trace.out), receipt.Status == types.ReceiptStatusSuccessful,
			receipt.GasUsed, receipt.CumulativeGasUsed, trace.rest, pool.Gas(), d.st.GetBalance(sender).ToBig(), d.st.GetBalance(miner).ToBig(),
			d.st.GetNonce(sender), flowList(logs), flowList(trace.events), flowList(trace.contacts), parts[0], parts[1]))
		parentCount += len(trace.events)
		childCount += trace.children
	}
	if used+pool.Gas() != header.GasLimit {
		t.Fatal("gas pool mismatch")
	}
	t.Logf("%s: %d transactions, %d parent and %d child dispatches, %d executed stores, %d charged gas",
		scheme, len(data), parentCount, childCount, stores, used)
	return "-- Generated by the public processor and both trie backends.\nimport FinalTrials\n\nnamespace Ghost.VMFinal\n\n" +
		"def layout := contracts " + flowBytes(parent) + " " + flowBytes(guest) + "\n\n" +
		"def messages : List Message := [\n" + strings.Join(messages, ",\n") + "\n]\n\n" +
		"def observations : List Observed := [\n" + strings.Join(observations, ",\n") + "\n]\n\nend Ghost.VMFinal\n"
}

func TestVMFinalProjection(t *testing.T) {
	hash := finalRows(t, rawdb.HashScheme)
	path := finalRows(t, rawdb.PathScheme)
	if hash != path {
		t.Fatal("trie observations differed")
	}
	if err := os.WriteFile(os.Getenv("GHOST_VM_FINAL"), []byte(hash), 0600); err != nil {
		t.Fatal(err)
	}
}
