// Package-local test overlay. Only the pure RandomX field predicates and
// ValidateBody / ValidateState are called. No sealing, execution or import.
package randomx

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strconv"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/consensus/ethash"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/vars"
	"github.com/ethereum/go-ethereum/trie"
)

var validationFields = [...]string{
	"coinTreeRoot", "dataTreeRoot", "dataMarkerRoot", "coinLookupRoot",
	"dataLookupRoot", "coinMarkerRoot", "lookupDigest",
}

func validationFault(err error) string {
	switch {
	case err == nil:
		return "none"
	case errors.Is(err, core.ErrKnownBlock):
		return "some .known"
	case errors.Is(err, errUnclesNotAllowed):
		return "some .uncles"
	case errors.Is(err, consensus.ErrUnknownAncestor):
		return "some .unknownAncestor"
	case errors.Is(err, consensus.ErrPrunedAncestor):
		return "some .prunedAncestor"
	case errors.Is(err, core.ErrPolicyCoinbase):
		return "some .policy"
	case errors.Is(err, ghosttree.ErrCorruptTreeState):
		return "some .treeRead"
	case errors.Is(err, errUnsupportedField):
		return "some .unexpected"
	}
	msg := err.Error()
	for prefix, code := range map[string]string{
		"uncle root hash mismatch":          "uncleHash",
		"transaction root hash mismatch":    "txHash",
		"missing withdrawals in block body": "missingWithdrawals",
		"withdrawals root hash mismatch":    "withdrawalsHash",
		"withdrawals present in block body": "extraWithdrawals",
		"blob gas used mismatch":            "blobGas",
		"data blobs present in block body":  "unexpectedBlobs",
		"invalid gas used":                  "gas",
		"invalid bloom":                     "bloom",
		"invalid receipt root hash":         "receipts",
		"invalid merkle root":               "stateRoot",
	} {
		if strings.HasPrefix(msg, prefix) {
			return "some ." + code
		}
	}
	if suffix, ok := strings.CutPrefix(msg, "unexpected blob sidecar in transaction at index "); ok {
		if i, err := strconv.ParseUint(suffix, 10, 64); err == nil {
			return fmt.Sprintf("some (.sidecar %d)", i)
		}
	}
	for _, field := range validationFields {
		if msg == errMissingTreeRoot.Error()+": "+field || strings.HasPrefix(msg, "invalid "+field+" (remote: missing ") {
			return "some (.missing ." + field + ")"
		}
		if strings.HasPrefix(msg, "invalid "+field+" (remote: ") {
			return "some (.mismatch ." + field + ")"
		}
	}
	panic(err)
}

type validationCase struct {
	known, uncle, wrongUncles, wrongTx bool
	withdrawals                        types.Withdrawals
	root                               *common.Hash
	txs                                types.Transactions
	gas                                *uint64
	parent                             string
}

func validationPair(equal bool) string {
	if equal {
		return "(0, 0)"
	}
	return "(1, 0)"
}

func validationBodies(chain *core.BlockChain, validator *core.BlockValidator, pruned common.Hash) []string {
	blob := func(n int, sidecar bool) *types.Transaction {
		tx := &types.BlobTx{BlobHashes: make([]common.Hash, n)}
		if sidecar {
			tx.Sidecar = &types.BlobTxSidecar{}
		}
		return types.NewTx(tx)
	}
	regular := types.NewTx(&types.LegacyTx{Nonce: 7})
	mixed := types.Transactions{regular, blob(1, false), blob(2, false)}
	sidecars := types.Transactions{regular, blob(0, false), blob(1, true), blob(2, true)}
	gas := func(n uint64) *uint64 { return &n }
	const unit = vars.BlobTxBlobGasPerBlob
	empty := types.Withdrawals{}
	ws := types.Withdrawals{{Index: 1}}
	emptyRoot := types.DeriveSha(empty, trie.NewStackTrie(nil))
	root := types.DeriveSha(ws, trie.NewStackTrie(nil))
	var rows []string
	for _, c := range []validationCase{
		{}, {txs: types.Transactions{regular}},
		{known: true}, {known: true, uncle: true, txs: mixed},
		{uncle: true, wrongUncles: true, wrongTx: true},
		{wrongUncles: true, wrongTx: true}, {wrongTx: true, root: &root},
		{root: &root, txs: sidecars}, {withdrawals: empty}, {withdrawals: ws},
		{withdrawals: empty, root: &emptyRoot}, {withdrawals: ws, root: &root},
		{withdrawals: ws, root: &emptyRoot, txs: sidecars},
		{txs: types.Transactions{blob(0, true)}}, {txs: sidecars, gas: gas(0), parent: "unknown"},
		{txs: mixed, parent: "pruned"}, {txs: types.Transactions{blob(0, false)}},
		{txs: mixed, gas: gas(3*unit - 1)}, {txs: mixed, gas: gas(3 * unit)},
		{txs: mixed, gas: gas(4*unit - 1)}, {txs: mixed, gas: gas(4 * unit)},
		{gas: gas(0)}, {gas: gas(unit - 1)}, {gas: gas(^uint64(0))},
		{parent: "unknown"}, {parent: "pruned"},
	} {
		h := &types.Header{Number: big.NewInt(1), Difficulty: big.NewInt(1), ParentHash: chain.Genesis().Hash(),
			WithdrawalsHash: c.root, BlobGasUsed: c.gas}
		switch c.parent {
		case "unknown":
			h.ParentHash = common.Hash{9}
		case "pruned":
			h.ParentHash, h.Number = pruned, big.NewInt(2)
		}
		var uncles []*types.Header
		if c.uncle {
			uncles = []*types.Header{chain.Genesis().Header()}
		}
		h.UncleHash = types.CalcUncleHash(uncles)
		h.TxHash = types.DeriveSha(c.txs, trie.NewStackTrie(nil))
		if c.wrongUncles {
			h.UncleHash[0] ^= 1
		}
		if c.wrongTx {
			h.TxHash[0] ^= 1
		}
		if c.known {
			h = chain.Genesis().Header()
		}
		block := types.NewBlockWithHeader(h).WithBody(c.txs, uncles).WithWithdrawals(c.withdrawals)
		// Read the input back from the constructed block. There is no expected
		// failure in the fixture definition. Only the actual validator supplies it.
		h = block.Header()
		headerRoot, bodyRoot, gasValue := "none", "none", "none"
		if h.WithdrawalsHash != nil {
			headerRoot = "some 0"
		}
		if block.Withdrawals() != nil {
			w := types.DeriveSha(block.Withdrawals(), trie.NewStackTrie(nil))
			bodyRoot = "some 0"
			if h.WithdrawalsHash != nil && *h.WithdrawalsHash != w {
				bodyRoot = "some 1"
			}
		}
		if h.BlobGasUsed != nil {
			gasValue = fmt.Sprintf("some %d", *h.BlobGasUsed)
		}
		var txs []string
		for _, tx := range block.Transactions() {
			txs = append(txs, fmt.Sprintf("⟨%d, %t⟩", len(tx.BlobHashes()), tx.BlobTxSidecar() != nil))
		}
		parent, number := block.ParentHash(), block.NumberU64()-1
		row := fmt.Sprintf("⟨%t, %t, %s, %s, %s, %s, [%s], %s, %t, %t⟩",
			chain.HasBlockAndState(block.Hash(), block.NumberU64()), len(block.Uncles()) != 0,
			validationPair(h.UncleHash == types.CalcUncleHash(block.Uncles())),
			validationPair(h.TxHash == types.DeriveSha(block.Transactions(), trie.NewStackTrie(nil))),
			headerRoot, bodyRoot, strings.Join(txs, ", "), gasValue,
			chain.HasBlockAndState(parent, number), chain.HasBlock(parent, number))
		rows = append(rows, fmt.Sprintf("(%s, %s)", row, validationFault(validator.ValidateBody(block))))
	}
	return rows
}

func validationPointers(h *types.Header) []**common.Hash {
	return []**common.Hash{&h.CoinTreeRoot, &h.DataTreeRoot, &h.DataMarkerRoot,
		&h.CoinLookupRoot, &h.DataLookupRoot, &h.CoinMarkerRoot, &h.LookupDigest}
}

func validationStates(t *testing.T, chain *core.BlockChain, validator *core.BlockValidator) ([]string, []string) {
	const gas = 21000
	receipts := types.Receipts{{Status: 1, CumulativeGasUsed: gas,
		Logs: []*types.Log{{Address: common.Address{7}, Topics: []common.Hash{{4}}}}}}
	bloom := types.CreateBloom(receipts)
	receipts[0].Bloom = bloom
	receiptRoot := types.DeriveSha(receipts, trie.NewStackTrie(nil))
	const (
		gasError = 1 << iota
		bloomError
		receiptError
		policy
		readError
		rootError
	)
	var states, masks []string
	record := func(present, mismatch, flags int, includePresence bool) {
		st, err := chain.State()
		if err != nil {
			t.Fatal(err)
		}
		h := &types.Header{Number: big.NewInt(1), GasUsed: gas, Bloom: bloom,
			ReceiptHash: receiptRoot, Coinbase: common.Address{8}}
		fields, err := ghosttree.ReadHeaderFields(st, 1)
		if err != nil {
			t.Fatal(err)
		}
		fields.SetOn(h)
		for i, p := range validationPointers(h) {
			if present&(1<<i) == 0 {
				*p = nil
			} else if mismatch&(1<<i) != 0 {
				(*p)[0] ^= 1
			}
		}
		if flags&gasError != 0 {
			h.GasUsed++
		}
		if flags&bloomError != 0 {
			h.Bloom[0] ^= 1
		}
		if flags&receiptError != 0 {
			h.ReceiptHash[0] ^= 1
		}
		if flags&policy != 0 {
			ghost.RegisterPolicy(st, h.Coinbase, 1, common.Hash{1})
		}
		if flags&readError != 0 {
			// The existing ghosttree count-above-capacity unit fixture.
			st.SetNonce(ghosttree.TreeAccount(ghosttree.Coin), 1)
			st.SetState(ghosttree.TreeAccount(ghosttree.Coin), ghosttree.Slot(ghosttree.SlotLeafCount), ghosttree.Slot(1<<32+1))
		}
		cfg := chain.Config()
		root := st.Copy().IntermediateRoot(cfg.IsEnabled(cfg.GetEIP161dTransition, h.Number))
		h.Root = root
		if flags&rootError != 0 {
			h.Root[0] ^= 1
		}
		block := types.NewBlockWithHeader(h)
		h = block.Header()
		actual, err := ghosttree.ReadHeaderFields(st, h.Number.Uint64())
		if err != nil && !errors.Is(err, ghosttree.ErrCorruptTreeState) {
			t.Fatal(err)
		}
		if err == nil {
			fields = actual
		}
		local := new(types.Header)
		fields.SetOn(local)
		var set, unequal, failures int
		for i, p := range validationPointers(h) {
			if *p != nil {
				set |= 1 << i
				if **p != **validationPointers(local)[i] {
					unequal |= 1 << i
				}
			}
		}
		for i, bad := range []bool{block.GasUsed() != gas, h.Bloom != bloom, h.ReceiptHash != receiptRoot,
			ghost.IsRegisteredPolicy(st, h.Coinbase), err != nil, h.Root != root} {
			if bad {
				failures |= 1 << i
			}
		}
		if set != present || unequal != mismatch || failures != flags {
			t.Fatalf("unexpected fixture %d %d %d", set, unequal, failures)
		}
		result := validationFault(validator.ValidateState(block, st, receipts, gas))
		if includePresence {
			masks = append(masks, fmt.Sprintf("(%d, %s, %s, %s)", set, result,
				validationFault(checkTreeRootFields(false, h)), validationFault(checkTreeRootFields(true, h))))
		} else {
			states = append(states, fmt.Sprintf("(%d, %d, %d, %s)", set, unequal, failures, result))
		}
	}
	for mask := 0; mask < 128; mask++ {
		record(mask, 0, 0, true)
	}
	for bad := 0; bad < 64; bad++ {
		record(127, 0, bad, false)
	}
	for i := 0; i < 7; i++ {
		record(127, 1<<i, rootError, false)
		record(127, 127^((1<<i)-1), 0, false)
	}
	record(0, 0, readError, false)
	record(1, 1, readError, false)
	record(126, 2, rootError, false)
	record(125, 1, rootError, false)
	return states, masks
}

func TestValidationProjection(t *testing.T) {
	genesis := ghost.InternalNetGenesis()
	if len(genesis.Alloc) != 0 {
		t.Fatal("expected empty internal genesis")
	}
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	// A fake chain engine handles the startup check on genesis. The actual
	// BlockValidator below uses the real RandomX VerifyUncles predicate.
	chain, err := core.NewBlockChain(db, &core.CacheConfig{TrieDirtyDisabled: true}, genesis,
		nil, ethash.NewFullFaker(), vm.Config{}, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer chain.Stop()
	v := core.NewBlockValidator(chain.Config(), chain, new(RandomX))
	// A local header and body without the corresponding trie, for the
	// HasBlock but !HasBlockAndState branch. Never insert into the chain.
	pruned := types.NewBlockWithHeader(&types.Header{ParentHash: chain.Genesis().Hash(),
		Number: big.NewInt(1), Difficulty: big.NewInt(1), Root: common.Hash{0xab}})
	rawdb.WriteBlock(db, pruned)
	bodies := validationBodies(chain, v, pruned.Hash())
	states, masks := validationStates(t, chain, v)
	rows := fmt.Sprintf(`-- Generated from the compiled node by record_test.go.
import Validation

namespace Ghost.Validation

def bodyRows : List (Body × Option Fault) :=
  [%s]

-- Presence, mismatching fields, other failures and ValidateState result.
def stateRows : List (Nat × Nat × Nat × Option Fault) :=
  [%s]

-- Presence, ValidateState, pre-London presence, London presence.
def maskRows : List (Nat × Option Fault × Option Fault × Option Fault) :=
  [%s]

end Ghost.Validation
`, strings.Join(bodies, ",\n   "), strings.Join(states, ",\n   "), strings.Join(masks, ",\n   "))
	if err := os.WriteFile(os.Getenv("GHOST_VALIDATION_ROWS"), []byte(rows), 0600); err != nil {
		t.Fatal(err)
	}
}
