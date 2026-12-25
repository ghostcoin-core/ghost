package core

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/cloudflare/circl/sign/mldsa/mldsa44"
	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghostpriv/ghostprivtest"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/holiman/uint256"
)

// Count calls at the consensus boundary without applying rewards.
type recordingEngine struct {
	consensus.Engine
	calls int
}

func (*recordingEngine) Author(h *types.Header) (common.Address, error) {
	return h.Coinbase, nil
}

func (e *recordingEngine) Finalize(consensus.ChainHeaderReader, *types.Header, *state.StateDB, []*types.Transaction, []*types.Header, []*types.Withdrawal) {
	e.calls++
}

func observedFailure(t *testing.T, err error, txs []*types.Transaction) string {
	t.Helper()
	if err == nil {
		return "none"
	}
	if err.Error() == "withdrawals before shanghai" {
		return "some .withdrawals"
	}
	var i int
	if _, scan := fmt.Sscanf(err.Error(), "could not apply tx %d", &i); scan != nil || i < 0 || i >= len(txs) ||
		!strings.HasPrefix(err.Error(), fmt.Sprintf("could not apply tx %d [%s]: ", i, txs[i].Hash().Hex())) {
		t.Fatalf("unexpected failure: %v", err)
	}
	return fmt.Sprintf("some (.transaction %d)", i)
}

// TestProcessorRecord exercises the unmodified Process method. The only
// injected components are the engine and the node's test proof verifier.
func TestProcessorRecord(t *testing.T) {
	defer ghostpriv.SetVerifier(ghostprivtest.Verifier{})()
	var (
		key      = ghostBlockKey(17)
		pub      = key.Public().(*mldsa44.PublicKey).Bytes()
		from     = types.GhostAccountAddressOf(types.GhostSchemeMLDSA44, pub)
		identity = types.GhostAccountKeyIdentityOf(types.GhostSchemeMLDSA44, pub)
		keyHash  = types.GhostMLDSAKeyHashOf(types.GhostSchemeMLDSA44, pub)
		logger   = common.Address{0x71, 0x01}
		reverter = common.Address{0x71, 0x02}
		genesis  = types.NewBlockWithHeader(&types.Header{Number: new(big.Int), Difficulty: big.NewInt(1)})
		config   = ghostAccountTestConfig()
		signer   = types.NewGhostAccountSigner(types.LatestSigner(config), genesis.Hash())
	)
	pay := func(nonce uint64, to common.Address) *types.Transaction {
		tx, err := types.SignGhostAccountTx(signer, key, &types.GhostAccountTx{
			Nonce: nonce, ChainID: config.ChainID, To: &to, Value: new(big.Int),
			GasTipCap: big.NewInt(1), GasFeeCap: big.NewInt(2), Gas: 1000000,
		})
		if err != nil {
			t.Fatal(err)
		}
		return tx
	}
	binding := func(nonce uint64) *types.Transaction {
		inner := &types.GhostBindingTx{
			Nonce: nonce, ChainID: config.ChainID, To: &logger, Value: new(big.Int),
			GasTipCap: big.NewInt(1), GasFeeCap: big.NewInt(2), Gas: 1000000,
			Scheme:  types.GhostScheme(types.GhostSchemeMLDSA44),
			Binding: types.NewGhostBinding(from, keyHash, common.Hash{}),
		}
		hash, _ := types.NewTx(inner).GhostBindingTxHash(genesis.Hash())
		inner.Binding = types.NewGhostBinding(from, keyHash, hash)
		return types.NewTx(inner)
	}
	root := func(txs ...*types.Transaction) *types.Transaction {
		r := &ghostpriv.PublicRoot{Version: ghostpriv.PublicRootVersion, ChainID: config.ChainID.Uint64()}
		for _, tx := range txs {
			_, carried, ok := tx.GhostBinding()
			if !ok {
				t.Fatal("expected binding transaction")
			}
			r.Bindings = append(r.Bindings, carried)
		}
		r.Proof = ghostprivtest.PublicRootProof(r.Inputs(r.ChainID, genesis.Hash()).Binding)
		env, err := r.MarshalBinary()
		if err != nil {
			t.Fatal(err)
		}
		tx, err := types.NewGhostPublicRootTx(env)
		if err != nil {
			t.Fatal(err)
		}
		return tx
	}
	b1, b3 := binding(1), binding(3)
	calls := map[string]*types.Transaction{
		"pay0": pay(0, logger), "revert1": pay(1, reverter), "pay2": pay(2, logger),
		"gap": pay(5, logger), "badMessage": types.NewTx(&types.GhostAccountTx{}),
		"legacy": types.NewTx(&types.LegacyTx{}), "direct": types.NewTx(&types.GhostDirectRevealTx{}),
		"coin": types.NewTx(&types.GhostRevealTx{}), "data": types.NewTx(&types.GhostDataRevealTx{}),
		"policy": types.NewTx(&types.GhostPolicyRevealTx{}), "action": types.NewTx(&types.GhostPolicyActionTx{}),
		"bundle": types.NewTx(&types.GhostBundleTx{}),
		"bind1":  b1, "bind3": b3, "root1": root(b1), "root3": root(b3),
		"root13": root(b1, b3), "root31": root(b3, b1),
	}
	var rows []string
	record := func(active, withdrawal bool, names ...string) {
		t.Helper()
		db := rawdb.NewMemoryDatabase()
		defer db.Close()
		st, err := state.New(types.EmptyRootHash, state.NewDatabase(db), nil)
		if err != nil {
			t.Fatal(err)
		}
		st.SetBalance(from, uint256.NewInt(1000000000000))
		st.SetNonce(types.GhostKeyRegistryAccount, 1)
		st.SetState(types.GhostKeyRegistryAccount, types.GhostKeyRegistryKey(from), identity)
		st.SetState(types.GhostKeyRegistryAccount, types.GhostMLDSAKeyHashKey(from), keyHash)
		st.SetState(types.GhostKeyRegistryAccount, types.GhostKeySchemeKey(from), common.Hash{31: 1})
		// Two LOG1 instructions with distinct topics. The other contract
		// reverts but still produces an account receipt.
		st.SetCode(logger, []byte{0x60, 11, 0x60, 0, 0x60, 0, 0xa1, 0x60, 12, 0x60, 0, 0x60, 0, 0xa1, 0})
		st.SetCode(reverter, []byte{0x60, 0, 0x60, 0, 0xfd})
		st.SetTxContext(common.Hash{}, -1)

		cfg := ghostAccountTestConfig()
		if !active {
			cfg.ShanghaiTime, cfg.CancunTime = nil, nil
		}
		engine := new(recordingEngine)
		bc := &BlockChain{genesisBlock: genesis, engine: engine, chainConfig: cfg}
		var txs []*types.Transaction
		var labels []string
		for _, name := range names {
			if calls[name] == nil {
				t.Fatal("unknown fixture", name)
			}
			txs = append(txs, calls[name])
			labels = append(labels, "."+name)
		}
		block := types.NewBlockWithHeader(&types.Header{
			Number: big.NewInt(2), Time: 1, BaseFee: big.NewInt(1),
			Difficulty: new(big.Int), GasLimit: 100000000, Coinbase: common.Address{0x71, 0x03},
		}).WithBody(txs, nil)
		if withdrawal {
			block = block.WithWithdrawals([]*types.Withdrawal{{Amount: 1}})
		}
		r, logs, gas, err := NewStateProcessor(cfg, bc, engine).Process(block, st, vm.Config{})
		if err != nil && (r != nil || logs != nil || gas != 0) {
			t.Fatalf("partial return on failure: %v", err)
		}
		var receipts, entries []string
		for _, rec := range r {
			i := rec.TransactionIndex
			if i >= uint(len(txs)) || rec.TxHash != txs[i].Hash() || rec.Type != txs[i].Type() || rec.Status > 1 {
				t.Fatalf("invalid receipt in %v", names)
			}
			receipts = append(receipts, fmt.Sprint(512*i+2*uint(rec.Type)+uint(rec.Status)))
		}
		for _, log := range logs {
			i := log.TxIndex
			if i >= uint(len(txs)) || log.TxHash != txs[i].Hash() || log.Address != logger ||
				len(log.Topics) != 1 || !log.Topics[0].Big().IsUint64() || log.Topics[0].Big().Uint64() >= 100 {
				t.Fatalf("invalid log in %v", names)
			}
			entries = append(entries, fmt.Sprint(100*i+uint(log.Topics[0].Big().Uint64())))
		}
		last := "none"
		if st.TxIndex() >= 0 {
			last = fmt.Sprintf("some %d", st.TxIndex())
		}
		rows = append(rows, fmt.Sprintf("  ⟨%t, %d, [%s],\n   ⟨%s, ⟨[%s], [%s], %d⟩, %s, %d⟩⟩",
			active, len(block.Withdrawals()), strings.Join(labels, ", "), observedFailure(t, err, txs),
			strings.Join(receipts, ", "), strings.Join(entries, ", "), gas, last, engine.calls))
	}
	record(false, false)
	record(false, true)
	record(true, true)
	record(false, false, "pay0")
	record(true, false, "pay0", "revert1", "pay2")
	for _, fail := range []string{"legacy", "direct", "badMessage", "gap", "coin", "data", "policy", "action", "bundle"} {
		record(true, false, "pay0", fail, "pay2")
	}
	record(true, false, "legacy", "pay0")
	record(true, false, "pay0", "bind1")
	record(true, false, "pay0", "root1", "bind1")
	record(true, true, "pay0", "root13", "bind1", "pay2", "bind3")
	record(false, true, "pay0", "root13", "bind1", "pay2", "bind3")
	record(true, false, "pay0", "root31", "bind1", "pay2", "bind3")
	record(true, false, "pay0", "root13", "bind1")
	record(true, false, "pay0", "root1", "bind1", "bind3")
	record(true, false, "pay0", "root1", "root1", "bind1")
	record(true, false, "pay0", "root3", "bind3")
	record(true, false, "pay0", "root1", "direct", "bind1")
	record(false, true, "pay0", "root1")
	out := "-- Observed by TestProcessorRecord on the selected node.\nimport ProcessorFixtures\n\nnamespace Ghost.Processor\n\ndef observed : List Row := [\n" +
		strings.Join(rows, ",\n") + "]\n\nend Ghost.Processor\n"
	if err := os.WriteFile(os.Getenv("GHOST_PROCESSOR_ROWS"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
