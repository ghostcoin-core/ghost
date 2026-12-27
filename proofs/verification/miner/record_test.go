// Compiled only in a test overlay of the selected node.
// Exercises real miner candidate rollback, miner-vs-import parity, and
// beneficiary frozen-policy coinbase exclusion. Also sample the worker holds.
package miner

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus/ethash"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghostpriv/ghostprivtest"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/txpool"
	"github.com/ethereum/go-ethereum/core/txpool/ghostpool"
	"github.com/ethereum/go-ethereum/core/txpool/legacypool"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/event"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/types/ctypes"
	"github.com/ethereum/go-ethereum/params/types/genesisT"
	"github.com/ethereum/go-ethereum/params/types/goethereum"
	"github.com/ethereum/go-ethereum/params/vars"
	"github.com/ethereum/go-ethereum/trie"
	"github.com/holiman/uint256"
)

func minerPolicyDeployCode(runtime []byte) []byte {
	n := len(runtime)
	return append([]byte{
		byte(vm.PUSH2), byte(n >> 8), byte(n),
		byte(vm.PUSH2), 0, 15,
		byte(vm.PUSH1), 0, byte(vm.CODECOPY),
		byte(vm.PUSH2), byte(n >> 8), byte(n),
		byte(vm.PUSH1), 0, byte(vm.RETURN),
	}, runtime...)
}

func makeMinerReveal(t *testing.T, chainID uint64, genesisHash, coinRoot common.Hash, baseFee *big.Int, markerSeed string, badProof bool) *types.Transaction {
	t.Helper()
	fee, err := ghostpriv.WindowFee(baseFee)
	if err != nil {
		t.Fatal(err)
	}
	r := &ghostpriv.Reveal{
		Version:      ghostpriv.RevealVersion,
		RemainderTag: [16]byte{0x7a, 0x02},
		ChainID:      chainID,
		Marker:       ghosttree.K("ghost/miner-verify-marker", []byte(markerSeed)),
		Root:         coinRoot,
		Remainder:    ghosttree.K("ghost/miner-verify-rem", []byte(markerSeed)),
		Recipient:    common.Address{0x52, 0x45, 0x57},
		Out:          uint256.NewInt(1_000_000),
		Fee:          fee.Total,
	}
	proof := ghostprivtest.Proof(r.BindingDigest(chainID, genesisHash))
	if badProof {
		proof[0] ^= 0xff
	}
	r.Proof = proof
	envelope, err := r.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	tx, err := types.NewGhostRevealTx(envelope)
	if err != nil {
		t.Fatal(err)
	}
	return tx
}

func makeMinerBundle(t *testing.T, chainID uint64, genesisHash, coinRoot common.Hash, baseFee *big.Int, seed string, badProof bool) *types.Transaction {
	t.Helper()
	fee, err := ghostpriv.WindowFee(baseFee)
	if err != nil {
		t.Fatal(err)
	}
	r := &ghostpriv.Reveal{
		Version:      ghostpriv.RevealVersion,
		RemainderTag: [16]byte{0x7a, 0x03},
		ChainID:      chainID,
		Marker:       ghosttree.K("ghost/miner-verify-bmarker", []byte(seed)),
		Root:         coinRoot,
		Remainder:    ghosttree.K("ghost/miner-verify-brem", []byte(seed)),
		Recipient:    common.Address{0x52, 0x45, 0x58},
		Out:          uint256.NewInt(500_000),
		Fee:          fee.Total,
	}
	bundle := &ghostpriv.Bundle{
		Version: ghostpriv.BundleVersion,
		ChainID: chainID,
		Reveals: []*ghostpriv.Reveal{r},
	}
	proof := ghostprivtest.BundleProof(bundle.Inputs(chainID, genesisHash).Binding)
	if badProof {
		proof[0] ^= 0xff
	}
	bundle.Proof = proof
	benv, err := bundle.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	btx, err := types.NewGhostBundleTx(benv)
	if err != nil {
		t.Fatal(err)
	}
	return btx
}

// Capture the actual worker checks for each combination of missing and
// reported status. No worker is started and no block is produced.
func observedMiningHolds() string {
	var rows []string
	for _, cfg := range []ctypes.ChainConfigurator{
		ghost.MainNetConfig(), ghost.TestNetGenesis().Config,
		ghost.InternalNetGenesis().Config,
		&goethereum.ChainConfig{ChainID: new(big.Int).SetUint64(ghost.DeveloperChainID)},
	} {
		for _, peers := range []int{-1, 0, 1, 3} {
			for _, sync := range []int{-1, 0, 1} {
				w := &worker{chainConfig: cfg}
				count, pending := "none", "none"
				if peers >= 0 {
					w.setPeerCount(func() int { return peers })
					count = fmt.Sprintf("some %d", peers)
				}
				if sync >= 0 {
					w.setSyncPending(func() bool { return sync == 1 })
					pending = fmt.Sprintf("some %t", sync == 1)
				}
				rows = append(rows, fmt.Sprintf("  (%d, %s, %s, %t, %t, %t)",
					cfg.GetChainID().Uint64(), count, pending,
					w.waitingForPeers(), w.waitingForSync(), w.heldBack()))
			}
		}
	}
	return "def observedMiningHolds : List (Nat × Option Nat × Option Bool × Bool × Bool × Bool) := [\n" +
		strings.Join(rows, ",\n") + "\n]\n\n"
}

func TestMinerVerificationRows(t *testing.T) {
	t.Cleanup(ghostpriv.SetVerifier(ghostprivtest.Verifier{}))

	var (
		gspec       = ghost.InternalNetGenesis()
		engine      = ethash.NewFullFaker()
		oneGhost    = new(big.Int).Exp(big.NewInt(10), big.NewInt(18), nil)
		chainID     = gspec.Config.GetChainID()
		poorKey, _, poorAddr = testAccount(3)
	)
	gspec.Alloc = genesisT.GenesisAlloc{
		testBankAddress: {Balance: new(big.Int).Mul(oneGhost, big.NewInt(100))},
		poorAddr:        {Balance: big.NewInt(100)},
	}
	genesisHash := core.GenesisToBlock(gspec, nil).Hash()
	signBank := func(nonce uint64, to common.Address, value *big.Int, data []byte, gas uint64) *types.Transaction {
		return signTestTx(gspec.Config, genesisHash, testBankAccountKey, &types.GhostAccountTx{
			Nonce:     nonce,
			GasTipCap: big.NewInt(vars.InitialBaseFee),
			GasFeeCap: big.NewInt(100 * vars.InitialBaseFee),
			Gas:       gas,
			To:        &to,
			Value:     value,
			Data:      data,
		})
	}
	signPoor := func(nonce uint64, gas uint64) *types.Transaction {
		return signTestTx(gspec.Config, genesisHash, poorKey, &types.GhostAccountTx{
			Nonce:     nonce,
			GasTipCap: big.NewInt(vars.InitialBaseFee),
			GasFeeCap: big.NewInt(100 * vars.InitialBaseFee),
			Gas:       gas,
			To:        &testUserAddress,
			Value:     big.NewInt(1),
		})
	}
	commitData, err := ghostpriv.SaltedCommitData(
		ghosttree.K("ghost/miner-verify-coin", []byte("seed")),
		make([]byte, ghostpriv.SaltSize),
		make([]byte, ghostpriv.NoteSize),
	)
	if err != nil {
		t.Fatal(err)
	}
	commitTx := signBank(0, ghost.CommitEntryAddress, oneGhost, commitData, 60_000+testAccountGas+ghost.CommitExecutionGas)
	_, baseBlocks, _ := core.GenerateChainWithGenesis(gspec, engine, 1, func(i int, b *core.BlockGen) {
		b.SetCoinbase(testUserAddress)
		b.AddTx(commitTx)
	})

	db := rawdb.NewMemoryDatabase()
	chain, err := core.NewBlockChain(db, &core.CacheConfig{TrieDirtyDisabled: true}, gspec, nil, engine, vm.Config{}, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer chain.Stop()
	if _, err := chain.InsertChain(baseBlocks); err != nil {
		t.Fatal(err)
	}
	genesis := chain.Genesis()
	parent := chain.GetBlockByNumber(1)
	transferGas := vars.TxGas + testAccountGas
	badLegacyTx := types.NewTx(&types.LegacyTx{
		Nonce:    1,
		GasPrice: big.NewInt(vars.InitialBaseFee),
		Gas:      vars.TxGas,
		To:       &testUserAddress,
		Value:    big.NewInt(1),
	})

	type candidate struct {
		kind uint8 // 0=account, 1=reveal, 2=legacy
		tx   *types.Transaction
	}
	type scenario struct {
		id         int
		candidates []candidate
	}
	validRev := makeMinerReveal(t, chainID.Uint64(), genesis.Hash(), *genesis.Header().CoinTreeRoot, genesis.BaseFee(), "ok-1", false)
	badRev := makeMinerReveal(t, chainID.Uint64(), genesis.Hash(), *genesis.Header().CoinTreeRoot, genesis.BaseFee(), "bad-1", true)
	validBundle := makeMinerBundle(t, chainID.Uint64(), genesis.Hash(), *genesis.Header().CoinTreeRoot, genesis.BaseFee(), "ok-b1", false)
	badBundle := makeMinerBundle(t, chainID.Uint64(), genesis.Hash(), *genesis.Header().CoinTreeRoot, genesis.BaseFee(), "bad-b1", true)
	hugeGasTx := signBank(1, testUserAddress, big.NewInt(1000), nil, ghost.InternalNetGasLimit+1000)

	scenarios := []scenario{
		{id: 0, candidates: nil},
		{id: 1, candidates: []candidate{
			{0, signBank(1, testUserAddress, big.NewInt(1000), nil, transferGas)},
			{0, signBank(2, testUserAddress, big.NewInt(2000), nil, transferGas)},
		}},
		{id: 2, candidates: []candidate{
			{0, signBank(9, testUserAddress, big.NewInt(1000), nil, transferGas)}, // nonce too high
			{0, signBank(0, testUserAddress, big.NewInt(1000), nil, transferGas)}, // nonce too low
			{0, signPoor(0, transferGas)},                                         // insufficient funds
			{0, signBank(1, testUserAddress, big.NewInt(1000), nil, transferGas)}, // valid
		}},
		{id: 3, candidates: []candidate{
			{0, signBank(1, testUserAddress, big.NewInt(1000), nil, transferGas)}, // valid
			{1, badRev},                                                           // fails in applyReveal after SubGas
			{0, signBank(2, testUserAddress, big.NewInt(1500), nil, transferGas)}, // valid
			{2, badLegacyTx},                                                      // unsupported tx type
		}},
		{id: 4, candidates: []candidate{
			{1, validRev},                                                         // valid reveal
			{1, validRev},                                                         // fails SubGas overflow
			{0, signBank(1, testUserAddress, big.NewInt(500), nil, transferGas)},  // valid account tx
		}},
		{id: 5, candidates: []candidate{
			{1, validRev},                                                         // valid reveal
			{0, hugeGasTx},                                                        // exceeds block gas pool
			{0, signBank(1, testUserAddress, big.NewInt(750), nil, transferGas)},  // valid account tx
		}},
		{id: 6, candidates: []candidate{
			{3, badBundle},                                                        // fails in ApplyGhostBundleForPacking after SubGas
			{3, validBundle},                                                      // valid bundle (packing vs consensus parity)
			{0, signBank(1, testUserAddress, big.NewInt(900), nil, transferGas)},  // valid account tx
		}},
	}

	var rollbackRows []string
	var parityRows []string

	for _, sc := range scenarios {
		gPool := ghostpool.New(chain)
		pool, err := txpool.New(testTxPoolConfig.PriceLimit, chain, []txpool.SubPool{legacypool.New(testTxPoolConfig, chain), gPool})
		if err != nil {
			t.Fatal(err)
		}
		backend := &testWorkerBackend{db: db, chain: chain, txPool: pool, genesis: gspec}
		cfg := *testConfig
		cfg.GasCeil = ghost.InternalNetGasLimit
		w := newWorker(&cfg, gspec.Config, engine, backend, new(event.TypeMux), nil, false)

		env, err := w.prepareWork(&generateParams{
			timestamp: parent.Time() + 10,
			coinbase:  testUserAddress,
		})
		if err != nil {
			t.Fatal(err)
		}
		env.gasPool = new(core.GasPool).AddGas(env.header.GasLimit)
		gasLimit := env.header.GasLimit
		accepted, failed := 0, 0

		for idx, c := range sc.candidates {
			preRoot := env.state.Copy().IntermediateRoot(true)
			preGasPool := env.gasPool.Gas()
			preGasUsed := env.header.GasUsed
			preTxs := len(env.txs)
			preReceipts := len(env.receipts)

			env.state.SetTxContext(c.tx.Hash(), env.tcount)
			_, txErr := w.commitTransaction(env, c.tx)

			postRoot := env.state.Copy().IntermediateRoot(true)
			postGasPool := env.gasPool.Gas()
			postGasUsed := env.header.GasUsed
			postTxs := len(env.txs)
			postReceipts := len(env.receipts)

			if txErr != nil {
				failed++
				rootEq := preRoot == postRoot
				txEq := preTxs == postTxs
				rcptEq := preReceipts == postReceipts
				if !rootEq || preGasPool != postGasPool || preGasUsed != postGasUsed || !txEq || !rcptEq {
					t.Fatalf("scenario %d step %d rollback drift: rootEq=%t gp=%d->%d used=%d->%d txs=%d->%d rcpts=%d->%d",
						sc.id, idx, rootEq, preGasPool, postGasPool, preGasUsed, postGasUsed, preTxs, postTxs, preReceipts, postReceipts)
				}
				rollbackRows = append(rollbackRows, fmt.Sprintf(
					"  ⟨%d, %d, %d, %d, %d, %d, %d, %t, %t, %t⟩",
					sc.id, idx, c.kind, preGasPool, postGasPool, preGasUsed, postGasUsed, rootEq, txEq, rcptEq,
				))
			} else {
				accepted++
				env.tcount++
			}
		}

		minerGasUsed := env.header.GasUsed
		minerGasPool := env.gasPool.Gas()
		minerRcpts := len(env.receipts)

		block, err := engine.FinalizeAndAssemble(chain, env.header, env.state, env.txs, env.unclelist(), env.receipts, nil)
		if err != nil {
			t.Fatalf("scenario %d assemble: %v", sc.id, err)
		}
		minerFinalRoot := block.Root()
		minerRcptRoot := block.ReceiptHash()

		importState, err := chain.StateAt(parent.Root())
		if err != nil {
			t.Fatal(err)
		}
		importReceipts, _, importGasUsed, procErr := chain.Processor().Process(block, importState, vm.Config{})
		if procErr != nil {
			t.Fatalf("scenario %d import Process failed: %v", sc.id, procErr)
		}
		valErr := chain.Validator().ValidateState(block, importState, importReceipts, importGasUsed)
		if valErr != nil {
			t.Fatalf("scenario %d import ValidateState failed: %v", sc.id, valErr)
		}
		importFinalRoot := importState.Copy().IntermediateRoot(true)
		importRcptRoot := types.DeriveSha(importReceipts, trie.NewStackTrie(nil))
		importGasPool := block.GasLimit() - importGasUsed

		stateMatch := minerFinalRoot == importFinalRoot
		rcptMatch := minerRcptRoot == importRcptRoot
		valOK := procErr == nil && valErr == nil
		if !stateMatch || !rcptMatch || minerGasUsed != importGasUsed || minerGasPool != importGasPool || minerRcpts != len(importReceipts) || minerGasPool+minerGasUsed != gasLimit {
			t.Fatalf("scenario %d parity mismatch", sc.id)
		}
		parityRows = append(parityRows, fmt.Sprintf(
			"  ⟨%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %t, %t, %t⟩",
			sc.id, len(sc.candidates), accepted, failed, gasLimit,
			minerGasUsed, importGasUsed, minerGasPool, importGasPool,
			minerRcpts, len(importReceipts), stateMatch, rcptMatch, valOK,
		))

		env.discard()
		w.close()
		pool.Close()
	}

	// Part B: Beneficiary frozen-policy coinbase exclusion trials.
	policyRuntime := []byte{
		byte(vm.PUSH1), 0, byte(vm.CALLDATALOAD), byte(vm.PUSH1), 0, byte(vm.MSTORE),
		byte(vm.PUSH1), 32, byte(vm.PUSH1), 0, byte(vm.RETURN),
	}
	initCode := minerPolicyDeployCode(policyRuntime)
	salt := common.BigToHash(common.Big1)
	policyAddr := ghost.PolicyAddress(salt, crypto.Keccak256Hash(initCode))
	factory := ghost.PolicyFactoryAddress
	tip := big.NewInt(1_000_000_000)

	makeCreateTx := func(cfg *genesisT.Genesis, genHash common.Hash, b *core.BlockGen) *types.Transaction {
		return signTestTx(cfg.Config, genHash, testBankAccountKey, &types.GhostAccountTx{
			Nonce:     b.TxNonce(testBankAddress),
			GasTipCap: tip,
			GasFeeCap: new(big.Int).Add(b.BaseFee(), tip),
			Gas:       500_000 + testAccountGas,
			To:        &factory,
			Value:     new(big.Int),
			Data:      append(salt.Bytes(), initCode...),
		})
	}

	var policyRows []string
	// Case 0 & 1: ordinary coinbase deploys policy (accepted), then pre-existing policy as coinbase (rejected with ErrPolicyCoinbase).
	{
		pspec := ghost.InternalNetGenesis()
		var pgen common.Hash
		_, blocks, _ := core.GenerateChainWithGenesis(pspec, engine, 3, func(i int, b *core.BlockGen) {
			switch i {
			case 0:
				pgen = b.PrevBlock(-1).Hash()
				b.SetCoinbase(testBankAddress)
			case 1:
				b.SetCoinbase(testUserAddress)
				b.AddTx(makeCreateTx(pspec, pgen, b))
			case 2:
				b.SetCoinbase(policyAddr)
			}
		})
		pchain, err := core.NewBlockChain(rawdb.NewMemoryDatabase(), nil, pspec, nil, engine, vm.Config{}, nil, nil)
		if err != nil {
			t.Fatal(err)
		}
		defer pchain.Stop()
		if _, err := pchain.InsertChain(blocks[:1]); err != nil {
			t.Fatal(err)
		}
		_, errDeploy := pchain.InsertChain(blocks[1:2])
		if errDeploy != nil {
			t.Fatalf("deploy block with ordinary coinbase failed: %v", errDeploy)
		}
		st, err := pchain.State()
		if err != nil {
			t.Fatal(err)
		}
		registered := ghost.IsRegisteredPolicy(st, policyAddr)
		if !registered {
			t.Fatal("policy not registered after deploy")
		}
		policyRows = append(policyRows, fmt.Sprintf("  ⟨0, false, false, %t, %t⟩", errDeploy == nil, false))

		_, errPre := pchain.InsertChain(blocks[2:3])
		isPolicyErr := errors.Is(errPre, core.ErrPolicyCoinbase)
		if !isPolicyErr {
			t.Fatalf("pre-existing policy coinbase: got %v, want ErrPolicyCoinbase", errPre)
		}
		policyRows = append(policyRows, fmt.Sprintf("  ⟨1, true, false, %t, %t⟩", errPre == nil, isPolicyErr))
	}

	// Case 2: freshly created same-block policy as coinbase (rejected with ErrPolicyCoinbase).
	{
		pspec := ghost.InternalNetGenesis()
		var pgen common.Hash
		_, blocks, _ := core.GenerateChainWithGenesis(pspec, engine, 2, func(i int, b *core.BlockGen) {
			switch i {
			case 0:
				pgen = b.PrevBlock(-1).Hash()
				b.SetCoinbase(testBankAddress)
			case 1:
				b.SetCoinbase(policyAddr)
				b.AddTx(makeCreateTx(pspec, pgen, b))
			}
		})
		pchain, err := core.NewBlockChain(rawdb.NewMemoryDatabase(), nil, pspec, nil, engine, vm.Config{}, nil, nil)
		if err != nil {
			t.Fatal(err)
		}
		defer pchain.Stop()
		if _, err := pchain.InsertChain(blocks[:1]); err != nil {
			t.Fatal(err)
		}
		_, errFresh := pchain.InsertChain(blocks[1:2])
		isPolicyErr := errors.Is(errFresh, core.ErrPolicyCoinbase)
		if !isPolicyErr {
			t.Fatalf("same-block policy coinbase: got %v, want ErrPolicyCoinbase", errFresh)
		}
		policyRows = append(policyRows, fmt.Sprintf("  ⟨2, false, true, %t, %t⟩", errFresh == nil, isPolicyErr))
	}

	out := "-- Observed miner rollback, import parity and policy-coinbase rows from the selected node.\n" +
		"namespace Ghost.Miner\n\n" +
		"structure RollbackRow where\n" +
		"  scenario : Nat\n" +
		"  step : Nat\n" +
		"  txKind : Nat\n" +
		"  preGasPool : Nat\n" +
		"  postGasPool : Nat\n" +
		"  preGasUsed : Nat\n" +
		"  postGasUsed : Nat\n" +
		"  rootPreserved : Bool\n" +
		"  txsPreserved : Bool\n" +
		"  receiptsPreserved : Bool\n" +
		"  deriving DecidableEq, Repr\n\n" +
		"structure ParityRow where\n" +
		"  scenario : Nat\n" +
		"  candidates : Nat\n" +
		"  accepted : Nat\n" +
		"  failed : Nat\n" +
		"  gasLimit : Nat\n" +
		"  minerGasUsed : Nat\n" +
		"  importGasUsed : Nat\n" +
		"  minerGasPool : Nat\n" +
		"  importGasPool : Nat\n" +
		"  minerReceipts : Nat\n" +
		"  importReceipts : Nat\n" +
		"  stateRootMatch : Bool\n" +
		"  receiptRootMatch : Bool\n" +
		"  validatePassed : Bool\n" +
		"  deriving DecidableEq, Repr\n\n" +
		"structure PolicyCoinbaseRow where\n" +
		"  caseId : Nat\n" +
		"  preExistingPolicy : Bool\n" +
		"  createdInBlock : Bool\n" +
		"  blockAccepted : Bool\n" +
		"  errPolicyCoinbase : Bool\n" +
		"  deriving DecidableEq, Repr\n\n" +
		"def observedRollbacks : List RollbackRow := [\n" + strings.Join(rollbackRows, ",\n") + "\n]\n\n" +
		"def observedParity : List ParityRow := [\n" + strings.Join(parityRows, ",\n") + "\n]\n\n" +
		"def observedPolicyCoinbase : List PolicyCoinbaseRow := [\n" + strings.Join(policyRows, ",\n") + "\n]\n\n" +
		observedMiningHolds() + "end Ghost.Miner\n"

	if err := os.WriteFile(os.Getenv("GHOST_MINER_RECORD"), []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
