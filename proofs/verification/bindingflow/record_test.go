// Compare the public root and binding path against the existing offline
// fixture. Registration uses the fixture accounts. The root verifier and
// header acceptance are supplied. No sealing or network calls are needed.
package ghostpriv_test

import (
	"encoding/json"
	"errors"
	"math/big"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/trie"
)

type flowAccount struct {
	Address, Balance, Key string
	Nonce                 uint64
	Scheme                uint16
}

type flowTransfer struct {
	From, To, Value, Cap, Tip string
	Key, Message, Hash        string
	Nonce, Gas                uint64
	Scheme                    uint16
}

type flowReceipt struct {
	Kind                     uint8
	Status, Used, Cumulative uint64
	Price                    string
}

type flowSample struct {
	Network, Limit, Used uint64
	Base, Miner, Reward  string
	Before, After        []flowAccount
	Payments             []flowTransfer
	Bindings             [][3]string
	Receipts             []flowReceipt
}

func flowAccounts(st *state.StateDB, addresses []common.Address) []flowAccount {
	rows := make([]flowAccount, len(addresses))
	for i, a := range addresses {
		rows[i] = flowAccount{a.Big().String(), st.GetBalance(a).ToBig().String(),
			types.GhostRecordedMLDSAKeyHash(st, a).Big().String(), st.GetNonce(a),
			types.GhostRecordedKeyScheme(st, a)}
	}
	return rows
}

// Include self-transfers, a recipient who later spends, the beneficiary as
// recipient, and an inactive account. The last reservation at capacity
// uses exactly the intrinsic cost. The next one must fail.
func flowBlock(t *testing.T, size int) flowSample {
	t.Helper()
	s := newPublicChain(t)
	before, err := s.chain.State()
	if err != nil {
		t.Fatal(err)
	}
	addresses := []common.Address{addrA, addrB, pubTo(1), pubMiner, addrC}
	nonces := []uint64{before.GetNonce(addrA), before.GetNonce(addrB)}
	var txs []*types.Transaction
	blocks, built := s.build(t, func(b *core.BlockGen) {
		base := b.BaseFee()
		for i := 0; i < size; i++ {
			sender := []int{0, 1, 0, 0, 1, 1}[i%6]
			from := addresses[sender]
			to := addresses[[]int{1, 2, 0, 3, 0, 1}[i%6]]
			value := big.NewInt(int64((i*17 + 3) % 71))
			inner := s.unbound(nonces[sender], to, value)
			nonces[sender]++
			inner.Gas = 42024
			if i%3 == 1 && size < 700 {
				inner.Gas += 8192
			}
			inner.GasTipCap = big.NewInt([]int64{0, 71, 23}[i%3])
			inner.GasFeeCap = new(big.Int).Add(base, big.NewInt([]int64{0, 8, 999}[i%3]))
			key := types.GhostRecordedMLDSAKeyHash(before, from)
			inner.Binding = types.NewGhostBinding(from, key, s.txHash(from, inner))
			txs = append(txs, types.NewTx(inner))
		}
		b.AddTx(rootTx(t, s.rootOf(txs...)))
		for _, tx := range txs {
			b.AddTx(tx)
		}
	})
	s.f.insert(s.chain, blocks[1:])
	block := s.chain.GetBlockByNumber(2)
	if block == nil || block.Hash() != blocks[1].Hash() || block.Hash() != s.chain.CurrentBlock().Hash() {
		t.Fatal("unexpected canonical block")
	}
	after, err := s.chain.State()
	if err != nil {
		t.Fatal(err)
	}
	actual := block.Transactions()
	receipts := s.chain.GetReceiptsByHash(block.Hash())
	if len(actual) != size+1 || len(receipts) != len(actual) || len(built[1]) != len(actual) ||
		types.DeriveSha(actual, trie.NewStackTrie(nil)) != block.TxHash() ||
		types.DeriveSha(receipts, trie.NewStackTrie(nil)) != block.ReceiptHash() ||
		types.CreateBloom(receipts) != block.Bloom() || after.IntermediateRoot(true) != block.Root() {
		t.Fatal("block commitments or record counts differ")
	}
	root, err := ghostpriv.DecodePublicRoot(actual[0].GhostPublicRootEnvelope())
	if err != nil || len(root.Bindings) != size || root.ChainID != s.f.chainID {
		t.Fatalf("public root: %v", err)
	}
	reward := s.f.engine.params.BlockReward(2).ToBig()
	result := flowSample{
		Network: root.ChainID, Limit: block.GasLimit(), Used: block.GasUsed(),
		Base: block.BaseFee().String(), Miner: block.Coinbase().Big().String(), Reward: reward.String(),
		Before: flowAccounts(before, addresses), After: flowAccounts(after, addresses),
	}
	balances := map[common.Address]*big.Int{}
	counts := map[common.Address]uint64{}
	for _, a := range addresses {
		balances[a] = before.GetBalance(a).ToBig()
		counts[a] = before.GetNonce(a)
	}
	for i, tx := range actual {
		r := receipts[i]
		if tx.Type() != r.Type || tx.Hash() != r.TxHash || r.BlockHash != block.Hash() ||
			r.TransactionIndex != uint(i) || r.Status != 1 || len(r.Logs) != 0 ||
			r.CumulativeGasUsed != uint64(i)*42024 || r.CumulativeGasUsed != built[1][i].CumulativeGasUsed {
			t.Fatalf("receipt %d differs", i)
		}
		if i == 0 {
			if r.Type != types.GhostPublicRootTxType || r.GasUsed != 0 || r.EffectiveGasPrice == nil || r.EffectiveGasPrice.Sign() != 0 {
				t.Fatal("expected a free root receipt")
			}
			result.Receipts = append(result.Receipts, flowReceipt{r.Type, r.Status, r.GasUsed, r.CumulativeGasUsed, r.EffectiveGasPrice.String()})
			continue
		}
		scheme, carried, ok := tx.GhostBinding()
		hash, hashed := tx.GhostBindingTxHash(s.f.genesis.Hash())
		listed := root.Bindings[i-1]
		if !ok || !hashed || carried != listed || r.GasUsed != 42024 || tx.To() == nil ||
			tx.ChainId().Cmp(new(big.Int).SetUint64(root.ChainID)) != 0 ||
			len(tx.Data()) != 0 || len(tx.AccessList()) != 0 || tx.Hash() != txs[i-1].Hash() ||
			hash != listed.TxHash() || ghostpriv.NodeBinding(before, carried.Account(), hash) != listed {
			t.Fatalf("payment %d differs", i)
		}
		from, to := carried.Account(), *tx.To()
		if tx.Nonce() != counts[from] {
			t.Fatalf("nonce %d differs", i)
		}
		counts[from]++
		price := new(big.Int).Add(block.BaseFee(), tx.GasTipCap())
		if cap := tx.GasFeeCap(); cap.Cmp(price) < 0 {
			price = cap
		}
		if r.EffectiveGasPrice == nil || r.EffectiveGasPrice.Cmp(price) != 0 {
			t.Fatalf("receipt %d price %v, want %v", i, r.EffectiveGasPrice, price)
		}
		gas := new(big.Int).SetUint64(r.GasUsed)
		paid := new(big.Int).Mul(price, gas)
		tip := new(big.Int).Sub(price, block.BaseFee())
		balances[from].Sub(balances[from], tx.Value())
		balances[from].Sub(balances[from], paid)
		balances[to].Add(balances[to], tx.Value())
		balances[pubMiner].Add(balances[pubMiner], tip.Mul(tip, gas))
		result.Payments = append(result.Payments, flowTransfer{
			from.Big().String(), to.Big().String(), tx.Value().String(),
			tx.GasFeeCap().String(), tx.GasTipCap().String(), carried.KeyIdentity().Big().String(),
			carried.TxHash().Big().String(), hash.Big().String(), tx.Nonce(), tx.Gas(), scheme})
		result.Bindings = append(result.Bindings, [3]string{
			listed.Account().Big().String(), listed.KeyIdentity().Big().String(), listed.TxHash().Big().String()})
		result.Receipts = append(result.Receipts, flowReceipt{r.Type, r.Status, r.GasUsed, r.CumulativeGasUsed, price.String()})
	}
	balances[pubMiner].Add(balances[pubMiner], reward)
	for _, a := range addresses {
		if after.GetNonce(a) != counts[a] || after.GetBalance(a).ToBig().Cmp(balances[a]) != 0 ||
			types.GhostRecordedKeyScheme(before, a) != types.GhostRecordedKeyScheme(after, a) ||
			types.GhostRecordedMLDSAKeyHash(before, a) != types.GhostRecordedMLDSAKeyHash(after, a) {
			t.Fatalf("account %v differs", a)
		}
	}
	if size == 713 {
		inner := s.unbound(nonces[0], addresses[2], big.NewInt(1))
		inner.Gas = 42024
		key := types.GhostRecordedMLDSAKeyHash(before, addrA)
		inner.Binding = types.NewGhostBinding(addrA, key, s.txHash(addrA, inner))
		all := append(txs, types.NewTx(inner))
		list := append([]*types.Transaction{rootTx(t, s.rootOf(all...))}, all...)
		if err := s.insertBad(t, "one beyond capacity", s.unchecked(t, list...)); !errors.Is(err, core.ErrGasLimitReached) {
			t.Fatalf("expected gas limit error, got %v", err)
		}
	}
	t.Logf("imported %d payments, %d receipts, %d of %d gas", size, len(receipts), block.GasUsed(), block.GasLimit())
	return result
}

func TestBindingFlowRows(t *testing.T) {
	useStub(t)
	var rows []flowSample
	for _, size := range []int{1, 2, 6, 9, 713} {
		rows = append(rows, flowBlock(t, size))
	}
	encoded, err := json.Marshal(rows)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(os.Getenv("GHOST_BINDING_ROWS"), encoded, 0600); err != nil {
		t.Fatal(err)
	}
}
