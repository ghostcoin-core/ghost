// This file is overlaid on core of the pinned node. Replay the same
// transactions, without RPC, mining or a block reward. The draft headers
// supply a synthetic history for transaction execution.
package core

import (
	"bytes"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/ethereum/go-ethereum/trie"
	"github.com/holiman/uint256"
)

type draftTrail []*types.Header

func (d draftTrail) GetHeader(hash common.Hash, n uint64) *types.Header {
	if n >= uint64(len(d)) || d[n].Hash() != hash {
		return nil
	}
	return d[n]
}

func TestClientBearerTrail(t *testing.T) {
	for _, test := range []struct {
		name  string
		steps uint64
	}{{"transfer", 5}, {"exact", 2}} {
		t.Run(test.name, func(t *testing.T) {
			must := func(err error) {
				t.Helper()
				if err != nil {
					t.Fatal(err)
				}
			}
			read := func(file string) []byte {
				t.Helper()
				p, err := os.ReadFile(filepath.Join(os.Getenv("GHOST_BEARER_CASES"), test.name, file))
				must(err)
				return p
			}
			cfg := ghostAccountTestConfig()
			cfg.ChainID = big.NewInt(1234)
			db := state.NewDatabase(rawdb.NewMemoryDatabase())
			st, err := state.New(types.EmptyRootHash, db, nil)
			must(err)
			payer := common.BytesToAddress(read("payer"))
			opening := uint256.NewInt(1_600_000_000_000_000_000)
			st.SetBalance(payer, new(uint256.Int).Set(opening))
			var headers draftTrail
			var sent, withdrawn, outgoing uint256.Int
			var count uint64
			for n := uint64(0); n <= 4*test.steps; n++ {
				h := new(types.Header)
				raw := read(fmt.Sprintf("header-%d", n))
				must(rlp.DecodeBytes(raw, h))
				if h.Number.Uint64() != n || (n > 0 && h.ParentHash != headers[n-1].Hash()) {
					t.Fatalf("draft history at %d", n)
				}
				headers = append(headers, h)
				if n == 0 {
					continue
				}
				if n%4 == 1 {
					wire := read(fmt.Sprintf("tx-%d", n))
					tx := new(types.Transaction)
					must(tx.UnmarshalBinary(wire))
					if types.DeriveSha(types.Transactions{tx}, trie.NewStackTrie(nil)) != h.TxHash {
						t.Fatalf("transaction root at %d", n)
					}
					st.SetTxContext(tx.Hash(), 0)
					pool := new(GasPool).AddGas(h.GasLimit)
					var gas uint64
					var got *types.Receipt
					if n == 1 {
						got, err = applyTransactionWithGenesis(cfg, nil, headers[0].Hash(), &h.Coinbase, pool, st, h, tx, &gas, vm.Config{})
						must(err)
						if st.GetNonce(payer) != 1 {
							t.Fatal("wrong funding account")
						}
						sent.SetBytes(tx.Value().Bytes())
						cost := new(uint256.Int).SetUint64(gas)
						cost.Mul(cost, uint256.NewInt(1_001_000_000))
						cost.Add(cost, &sent)
						if !new(uint256.Int).Add(st.GetBalance(payer), cost).Eq(opening) {
							t.Fatal("funding debit")
						}
					} else {
						got, err = applyGhostReveal(cfg, pool, st, h, headers, headers[0].Hash(), h.Hash(), tx, &gas)
						must(err)
						if len(wire) < 191 || tx.Type() != types.GhostRevealTxType {
							t.Fatal("expected ordinary reveal")
						}
						marker := common.BytesToHash(wire[11:43])
						if !ghosttree.IsSpent(st, ghosttree.Coin, marker) {
							t.Fatal("missing spend marker")
						}
						paid := new(uint256.Int).SetBytes(wire[127:159])
						fee := new(uint256.Int).SetBytes(wire[159:191])
						withdrawn.Add(&withdrawn, paid)
						outgoing.Add(&outgoing, paid).Add(&outgoing, fee)
						if !st.GetBalance(common.BytesToAddress(bytes.Repeat([]byte{23}, 20))).Eq(&withdrawn) {
							t.Fatalf("recipient balance at %d", n)
						}
					}
					if got.Status != types.ReceiptStatusSuccessful || got.TxHash != tx.Hash() || gas != tx.Gas() || pool.Gas() != h.GasLimit-gas {
						t.Fatalf("outcome at %d", n)
					}
					data, err := got.MarshalBinary()
					must(err)
					expected := read(fmt.Sprintf("receipt-%d", n))
					if !bytes.Equal(data, expected) {
						t.Fatalf("receipt differs at %d (lengths %d, %d)", n, len(data), len(expected))
					}
					if types.DeriveSha(types.Receipts{got}, trie.NewStackTrie(nil)) != h.ReceiptHash {
						t.Fatalf("receipt root at %d", n)
					}
					count++
				}
				fields, err := ghosttree.ReadHeaderFields(st, n)
				must(err)
				if fields.CoinTreeRoot != *h.CoinTreeRoot || fields.CoinLookupRoot != *h.CoinLookupRoot || fields.CoinMarkerRoot != *h.CoinMarkerRoot || fields.LookupDigest != *h.LookupDigest {
					t.Fatalf("coin, lookup, marker or digest mismatch at %d", n)
				}
				root, err := st.Commit(n, true)
				must(err)
				st, err = state.New(root, db, nil)
				must(err)
				in, out := ghostpriv.Totals(st)
				if !in.Eq(&sent) || !out.Eq(&outgoing) {
					t.Fatalf("private counters at %d", n)
				}
			}
			if count != test.steps || !sent.Eq(&outgoing) {
				t.Fatal("private balance remains")
			}
		})
	}
}
