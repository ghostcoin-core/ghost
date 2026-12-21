// Run the production child-price and current/previous fee checks against
// linked synthetic headers. Only a fee decision is under test.
package ghostpriv

import (
	"bufio"
	"fmt"
	"math/big"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus/misc/eip1559"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

type priceHistory struct {
	blocks map[uint64]*types.Header
	reads  int
}

func (hist *priceHistory) GetHeader(hash common.Hash, n uint64) *types.Header {
	hist.reads++
	h := hist.blocks[n]
	if h == nil || h.Hash() != hash {
		return nil
	}
	return h
}

func TestWalletPrices(t *testing.T) {
	file, err := os.Create(os.Getenv("GHOST_FEE_COMPARISON"))
	if err != nil {
		t.Fatal(err)
	}
	out := bufio.NewWriter(file)
	cfg := ghost.TestNetGenesis().Config
	if cfg.GetElasticityMultiplier() != 2 || cfg.GetBaseFeeChangeDenominator() != 8 || !cfg.IsEnabled(cfg.GetEIP1559Transition, big.NewInt(0)) {
		t.Fatal("unexpected child schedule")
	}
	if GasPriv != 26614792 || GasData != 26333252 || DataReserve.Dec() != "250000000000000000" {
		t.Fatal("class limits changed")
	}
	heights := []uint64{1, 2, 3, 4, 5, 6, 7, 8, 9, 5256000, 5256002, 1<<32 + 317, 1<<53 - 5}
	bases := []uint64{0, 1, 7, 8, 19999, 20000, 1000000000, 8000000000, 1<<63 - 1}
	profiles := [][2]uint64{{5000, 0}, {5000, 2499}, {5000, 2500}, {5000, 2501}, {5000, 5000}, {5001, 5001}, {30000000, 30000000}}
	cases := 0
	for _, h := range heights {
		start := WindowStart(h)
		first := start
		if start != 0 {
			first -= 4
		}
		for _, base := range bases {
			for _, profile := range profiles {
				limit, used := profile[0], profile[1]
				hist := &priceHistory{blocks: make(map[uint64]*types.Header)}
				var head *types.Header
				for at := first; at <= h; at++ {
					b := new(big.Int).SetUint64(base)
					if at == h {
						b = eip1559.CalcBaseFee(cfg, head)
					} else if at+1 < h && at < start {
						b.Add(b, big.NewInt(400))
					} else if at+1 < h && used == 0 {
						b.Div(b, big.NewInt(2))
					}
					block := &types.Header{Number: new(big.Int).SetUint64(at), BaseFee: b, GasLimit: limit, GasUsed: used, Difficulty: big.NewInt(1)}
					if head != nil {
						block.ParentHash = head.Hash()
					}
					hist.blocks[at] = block
					head = block
				}
				env := BlockEnv{Header: head, Chain: hist}
				current := hist.blocks[start].BaseFee
				prior := hist.blocks[first].BaseFee
				for _, gas := range []uint64{GasPriv, GasData} {
					quote, err := WindowFeeGas(current, gas)
					if err != nil {
						t.Fatal(err)
					}
					old, err := WindowFeeGas(prior, gas)
					if err != nil {
						t.Fatal(err)
					}
					near := new(uint256.Int).AddUint64(quote.Total, 1)
					for _, paid := range []*uint256.Int{quote.Total, old.Total, near} {
						hist.reads = 0
						split, err := env.windowFee(paid, gas)
						if hist.reads > 7 {
							t.Fatal("more than seven ancestors")
						}
						if err == nil && !split.Total.Eq(paid) {
							t.Fatal("mismatch")
						}
						ok := err == nil && (gas != GasData || !paid.Gt(DataReserve))
						fmt.Fprintln(out, h, limit, used, base, head.BaseFee, current, prior, gas, quote.Total.Dec(), paid.Dec(), ok, hist.reads)
						cases++
					}
				}
			}
		}
	}
	if err := out.Flush(); err != nil {
		t.Fatal(err)
	}
	if err := file.Close(); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d window decisions", cases)
}
