package core

import (
	"bytes"
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/types/ctypes"
)

// A read trace must use both original header keys, even on a missing total.
type choiceTrace struct {
	consensus.ChainHeaderReader
	cfg          ctypes.ChainConfigurator
	headers      [2]*types.Header
	totals       [2]*big.Int
	reads, calls int
}

func (x *choiceTrace) Config() ctypes.ChainConfigurator { return x.cfg }

func (x *choiceTrace) GetTd(h common.Hash, num uint64) *big.Int {
	i := x.reads
	if i >= len(x.headers) || h != x.headers[i].Hash() || num != x.headers[i].Number.Uint64() {
		panic("unexpected difficulty read or read order")
	}
	x.reads++
	if x.totals[i] == nil {
		return nil
	}
	return new(big.Int).Set(x.totals[i])
}

type choiceSource struct {
	n     int64
	draws int
}

func (*choiceSource) Seed(int64) { panic("unexpected reseed") }
func (s *choiceSource) Int63() int64 {
	s.draws++
	if s.draws > 1 {
		panic("unexpected second sample")
	}
	return s.n
}

func choiceWork(n *big.Int) string {
	if n == nil {
		return "none"
	}
	return "some " + n.String()
}

// Preserve callback cases are absent, FF, FT, TF, TT. For each, supply
// 0.25, exactly 0.5, and 0.75 when the production code asks for a draw.
func observeChoice(t *testing.T, cfg ctypes.ChainConfigurator, td [2]*big.Int, height [2]uint64, policy int, raw int64) int {
	t.Helper()
	x := &choiceTrace{cfg: cfg, totals: td}
	for i, h := range height {
		x.headers[i] = &types.Header{Number: new(big.Int).SetUint64(h), Difficulty: big.NewInt(1), Extra: []byte{byte(i)}}
	}
	src := &choiceSource{n: raw}
	f := &ForkChoice{chain: x, rand: rand.New(src)}
	if policy >= 0 {
		f.preserve = func(h *types.Header) bool {
			i := x.calls
			if x.reads != 2 || i >= 2 || h != x.headers[i] || src.draws != 0 {
				t.Fatal("unexpected preserve order")
			}
			x.calls++
			return policy&(2>>i) != 0
		}
	}
	pick, err := f.ReorgNeeded(x.headers[0], x.headers[1])
	if x.reads != 2 || (x.calls != 0 && x.calls != 2) {
		t.Fatalf("reads %d, callbacks %d", x.reads, x.calls)
	}
	code := 0
	if err != nil {
		if pick || err.Error() != "missing td" {
			t.Fatalf("unexpected result %v, %v", pick, err)
		}
	} else if pick {
		code = 2
	} else {
		code = 1
	}
	return code + 3*(x.calls/2) + 6*src.draws
}

func TestChoiceProjection(t *testing.T) {
	cfg := ghost.TestNetGenesis().Config
	if err := ghost.CheckProfile(cfg); err != nil {
		t.Fatal(err)
	}
	if cfg.GetEthashTerminalTotalDifficulty() != nil || cfg.GetECBP1100Transition() != nil {
		t.Fatal("unexpected transition in test profile")
	}
	large := new(big.Int).Lsh(big.NewInt(1), 256)
	largeNext := new(big.Int).Add(large, big.NewInt(1))
	zero, one := big.NewInt(0), big.NewInt(1)
	work := [][2]*big.Int{{nil, nil}, {nil, one}, {one, nil}, {zero, zero}, {zero, one}, {one, zero}, {one, one}, {large, large}, {large, largeNext}, {largeNext, large}}
	heights := [][2]uint64{{0, 0}, {1, 2}, {2, 1}, {^uint64(0), ^uint64(0)}, {0, ^uint64(0)}, {^uint64(0), 0}}
	var out bytes.Buffer
	fmt.Fprintln(&out, "-- Compiled ReorgNeeded observations from record_test.go.\nimport ChoiceFixtures\n\nnamespace Ghost.Choice\n\ndef recorded : List Row := [")
	count := 0
	for _, td := range work {
		for _, h := range heights {
			if cfg.IsEnabled(cfg.GetECBP1100Transition, new(big.Int).SetUint64(h[0])) {
				t.Fatal("unexpected transition at selected height")
			}
			if count != 0 {
				fmt.Fprint(&out, ",\n")
			}
			fmt.Fprintf(&out, "  ⟨%s, %s, %d, %d, [", choiceWork(td[0]), choiceWork(td[1]), h[0], h[1])
			for policy := -1; policy < 4; policy++ {
				for k := int64(1); k <= 3; k++ {
					if policy != -1 || k != 1 {
						fmt.Fprint(&out, ", ")
					}
					fmt.Fprint(&out, observeChoice(t, cfg, td, h, policy, k<<61))
					count++
				}
			}
			fmt.Fprint(&out, "]⟩")
		}
	}
	fmt.Fprintln(&out, "]\n\nend Ghost.Choice")
	if count != 900 {
		t.Fatalf("got %d comparisons", count)
	}
	t.Logf("compared %d fork decisions", count)
	if path := os.Getenv("GHOST_CHOICE_ROWS"); path != "" {
		if err := os.WriteFile(path, out.Bytes(), 0600); err != nil {
			t.Fatal(err)
		}
	}
}
