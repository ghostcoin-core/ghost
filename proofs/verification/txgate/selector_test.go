// Compiled only as an overlay of core/vm. Observe activation, lookup and
// enumeration without executing a precompile.
package vm

import (
	"fmt"
	"math/big"
	"os"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/params/types/ctypes"
)

type observedSelectorRules struct {
	ctypes.ChainConfigurator
	block   *big.Int
	answers map[uint64]bool
	calls   []uint64
}

func selectorID(n uint64) *uint64                            { return &n }
func (*observedSelectorRules) GetEIP198Transition() *uint64  { return selectorID(198) }
func (*observedSelectorRules) GetEIP2565Transition() *uint64 { return selectorID(2565) }
func (*observedSelectorRules) GetEIP152Transition() *uint64  { return selectorID(152) }
func (r *observedSelectorRules) IsEnabled(rule func() *uint64, block *big.Int) bool {
	if block != r.block {
		panic("wrong block during selection")
	}
	id := *rule()
	r.calls = append(r.calls, id)
	return r.answers[id]
}

func TestPrecompileSelectorRecord(t *testing.T) {
	var rows []string
	cfg := new(observedSelectorRules)
	evm := &EVM{chainConfig: cfg}
	for i := range 8 {
		cfg.block = big.NewInt(int64(i) + 1)
		cfg.answers = map[uint64]bool{198: i&1 != 0, 2565: i&2 != 0, 152: i&4 != 0}
		evm.Context.BlockNumber, evm.Context.Time = cfg.block, uint64(i+100)
		cfg.calls = nil
		table := PrecompiledContractsForConfig(cfg, cfg.block, &evm.Context.Time)
		calls := slices.Clone(cfg.calls)
		cfg.calls = nil
		var warm []uint64
		for _, address := range evm.ActivePrecompiles() {
			n := address.Big()
			if !n.IsUint64() || table[address] == nil {
				t.Fatal("unknown warm address", address)
			}
			warm = append(warm, n.Uint64())
		}
		slices.Sort(warm)
		if !slices.Equal(calls, cfg.calls) || len(warm) != len(table) {
			t.Fatal("enumeration mismatch")
		}
		var hits []string
		for _, n := range []uint64{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0x51, 255} {
			cfg.calls = nil
			a := common.BigToAddress(new(big.Int).SetUint64(n))
			p, ok := evm.precompile(a)
			expected, present := table[a]
			if !slices.Equal(calls, cfg.calls) || ok != present || !reflect.DeepEqual(p, expected) {
				t.Fatalf("lookup mismatch at %d, mode %d", n, i)
			}
			var hit string
			switch c := p.(type) {
			case nil:
				hit = "none"
			case *bigModExp:
				hit = fmt.Sprintf("some (.modExp %t)", c.eip2565)
			case *blake2F:
				hit = "some .blake"
			default:
				hit = fmt.Sprintf("some (.base %d)", n)
			}
			hits = append(hits, hit)
		}
		list := func(ns []uint64) string { return strings.ReplaceAll(fmt.Sprint(ns), " ", ", ") }
		rows = append(rows, fmt.Sprintf("  ⟨%t, %t, %t, %s, %s, [%s]⟩", cfg.answers[198], cfg.answers[2565], cfg.answers[152], list(calls), list(warm), strings.Join(hits, ", ")))
	}
	code := `-- Observed in the selected node, with warm addresses sorted only for comparison.
import SelectorLayout

namespace Ghost.TxGate

structure SelectorObservation where
  enabled198 : Bool
  enabled2565 : Bool
  enabled152 : Bool
  calls : List Nat
  warm : List Nat
  hits : List (Option SelectedContract)
deriving DecidableEq, Repr

def observedSelectors : List SelectorObservation := [
` + strings.Join(rows, ",\n") + "\n]\n\nend Ghost.TxGate\n"
	if err := os.WriteFile(os.Getenv("GHOST_SELECTOR_ROWS"), []byte(code), 0600); err != nil {
		t.Fatal(err)
	}
}
