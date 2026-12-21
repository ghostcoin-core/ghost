// Compare storage in a policy, both calling accounts and both marker
// accounts after a nested call and after a journal restore.
package vm

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghosttree"
)

func TestStorageFrames(t *testing.T) {
	var rows []string
	for i, key := range []int{1, 2, 31, 127, 128, 254, 255} {
		loc := common.BigToHash(big.NewInt(int64(key)))
		for j, value := range []int{0, 1, 42, 255} {
			env := newPolicyEnv(t)
			st := env.state
			raw := func(addr common.Address) int {
				v := st.GetState(addr, loc).Big()
				if v.BitLen() > 8 {
					t.Fatal("unexpected word")
				}
				return int(v.Int64())
			}
			code := []byte{byte(PUSH1), byte(value), byte(PUSH1), byte(key), byte(SSTORE), byte(STOP)}
			inner := env.mustCreatePolicy(1, saltOf(200+i), code)
			d := env.newDepth3(500+j, false)
			coin, data := ghosttree.MarkerAccount(ghosttree.Coin), ghosttree.MarkerAccount(ghosttree.Data)
			if err := ghosttree.MarkSpent(st, ghosttree.Coin, 1, loc, 0); err != nil {
				t.Fatal(err)
			}
			if err := ghosttree.MarkSpent(st, ghosttree.Data, 1, loc, 0); err != nil {
				t.Fatal(err)
			}
			for k, addr := range []common.Address{d.top, d.middle, inner} {
				st.SetState(addr, loc, common.BigToHash(big.NewInt(int64(k+3))))
			}
			first, second := raw(coin), raw(data)
			if first != 1 || second != 1 {
				t.Fatal("marker not charged")
			}
			checkpoint := st.Snapshot()
			success, _ := d.run(2, new(frozenTracer), inner, nil)
			if !success || raw(inner) != value || raw(d.top) != 3 || raw(d.middle) != 4 || raw(coin) != 1 || raw(data) != 1 {
				t.Fatalf("unexpected frame result at key %d, value %d", key, value)
			}
			live := raw(inner)
			st.RevertToSnapshot(checkpoint)
			if raw(inner) != 5 || raw(coin) != 1 || raw(data) != 1 || raw(d.top) != 3 || raw(d.middle) != 4 {
				t.Fatal("rollback changed an earlier word")
			}
			rows = append(rows, fmt.Sprintf("(%d,%d,%d,%d,%d,%d,%d,%d)", key, value, live, raw(inner), raw(d.top), raw(d.middle), raw(coin), raw(data)))
		}
	}
	text := "-- Nested storage results from the selected node VM.\nnamespace Ghost.Writes\n\n" +
		"def frames : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [\n  " +
		strings.Join(rows, ",\n  ") + "\n]\n\nend Ghost.Writes\n"
	if err := os.WriteFile(os.Getenv("GHOST_STORES_RECORD"), []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
}
