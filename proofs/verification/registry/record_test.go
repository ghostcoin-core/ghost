// Compiled only in a test overlay of the selected node.
package ghostpriv_test

import (
	"encoding/binary"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/ghost"
)

type registryRead struct {
	account common.Address
	scheme  uint16
	key     byte
}

func (s registryRead) GetState(addr common.Address, k common.Hash) common.Hash {
	if addr != types.GhostKeyRegistryAccount {
		panic("wrong registry")
	}
	var out common.Hash
	switch k {
	case types.GhostKeySchemeKey(s.account):
		binary.BigEndian.PutUint16(out[30:], s.scheme)
	case types.GhostMLDSAKeyHashKey(s.account):
		out[31] = s.key
	default:
		panic("unrecognized lookup")
	}
	return out
}

func registryCheck(t *testing.T, s registryRead, declared uint16, key, msg byte, n uint64) bool {
	var carriedKey, carriedHash, computed, stored common.Hash
	carriedKey[31], carriedHash[31], computed[31], stored[31] = key, msg, 33, s.key
	binding := types.NewGhostBinding(s.account, carriedKey, carriedHash)
	node, scheme, err := ghostpriv.CheckBindingForBlock(s, declared, binding, computed, n)
	if node != types.NewGhostBinding(s.account, stored, computed) {
		t.Fatal("wrong node binding")
	}
	if err != nil {
		return false
	}
	if scheme != s.scheme || node != binding {
		t.Fatal("wrong successful result")
	}
	return true
}

func TestRegistryRows(t *testing.T) {
	var rows []string
	var account common.Address
	account[19] = 41
	old := ghost.SetMLRescueHeight(nil)
	defer old()
	checks := 0
	for code := 0; code <= 65535; code++ {
		c := uint16(code)
		if registryCheck(t, registryRead{account, c, 7}, c, 7, 33, 0) != (code == 1 || code == 3) {
			t.Fatalf("scheme %d", code)
		}
		checks++
		for _, s := range []uint16{1, 3} {
			if registryCheck(t, registryRead{account, s, 7}, c, 7, 33, 0) != (s == c) {
				t.Fatalf("declared %d for %d", code, s)
			}
			checks++
		}
	}
	end := uint64(100)
	restore := ghost.SetMLRescueHeight(&end)
	defer restore()
	for _, n := range []uint64{99, 100, 101, ^uint64(0)} {
		for _, s := range []uint16{0, 1, 2, 3, 65535} {
			for _, d := range []uint16{1, 3} {
				for _, pair := range [][3]byte{{7, 7, 33}, {0, 0, 33}, {7, 9, 33}, {7, 7, 34}, {7, 0, 33}} {
					a, b, m := pair[0], pair[1], pair[2]
					ok := registryCheck(t, registryRead{account, s, a}, d, b, m, n)
					rows = append(rows, fmt.Sprintf("  (%d, ⟨⟨41,%d,%d⟩,33,%d,%d,%d⟩, %t)", n, b, m, a, s, d, ok))
				}
			}
		}
	}
	text := fmt.Sprintf("-- Generated from the node's binding checks.\nimport LiveBinding\n\nnamespace Ghost.Registry\n\ndef checkedSchemes : Nat := %d\n\ndef decisions : List (Nat × Payment × Bool) := [\n%s]\n\nend Ghost.Registry\n", checks, strings.Join(rows, ",\n"))
	if err := os.WriteFile(os.Getenv("GHOST_BINDING_ROWS"), []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
}
