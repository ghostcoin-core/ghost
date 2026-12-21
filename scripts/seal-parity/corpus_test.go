// Reference half of check-client-seals.sh. Compile only the node's cgo
// binding and vendored library. There is no chain, network or mining loop.
package randomx

import (
	"crypto/sha512"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"testing"
)

func TestSealCorpus(t *testing.T) {
	raw, err := os.ReadFile(os.Getenv("GHOST_KEY_FIXTURE"))
	if err != nil {
		t.Fatal(err)
	}
	var pin struct{ KeyBlocks [][2]json.RawMessage }
	if err := json.Unmarshal(raw, &pin); err != nil {
		t.Fatal(err)
	}
	keys := pin.KeyBlocks
	if len(keys) < 3 {
		t.Fatal("need three adjacent epoch keys")
	}
	output, err := os.Create(os.Getenv("GHOST_SEAL_CASES"))
	if err != nil {
		t.Fatal(err)
	}
	defer output.Close()
	var previous string
	for i, row := range keys[:3] {
		var height uint64
		var keyHex string
		if json.Unmarshal(row[0], &height) != nil || height != uint64(i)*8192 || json.Unmarshal(row[1], &keyHex) != nil || keyHex == previous {
			t.Fatalf("invalid epoch key at index %d", i)
		}
		previous = keyHex
		if !t.Run(fmt.Sprintf("height-%d", height), func(t *testing.T) {
			key, err := hex.DecodeString(strings.TrimPrefix(keyHex, "0x"))
			if err != nil || len(key) != 32 {
				t.Fatal("invalid key")
			}
			cache, err := newRxCache(interpreterFlags, key)
			if err != nil {
				t.Fatal(err)
			}
			defer cache.free()
			vm, err := newRxVM(interpreterFlags, cache)
			if err != nil {
				t.Fatal(err)
			}
			defer vm.free()
			for n := range 128 {
				// The same reproducible set of 40-byte test inputs under
				// each key. No live headers or difficulty targets are used.
				message := sha512.Sum512([]byte(fmt.Sprintf("Ghost seal comparison %d", n)))
				input := message[:40]
				if n == 0 {
					clear(input)
				}
				if n == 1 {
					for j := range input {
						input[j] = 0xff
					}
				}
				reference := vm.hash(input)
				for _, part := range [][]byte{key, input, reference[:]} {
					if _, err := output.Write(part); err != nil {
						t.Fatal(err)
					}
				}
			}
		}) {
			return
		}
	}
	if err := output.Sync(); err != nil {
		t.Fatal(err)
	}
}
