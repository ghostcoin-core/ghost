// Compare the example headers with the real node decoding and seal
// checks. No engine, block production, sockets or services are started.
package randomx

import (
	"encoding/hex"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/rlp"
)

func TestSpecHeaderSeal(t *testing.T) {
	check := &RandomX{caches: sharedCaches()}
	field := func(path, section, key string) string {
		t.Helper()
		data, err := os.ReadFile(filepath.Join(os.Getenv("GHOST_SPEC_DIR"), path))
		if err != nil {
			t.Fatal(err)
		}
		search := "\n[" + section + "]\n"
		if strings.Count(string(data), search) != 1 {
			t.Fatalf("ambiguous example %s", section)
		}
		_, body, _ := strings.Cut(string(data), search)
		for _, line := range strings.Split(body, "\n") {
			if value, ok := strings.CutPrefix(line, key+" = "); ok {
				return value
			}
			if !strings.Contains(line, " =") {
				break
			}
		}
		t.Fatalf("missing %s in %s", key, section)
		return ""
	}
	const seals = "08-randomx-seal.md"
	const headers = "05-trees-and-headers.md"
	for _, example := range []string{"seal-hash-genesis-example", "seal-hash-block-one-example", "sealed-example"} {
		path, name := seals, example
		if example != "sealed-example" {
			path, name = headers, field(seals, example, "header")
		}
		raw, err := hex.DecodeString(field(path, name, "rlp"))
		if err != nil {
			t.Fatal(err)
		}
		var h types.Header
		if err := rlp.DecodeBytes(raw, &h); err != nil {
			t.Fatal(err)
		}
		if got := check.SealHash(&h).Hex()[2:]; got != field(seals, example, "seal-hash") {
			t.Errorf("different seal hash for %s: got %s expected %s", example, got, field(seals, example, "seal-hash"))
		}
		if example != "sealed-example" {
			continue
		}
		keyBytes, err := hex.DecodeString(field(seals, example, "key"))
		if err != nil || len(keyBytes) != 32 {
			t.Fatal("missing key bytes")
		}
		key := common.BytesToHash(keyBytes)
		hash, err := check.powHash(&h, key)
		if err != nil {
			t.Fatal(err)
		}
		if hex.EncodeToString(hash[:]) != field(seals, example, "output") {
			t.Fatal("different example output")
		}
		if err := check.verifySeal(&h, key); err != nil || field(seals, example, "valid") != "yes" {
			t.Fatalf("example seal rejected: %v", err)
		}
	}
}
