// Compiled under core and core/txpool with the package declaration adjusted.
// The file contains only synthetic public inputs and normalized outcomes.
package core

import (
	"encoding/json"
	"errors"
	"math/big"
	"os"
	"path/filepath"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/params/ghost"
)

type bodyRow struct {
	Kind, Value                                   string
	Seed, Change                                  int
	Fingerprint, Salt, Note, Tag, Canonical, Wire []byte
}

func (r bodyRow) value() *big.Int {
	if r.Value == "nil" {
		return nil
	}
	n, ok := new(big.Int).SetString(r.Value, 10)
	if !ok {
		panic("bad fixture amount")
	}
	return n
}

func (r bodyRow) destination() *common.Address {
	if r.Kind == "coinV2" {
		return &ghost.CommitEntryAddress
	}
	if r.Kind == "dataV2" {
		return &ghost.DataCommitEntryAddress
	}
	panic("bad fixture kind")
}

func bodyInputs(t *testing.T) []bodyRow {
	t.Helper()
	file, err := os.ReadFile(filepath.Join(os.Getenv("COMMIT_BODY_WORK"), "cases.json"))
	if err != nil {
		t.Fatal(err)
	}
	var cases []bodyRow
	if err := json.Unmarshal(file, &cases); err != nil || len(cases) == 0 {
		t.Fatal("bad public fixtures", err)
	}
	return cases
}

func bodyVerdict(t *testing.T, err error) string {
	t.Helper()
	switch {
	case err == nil:
		return "ok"
	case errors.Is(err, ghostpriv.ErrCommitData):
		return "frame"
	case errors.Is(err, ghostpriv.ErrCommitZeroF):
		return "zeroF"
	case errors.Is(err, ghostpriv.ErrCommitLookupTag):
		return "zeroTag"
	case errors.Is(err, ghostpriv.ErrCommitAmount):
		return "amount"
	case errors.Is(err, ghostpriv.ErrDataCommitValue):
		return "reserve"
	default:
		t.Fatal("unexpected parser result", err)
		return ""
	}
}

func bodyResult(t *testing.T, name string, value any) {
	t.Helper()
	raw, err := json.Marshal(value)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(os.Getenv("COMMIT_BODY_WORK"), name+".json"), raw, 0600); err != nil {
		t.Fatal(err)
	}
}
