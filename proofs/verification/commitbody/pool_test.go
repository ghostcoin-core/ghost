// Isolate the ValidateCommit body gate. Unsigned transactions exercise\n// no signature, fee or account validation.
package txpool

import (
	"errors"
	"math/big"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/types"
)

func TestCommitBody(t *testing.T) {
	var results []string
	for i, r := range bodyInputs(t) {
		call := func(to *common.Address) error {
			return ValidateCommit(types.NewTx(&types.GhostAccountTx{ChainID: big.NewInt(1), To: to, Value: r.value(), Data: r.Wire}))
		}
		if call(nil) != nil || call(&common.Address{0x81}) != nil {
			t.Fatalf("row %d outside gate", i)
		}
		err := call(r.destination())
		if err != nil && !errors.Is(err, ErrInvalidCommit) {
			t.Fatalf("row %d missing wrapper", i)
		}
		results = append(results, bodyVerdict(t, err))
	}
	bodyResult(t, "pool", results)
}
