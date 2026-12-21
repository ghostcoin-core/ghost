// Three alternate executions from the same funded state. The test
// engine and proof verifier isolate the actual accounting operations.
package ghostpriv_test

import (
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core"
	p "github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/holiman/uint256"
)

func TestTrackedSupply(t *testing.T) {
	useStub(t)
	f := newFixture(t, 60000000, policyAlloc())
	c := testCoin("mixed stock", oneGhost)
	blocks, _ := f.generate(5, func(i int, b *core.BlockGen) {
		if i == 0 {
			b.AddTx(f.commitTx(keyA, 0, c))
			b.AddTx(f.dataCommitTx(keyA, 1, testDataFile("first stock"), reserve()))
			b.AddTx(f.dataCommitTx(keyA, 2, testDataFile("second stock"), reserve()))
		}
	})
	chain := f.newChain()
	f.insert(chain, blocks)
	miner := common.Address{0xcc}
	env, st := nextEnv(t, chain, blocks[4].Header(), miner)
	head := blocks[0].Header()
	must := func(e error) {
		t.Helper()
		if e != nil {
			t.Fatal(e)
		}
	}
	var log strings.Builder
	fmt.Fprint(&log, "namespace Ghost.Stock.Samples\n\nabbrev Row := Nat × Nat × Nat × Nat × Nat\n\n")
	beforeMiner, beforePayee := new(uint256.Int).Set(st.GetBalance(miner)), new(uint256.Int).Set(st.GetBalance(addrB))
	read := func(name string) {
		in, out := p.Totals(st)
		paid := new(uint256.Int).Sub(st.GetBalance(addrB), beforePayee)
		mined := new(uint256.Int).Sub(st.GetBalance(miner), beforeMiner)
		fmt.Fprintf(&log, "def %s : Row :=\n  (%s,%s,%s,%s,%s)\n", name, in.Dec(), out.Dec(), p.TotalEscrow(st).Dec(), paid.Dec(), mined.Dec())
	}
	fee := chainWindowFeeGas(t, chain, env.Header, p.GasPriv)
	pol := chainWindowFeeGas(t, chain, env.Header, p.GasPolicy)
	doc := chainDataFee(t, chain, env.Header)
	amount := u256(ghostAmount(1, 4))
	change := new(uint256.Int).Sub(c.value, new(uint256.Int).Add(amount, fee.Total))
	marker := testMarker("mixed stock")
	rec := testCoin("mixed change", change.ToBig())
	coin := f.newReveal(*head.CoinTreeRoot, marker, rec, addrB, amount, fee.Total)
	lock := new(uint256.Int).Sub(c.value, pol.Total)
	policy := f.newPolicyReveal(*head.CoinTreeRoot, marker, testPolicy, testPolicyHash, lock, pol.Total)
	fmt.Fprintf(&log, "def input := %s\ndef amount := %s\ndef change := %s\ndef locked := %s\n", c.value.Dec(), amount.Dec(), rec.value.Dec(), policy.Out.Dec())
	for _, a := range []struct {
		name string
		fee  p.Fee
	}{{"coin", fee}, {"doc", doc}, {"policy", pol}} {
		fmt.Fprintf(&log, "def %sFee := %s\ndef %sTip := %s\ndef %sBurn := %s\n", a.name, a.fee.Total.Dec(), a.name, a.fee.Tip.Dec(), a.name, a.fee.Burn.Dec())
	}
	read("funded")
	for _, kind := range []string{"direct", "bundled", "held"} {
		snap := st.Snapshot()
		switch kind {
		case "direct":
			must(p.ApplyReveal(st, env, stub, envelope(t, coin)))
		case "bundled":
			b := (&bundleChain{f: f}).bundle(coin)
			skipped, err := p.ApplyBundle(st, env, stub, bundleEnvelope(t, b))
			must(err)
			if len(skipped) > 0 {
				t.Fatal("unexpected skip")
			}
		case "held":
			must(p.ApplyPolicyReveal(st, env, stub, policyEnvelope(t, policy)))
		}
		read(kind)
		for i, purpose := range []byte{p.PurposeReveal, p.PurposeRevoke} {
			d := f.newDataReveal(*head.DataTreeRoot, testDataMarker(fmt.Sprintf("stock item %d", i)), purpose, common.Address{0x71}, doc.Total)
			must(p.ApplyDataReveal(st, env, stub, dataEnvelope(t, d)))
			read(fmt.Sprintf("%sDoc%d", kind, i+1))
		}
		st.RevertToSnapshot(snap)
		read(kind + "Undo")
	}
	fmt.Fprintln(&log, "\nend Ghost.Stock.Samples")
	must(os.WriteFile(os.Getenv("GHOST_STOCK_RECORD"), []byte(log.String()), 0600))
}
