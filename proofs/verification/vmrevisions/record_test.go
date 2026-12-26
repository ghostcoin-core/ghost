// The test overlay adds journal samples to the existing stateful tracer.
package core

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/vm"
)

type revisionTrace struct {
	*statefulTrace
	name                                                   string
	sender                                                 common.Address
	initial, charged, entering, attempted, exit, finishing string
}

var revisionRows []string

func (r *revisionTrace) observe() string {
	return r.state.CallJournalTrace(r.sender, statefulParent, statefulChild)
}

func (r *revisionTrace) CaptureStart(e *vm.EVM, from, to common.Address, create bool, input []byte, gas uint64, value *big.Int) {
	r.statefulTrace.CaptureStart(e, from, to, create, input, gas, value)
	r.sender = from
	r.initial = r.observe()
}

func (r *revisionTrace) CaptureEnter(op vm.OpCode, from, to common.Address, input []byte, gas uint64, value *big.Int) {
	r.statefulTrace.CaptureEnter(op, from, to, input, gas, value)
	r.entering = r.observe()
}

func (r *revisionTrace) CaptureState(pc uint64, op vm.OpCode, gas, cost uint64, scope *vm.ScopeContext, rData []byte, depth int, err error) {
	r.statefulTrace.CaptureState(pc, op, gas, cost, scope, rData, depth, err)
	// The last dispatch observes dynamic-gas effects, even on a failing
	// write, before the host restores the frame snapshot.
	switch {
	case depth == 2:
		r.attempted = r.observe()
	case op == vm.CALL || op == vm.STATICCALL:
		r.charged = r.observe()
	case r.exit != "":
		r.finishing = r.observe()
	}
}

func (r *revisionTrace) CaptureExit(out []byte, used uint64, err error) {
	r.statefulTrace.CaptureExit(out, used, err)
	r.exit = r.observe()
}

func (r *revisionTrace) CaptureEnd(out []byte, used uint64, err error) {
	r.statefulTrace.CaptureEnd(out, used, err)
	points := []string{r.initial, r.charged, r.entering, r.attempted, r.exit, r.finishing, r.observe()}
	for _, p := range points {
		if p == "" {
			r.t.Fatal("missing journal point")
		}
	}
	revisionRows = append(revisionRows, fmt.Sprintf("  (%q,⟨%s⟩)", r.name, strings.Join(points, ",")))
}

func TestRevisionProjection(t *testing.T) {
	revisionRows = nil
	TestVMStatefulProjection(t)
	if len(revisionRows) != 56 {
		t.Fatal("expected one journal sequence per stateful call")
	}
	names := []string{"ordinary", "writes", "childErrors", "parentErrors", "staticReads", "staticWrites", "branches"}
	src := "-- Generated from the compiled StateDB at seven points in each transaction.\nimport RevisionModel\n\nnamespace Ghost.VMRevisions\n\n"
	for i, name := range names {
		src += "def " + name + " : List (String × Series) := [\n" + strings.Join(revisionRows[8*i:8*(i+1)], ",\n") + "\n]\n\n"
	}
	src += "def samples := " + strings.Join(names, " ++ ") + "\n\nend Ghost.VMRevisions\n"
	if err := os.WriteFile(os.Getenv("GHOST_VM_REVISIONS"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d journal observations", 7*len(revisionRows))
}
