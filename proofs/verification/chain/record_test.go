// Run the state and reward helpers on a ledger trace. This isolates the
// postings from authorization, proof generation and block production.
package ghostpriv_test

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"math/big"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus/ghostrules"
	"github.com/ethereum/go-ethereum/core"
	p "github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/internal/ghostgenesis"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/params/types/genesisT"
	"github.com/ethereum/go-ethereum/triedb"
	"github.com/holiman/uint256"
)

func TestRetainedSupply(t *testing.T) {
	var output strings.Builder
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	st, err := state.New(types.EmptyRootHash, state.NewDatabase(rawdb.NewMemoryDatabase()), nil)
	must(err)
	owner, payee := common.Address{0x77}, common.Address{0x88}
	key := common.Hash{1}
	policy := common.HexToAddress("0x9152223381943abcde15171819aabbccddeef010")
	credit := func(h uint64) { st.AddBalance(payee, ghostrules.Launch30s().BlockReward(h)) }
	fmt.Fprintln(&output, "import Combined\n\nnamespace Ghost.Supply.Observed")
	fmt.Fprintln(&output, "\nabbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat")
	read := func(name string) {
		in, out := p.Totals(st)
		remain, nonce := new(uint256.Int), uint64(0)
		if slot, ok := p.ReadEscrowSlot(st, key); ok {
			if !slot.Balanced() {
				t.Fatal("unbalanced", name)
			}
			remain, nonce = slot.Remaining, slot.ActionNonce
		}
		fmt.Fprintf(&output, "\ndef %s : Row :=\n  (%s, %s, %s, %s, %s, %s, %d)\n",
			name, st.GetBalance(owner).Dec(), st.GetBalance(payee).Dec(),
			in.Dec(), out.Dec(), p.TotalEscrow(st).Dec(), remain.Dec(), nonce)
	}
	salt := [p.SaltSize]byte{7}
	st.SetBalance(owner, new(uint256.Int).AddUint64(p.DataReserve, 1000))
	read("initial")
	must(p.ApplyCommit(st, 1, owner, &p.Commit{F: common.Hash{5}, Value: uint256.NewInt(1000), Salt: &salt}))
	must(p.ApplyDataCommit(st, 1, owner, &p.DataCommit{F: common.Hash{6}, Salt: &salt}))
	credit(1)
	read("committed")
	must(p.OpenEscrowSlot(st, key, &p.EscrowSlot{Policy: policy, Out: uint256.NewInt(1000), Height: 2, Timestamp: 200}))
	must(p.PayEscrowSlot(st, 2, policy, key, payee, uint256.NewInt(125)))
	read("partialPay")
	tx := st.Snapshot()
	a := &p.Action{Marker: key, Debit: uint256.NewInt(15), ExpectedRemaining: uint256.NewInt(875)}
	fee := p.Fee{Total: uint256.NewInt(15), Burn: uint256.NewInt(7), Tip: uint256.NewInt(8)}
	env := &p.BlockEnv{Header: &types.Header{Number: big.NewInt(2), Coinbase: payee}}
	_, err = p.SettleAction(st, env, a, fee)
	must(err)
	read("settlement")
	call := st.Snapshot()
	must(p.RecommitEscrowSlot(st, 2, policy, key, common.Hash{9}, salt, uint256.NewInt(860), [p.NoteSize]byte{}))
	credit(2)
	read("replaced")
	st.RevertToSnapshot(call)
	read("innerFailure")
	st.RevertToSnapshot(tx)
	read("discarded")
	must(p.CloseEscrowSlot(st, 2, policy, key))
	credit(2)
	read("forfeited")
	root, err := st.Commit(2, true)
	must(err)
	st, err = state.New(root, st.Database(), nil)
	must(err)
	read("reloaded")
	recordGenesis(t, &output)
	recordLaunch(t, &output)
	fmt.Fprintln(&output, "\nend Ghost.Supply.Observed")
	must(os.WriteFile(os.Getenv("GHOST_SUPPLY_RECORD"), []byte(output.String()), 0600))
}

// Commit each profile to its own empty database. Read the canonical
// block, empty accounts, tree fields and private counters back.
func emptyGenesis(t *testing.T, g *genesisT.Genesis, want common.Hash) (common.Hash, string) {
	t.Helper()
	if len(g.Alloc) != 0 {
		t.Fatal("review nonempty genesis allocation")
	}
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	trie := triedb.NewDatabase(db, nil)
	defer trie.Close()
	b, err := core.CommitGenesis(g, db, trie)
	if err != nil {
		t.Fatal(err)
	}
	h := rawdb.ReadCanonicalHash(db, 0)
	if h != want || h != b.Hash() || h != rawdb.ReadHeadBlockHash(db) {
		t.Fatal("genesis identity mismatch")
	}
	saved := rawdb.ReadBlock(db, h, 0)
	if saved == nil || saved.Hash() != h || saved.Root() != types.EmptyRootHash ||
		len(saved.Transactions()) != 0 || len(saved.Uncles()) != 0 || saved.Withdrawals() != nil {
		t.Fatal("expected the empty genesis block")
	}
	st, err := state.New(saved.Root(), state.NewDatabase(db), nil)
	if err != nil {
		t.Fatal(err)
	}
	fields, err := ghosttree.ReadHeaderFields(st, 0)
	if err != nil || *fields != *ghosttree.GenesisHeaderFields() {
		t.Fatalf("empty tree state mismatch: %v", err)
	}
	header := saved.Header()
	fields.SetOn(header)
	if header.Hash() != h {
		t.Fatal("genesis header disagrees with state")
	}
	in, out := p.Totals(st)
	held := st.GetState(ghost.PrivTotalsAccount, ghosttree.Slot(p.SlotTotalEscrow))
	if err := st.Error(); err != nil {
		t.Fatal(err)
	}
	return h, fmt.Sprintf("(%s, %s, %s)", in.Dec(), out.Dec(), held.Big())
}

func recordGenesis(t *testing.T, output *strings.Builder) {
	t.Helper()
	h, totals := emptyGenesis(t, ghost.TestNetGenesis(), ghost.TestNetGenesisHash)
	params := ghost.TestNetParams()
	fmt.Fprintln(output, "\n-- Only the empty allocation is supported. The projection rejects any entry.")
	fmt.Fprintln(output, "def allocations : List (BitVec 160 × Nat) := []")
	fmt.Fprintf(output, "def genesisHash : Nat := %s\n", h.Hex())
	fmt.Fprintf(output, "def genesisTotals : Nat × Nat × Nat := %s\n", totals)
	fmt.Fprintf(output, "def testSchedule : Nat × Nat × Nat × Nat := (%d, %s, %s, %s)\n",
		params.BlockTime, params.FirstReward.Dec(), params.TailReward.Dec(), params.BlockReward(0).Dec())
}

// The fixture tests a historical crossing. It cannot enable the network.
func recordLaunch(t *testing.T, output *strings.Builder) {
	t.Helper()
	const sampleTime = 1792160678
	fixture := func(suffix string) []byte {
		t.Helper()
		s, err := os.ReadFile("../../cmd/ghost-genesis/testdata/historical." + suffix + ".hex")
		if err != nil {
			t.Fatal(err)
		}
		raw, err := hex.DecodeString(strings.Join(strings.Fields(string(s)), ""))
		if err != nil {
			t.Fatal(err)
		}
		return raw
	}
	raw := fixture("headers")
	if len(raw) != 20*80 {
		t.Fatal("expected exactly 20 Bitcoin headers")
	}
	d, err := ghostgenesis.Derive(sampleTime, raw)
	if err != nil {
		t.Fatal(err)
	}
	encoded, err := d.Encoded()
	hash := ghostgenesis.Display(d.BitcoinHash)
	if err != nil || !bytes.Equal(encoded, fixture("genesis")) || !bytes.Equal(d.Genesis.ExtraData, hash[:]) {
		t.Fatal("historical genesis differs from the reference")
	}
	h, totals := emptyGenesis(t, d.Genesis, d.Block.Hash())
	params := ghostrules.Launch30s()
	if d.Genesis.Difficulty.Cmp(params.StartDifficulty) != 0 ||
		d.Genesis.GetChainID().Cmp(new(big.Int).SetUint64(ghost.MainNetChainID)) != 0 ||
		*d.Genesis.GetNetworkID() != ghost.MainNetChainID {
		t.Fatal("unexpected launch profile")
	}
	fmt.Fprintln(output, "\n-- Historical Bitcoin headers. Time zero keeps the network disabled.")
	fmt.Fprintf(output, "def frozenTime : Nat := %d\n", ghost.MainNetLaunchTime)
	fmt.Fprintf(output, "def launchNetwork : Nat := %d\n", ghost.MainNetChainID)
	fmt.Fprintf(output, "def launchRule : Nat × Nat × Nat := (%d, %d, %d)\n",
		ghostgenesis.MedianTimeBlocks, ghostgenesis.Confirmations, ghostgenesis.GenesisOffset)
	fmt.Fprintf(output, "def launchSchedule : Nat × Nat × Nat × Nat := (%d, %s, %s, %s)\n",
		params.BlockTime, params.FirstReward.Dec(), params.TailReward.Dec(), params.BlockReward(0).Dec())
	fmt.Fprintln(output, "def launchAllocations : List (BitVec 160 × Nat) := []")
	fmt.Fprintf(output, "def launchTotals : Nat × Nat × Nat := %s\n", totals)
	fmt.Fprintf(output, "def sampleTime : Nat := %d\n", sampleTime)
	fmt.Fprintf(output, "def sampleSelection : Nat × Nat × Nat := (%d, %d, 0x%x)\n", d.BitcoinHeight, d.MedianTime, hash)
	fmt.Fprintf(output, "def sampleDepth : Nat := %d\n", d.Confirmations)
	fmt.Fprintf(output, "def sampleTimestamp : Nat := %d\n", d.Genesis.Timestamp)
	fmt.Fprintf(output, "def sampleGenesis : Nat := %s\n", h.Hex())
	// Independently calculate the input windows from the serialized headers.
	fmt.Fprintln(output, "def sampleBranch : List (Nat × Nat × Nat) := [")
	var medians []uint32
	for i := 10; i < 20; i++ {
		var times [11]uint32
		for j := range times {
			times[j] = binary.LittleEndian.Uint32(raw[(i-j)*80+68:])
		}
		slices.Sort(times[:])
		medians = append(medians, times[5])
		first := sha256.Sum256(raw[i*80 : (i+1)*80])
		id := sha256.Sum256(first[:])
		slices.Reverse(id[:])
		if i != 10 {
			fmt.Fprintln(output, ",")
		}
		fmt.Fprintf(output, "  (%d, %d, 0x%x)", 971712+i, times[5], id)
	}
	fmt.Fprintln(output, "]")
	recordCrossings(t, output, raw, medians)
}

// Compare every available confirmation depth at the second before,
// at, and just after each observed median. The output records every
// successful (prefix length, selected height) pair. All other prefixes
// must give one of the three selection refusals on this linear history.
func recordCrossings(t *testing.T, output *strings.Builder, raw []byte, medians []uint32) {
	t.Helper()
	var times []string
	for i := 0; i < len(raw); i += 80 {
		times = append(times, fmt.Sprint(binary.LittleEndian.Uint32(raw[i+68:])))
	}
	fmt.Fprintf(output, "\ndef sampleTimes : List Nat := [%s]\n", strings.Join(times, ", "))
	fmt.Fprintln(output, "def sampleCrossings : List (Nat × List (Nat × Nat)) := [")
	var rows []string
	for _, median := range medians {
		for delta := -1; delta <= 1; delta++ {
			when := uint64(int64(median) + int64(delta))
			var accepted []string
			for size := 10; size <= 20; size++ {
				got, err := ghostgenesis.Derive(when, raw[:size*80])
				if err != nil {
					if !errors.Is(err, ghostgenesis.ErrNotReached) &&
						!errors.Is(err, ghostgenesis.ErrStartsLate) &&
						!errors.Is(err, ghostgenesis.ErrTooFewConfirmations) {
						t.Fatalf("time %d, prefix %d: %v", when, size, err)
					}
					continue
				}
				i := got.BitcoinHeight - 971712
				if i < 11 || i >= size || got.Confirmations != size-i || got.MedianTime != medians[i-10] {
					t.Fatalf("inconsistent height, depth or median at time %d, prefix %d", when, size)
				}
				first := sha256.Sum256(raw[i*80 : (i+1)*80])
				if got.BitcoinHash != sha256.Sum256(first[:]) || got.Genesis.Timestamp != uint64(got.MedianTime)+6000 {
					t.Fatalf("wrong historical anchor or timestamp at time %d, prefix %d", when, size)
				}
				accepted = append(accepted, fmt.Sprintf("(%d, %d)", size, got.BitcoinHeight))
			}
			rows = append(rows, fmt.Sprintf("  (%d, [%s])", when, strings.Join(accepted, ", ")))
		}
	}
	fmt.Fprintln(output, strings.Join(rows, ",\n")+"]")
}
