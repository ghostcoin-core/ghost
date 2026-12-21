// Public synthetic fixtures only. These tests exercise encoding, not proof acceptance.
package ghostpriv_test

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/holiman/uint256"
)

func groupedFixture(chain uint64, i int) *ghostpriv.Reveal {
	r := &ghostpriv.Reveal{
		Version: ghostpriv.RevealVersion, ChainID: chain,
		Out: uint256.NewInt(uint64(i + 7)), Fee: uint256.NewInt(uint64(3*i + 2)),
	}
	for j, field := range [][]byte{r.Root[:], r.Marker[:], r.Remainder[:], r.Recipient[:], r.Note[:], r.RemainderTag[:]} {
		for k := range field {
			field[k] = byte(31*i + 47*j + 3*k)
		}
	}
	binary.BigEndian.PutUint64(r.Marker[:8], uint64(i+1))
	if i%2 == 1 {
		r.Out.SetBytes(bytes.Repeat([]byte{0xff}, 12))
	}
	return r
}

// Assemble the statement in proof order directly from the envelope, independently
// of the decoder. This deliberately includes the raw note and lookup tag.
func groupedRow(raw []byte, genesis common.Hash, digest common.Hash) []byte {
	row := make([]byte, 0, 655)
	row = append(row, raw[2:10]...)
	row = append(row, raw[0:2]...)
	row = append(row, genesis[:]...)
	row = append(row, 1, 2, 2, 1, 1)
	row = append(row, raw[42:74]...)
	row = append(row, raw[10:42]...)
	row = append(row, raw[74:]...)
	return append(row, digest[:]...)
}

func TestGroupedReceiptRows(t *testing.T) {
	var observations bytes.Buffer
	genesis := common.HexToHash("0x91aabbccddeeff40253f687e7e")
	fmt.Fprintln(&observations, "namespace Ghost.Grouped")
	fmt.Fprintln(&observations, "def observations : List (Nat × Nat × Nat × Nat × Nat × Nat) := [")
	for j, n := range []int{1, 2, 8, 29, 30, 31, 32, 232, 233, 1408} {
		chain := []uint64{0, 1, 0x0102030405060708, ^uint64(0)}[j%4]
		b := &ghostpriv.Bundle{Version: ghostpriv.BundleVersion, ChainID: chain}
		for i := range n {
			b.Reveals = append(b.Reveals, groupedFixture(chain, i))
		}
		env, err := b.MarshalBinary()
		if err != nil {
			t.Fatal(err)
		}
		if len(env) != 1638413+n*586 || env[0] != 0x55 || binary.BigEndian.Uint16(env[1:3]) != 1 ||
			binary.BigEndian.Uint64(env[3:11]) != chain || int(binary.BigEndian.Uint16(env[11:13])) != n {
			t.Fatalf("envelope for %d", n)
		}
		parsed, err := ghostpriv.DecodeBundle(env)
		if err != nil {
			t.Fatal(err)
		}
		input := parsed.Inputs(chain, genesis)
		frame := input.RootInputs()
		head := append(binary.BigEndian.AppendUint64(nil, chain), 0, 2, 2)
		if input.RevealCount() != n || int(input.Count) != n || len(frame) != 11+655*n || !bytes.Equal(frame[:11], head) {
			t.Fatalf("root for %d", n)
		}
		var fees uint64
		for i, r := range b.Reveals {
			view := parsed.Reveals[i]
			if view.ChainID != chain || view.Version != 2 || view.Root != r.Root || view.Marker != r.Marker ||
				view.Remainder != r.Remainder || view.Recipient != r.Recipient || view.Note != r.Note ||
				view.RemainderTag != r.RemainderTag || !view.Out.Eq(r.Out) || !view.Fee.Eq(r.Fee) {
				t.Fatalf("body at %d of %d", i, n)
			}
			off := 1638413 + 586*i
			want := groupedRow(env[off:off+586], genesis, r.BindingDigest(chain, genesis))
			row := frame[11+i*655 : 11+(i+1)*655]
			if !bytes.Equal(row, want) || !bytes.Equal(row[:10], head[:10]) || row[43] != head[10] ||
				!bytes.Equal(row[195:219], make([]byte, 24)) || binary.BigEndian.Uint64(row[219:227]) != r.Fee.Uint64() {
				t.Fatalf("statement at %d of %d", i, n)
			}
			fees += binary.BigEndian.Uint64(row[219:227])
		}
		if j != 0 {
			fmt.Fprintln(&observations, ",")
		}
		fmt.Fprintf(&observations, "  (%d, %d, %d, %d, %d, %d)", n, len(env), len(frame), types.GhostBundleGas(n), fees, types.GhostBundleGasCapacity(30000000))
	}
	fmt.Fprintln(&observations, "]")
	fmt.Fprintln(&observations, "end Ghost.Grouped")
	if err := os.WriteFile(os.Getenv("GHOST_GROUP_ROWS"), observations.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
}
