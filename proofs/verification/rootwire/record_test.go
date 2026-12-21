// Run as a test overlay in the selected node, with synthetic public inputs.
package ghostpriv_test

import (
	"bytes"
	"fmt"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/types"
)

func TestRootFrameBytes(t *testing.T) {
	var out bytes.Buffer
	for i, chain := range []uint64{0, 1, 0x0102030405060708, ^uint64(0)} {
		n := i + 1
		for code, width := range []int{ghostpriv.BundleRevealPublicSize, ghostpriv.PublicBindingSize} {
			raw := make([]byte, n*width)
			for j := range raw {
				raw[j] = byte(29*j + 7*i)
			}
			var frame []byte
			if code == 0 {
				input := ghostpriv.BundleInputs{ChainID: chain, RevealVersion: ghostpriv.RevealVersion, Count: uint16(n), Reveals: string(raw)}
				frame = input.RootInputs()
			} else {
				var bindings []types.GhostBinding
				for j := 0; j < n; j++ {
					body := raw[j*width : (j+1)*width]
					bindings = append(bindings, types.NewGhostBinding(common.Address(body[:20]), common.Hash(body[20:52]), common.Hash(body[52:])))
				}
				frame = ghostpriv.NewPublicRootInputs(chain, common.Hash{}, bindings).RootInputs()
			}
			if len(frame) != ghostpriv.RootBindingSize+len(raw) || !bytes.Equal(frame[ghostpriv.RootBindingSize:], raw) {
				t.Fatal("unexpected binding layout")
			}
			fmt.Fprintf(&out, "%d %d %d %x\n", code+1, chain, n, frame)
		}
	}
	if err := os.WriteFile(os.Getenv("GHOST_ROOT_FRAMES"), out.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
}
