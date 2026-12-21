// Overlay only. Record the two native lookup indices at each insertion.
package ghosttree

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"os"
	"testing"
)

func sampleTag(n byte) LookupTag {
	var tag LookupTag
	for i := range tag {
		tag[i] = n
	}
	return tag
}

func TestWalletLookupProofs(t *testing.T) {
	tags := []byte{5, 3, 5, 255, 1, 128, 5, 3, 4, 5, 128, 9}
	var vectors, states bytes.Buffer
	for _, kind := range []Kind{Coin, Data} {
		st := newState(t)
		for n := 0; n <= len(tags); n++ {
			if n > 0 {
				if got := appendTagged(t, st, kind, 1, testLeaf(n-1), sampleTag(tags[n-1])); got != uint64(n-1) {
					t.Fatal("nonconsecutive position")
				}
			}
			root := lookupRoot(t, st, kind)
			summary := sha256.New()
			summary.Write(root[:])
			for j := 0; j <= n; j++ {
				tag, p, next, q, dest, err := LookupLeaf(st, kind, uint64(j))
				if err != nil {
					t.Fatal(err)
				}
				if tag != sampleTag(tag[0]) || next != sampleTag(next[0]) {
					t.Fatal("mixed tag bytes")
				}
				if kind == Coin {
					fmt.Fprintln(&states, n, j, tag[0], p, next[0], q, dest)
				}
			}
			for _, q := range []byte{1, 2, 3, 4, 5, 6, 8, 9, 127, 128, 129, 254, 255} {
				tag := sampleTag(q)
				w, err := LookupLowWitness(st, kind, tag)
				if err != nil || len(w) != 1332 {
					t.Fatal("low witness")
				}
				summary.Write(w)
				found := false
				for pos, b := range tags[:n] {
					if b != q {
						continue
					}
					g := uint64(pos)
					if !found && !VerifyLookupFirst(kind, root, tag, g, w) {
						t.Fatal("first witness")
					}
					found = true
					m, err := LookupMembershipWitness(st, kind, g)
					if err != nil || len(m) != 1332 || !VerifyLookupMembership(kind, root, tag, g, m) {
						t.Fatal("membership witness")
					}
					summary.Write(m)
				}
				if VerifyLookupAbsence(kind, root, tag, w) == found {
					t.Fatal("absence mismatch")
				}
			}
			fmt.Fprintf(&vectors, "%x\n", summary.Sum(nil))
		}
	}
	if err := os.WriteFile(os.Getenv("LOOKUP_OBSERVATIONS"), vectors.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(os.Getenv("LOOKUP_STATES"), states.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
}
