// Observe the pinned offline tool. This file is overlaid only on its tests.
package main

import (
	"crypto/sha256"
	"fmt"
	"os"
	"strings"
	"testing"
	"time"
)

func TestReleaseObservations(t *testing.T) {
	var rows strings.Builder
	for _, parts := range [][3]int{{0, 0, 1}, {0, 0, 999}, {0, 1, 0}, {0, 999, 999}, {1, 0, 0}, {1, 5, 23}, {999, 999, 999}} {
		tag := fmt.Sprintf("v%d.%d.%d", parts[0], parts[1], parts[2])
		fmt.Fprintf(&rows, "example : Version.code ⟨%d,%d,%d⟩ = %d := by decide\n", parts[0], parts[1], parts[2], buildNumber(tag))
	}
	c := checked{start: time.Unix(100, 0)}
	for _, n := range []int64{99, 100, 101, 2592099, 2592100, 2592101} {
		fmt.Fprintf(&rows, "example : decide (100 ≤ %d ∧ %d < 100 + lifetime) = %t := by decide\n", n, n, c.current(time.Unix(n, 0)))
	}
	if window != 1800*time.Second {
		t.Fatal("changed recovery window")
	}
	for _, tag := range []string{"v0.0.7", "v0.0.8"} {
		for id := 1; id <= 2; id++ {
			line := fmt.Sprintf("approve %s %x\n", tag, sha256.Sum256([]byte{byte(id)}))
			verdict := confirm(strings.NewReader(line), "v0.0.7", sha256.Sum256([]byte{1}))
			fmt.Fprintf(&rows, "example : permits fixture 1 1 (.install {record with confirmed := (⟨0,0,%d⟩, %d)}) = %t := by decide\n", buildNumber(tag), id, verdict)
		}
	}
	if err := os.WriteFile(os.Getenv("OFFLINE_OBSERVATIONS"), []byte(rows.String()), 0600); err != nil {
		t.Fatal(err)
	}
}
