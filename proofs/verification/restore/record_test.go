package ghostpir

import (
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"path/filepath"
	"testing"
)

func rounded(x uint64) *big.Int {
	a := new(big.Int).SetUint64(x)
	a.Lsh(a, AnswerBits)
	a.Add(a, new(big.Int).SetUint64(Q/2))
	return a.Quo(a, new(big.Int).SetUint64(Q))
}

func TestRestoreArithmetic(t *testing.T) {
	dir := os.Getenv("GHOST_RESTORE_WORDS")
	if dir == "" {
		t.Fatal("set GHOST_RESTORE_WORDS")
	}
	params := fmt.Sprintf(`-- Constants from the compiled private restore implementation.
namespace Ghost.PIR

def q : Nat := %d
def bitsQ : Nat := %d
def n : Nat := %d
def logN : Nat := %d
def responseBits : Nat := %d
def mask : Nat := %d
def pBits : Nat := %d
def scale : Nat := %d
def maxCols : Nat := %d
def maxRows : Nat := %d
def bytesPerCell : Nat := %d
def wordBits : Nat := %d

end Ghost.PIR
`, Q, QBits, N, LogN, AnswerBits, answerMask, PBits, Delta, MaxCols, MaxRows, CellBytes, bits.UintSize)
	if err := os.WriteFile(filepath.Join(dir, "Parameters.lean"), []byte(params), 0600); err != nil {
		t.Fatal(err)
	}
	out, err := os.Create(filepath.Join(dir, "RestoreRows.lean"))
	if err != nil {
		t.Fatal(err)
	}
	fmt.Fprintln(out, "-- Recorded at the fixed-width Go boundary.\nnamespace Ghost.PIR\n\nstructure Sample where")
	for _, name := range []string{"left", "right", "sum", "difference", "product", "factor", "fixed", "high", "low", "rounded", "answer"} {
		fmt.Fprintf(out, "  %s : Nat\n", name)
	}
	fmt.Fprintln(out, "\ndef cases : List Sample := [")
	xs := []uint64{0, 1, Q - 1, Q - 2, Q / 2, Q/2 + 1, 1 << (64 - AnswerBits), 1<<(64-AnswerBits) - 1, 1 << (QBits - AnswerBits - 1), 1<<(QBits-AnswerBits-1) - 1, Q - (1 << (QBits - AnswerBits - 1)), Q - (1 << (QBits - AnswerBits - 1)) + 1}
	ys := []uint64{Q - 1, 1, Q - 1, Q - 2, Q / 2, 0, Q - 1, Delta, 5, 4096, Q - 1234567, ntt.nInv}
	q := new(big.Int).SetUint64(Q)
	for i, x := range xs {
		y := ys[i]
		p := new(big.Int).Mul(new(big.Int).SetUint64(x), new(big.Int).SetUint64(y))
		want := new(big.Int).Mod(p, q).Uint64()
		expectedQuotient := new(big.Int).Lsh(new(big.Int).SetUint64(y), 64)
		expectedQuotient.Quo(expectedQuotient, q)
		quotient := rounded(x).Uint64()
		hi, lo := bits64Mul(x, y)
		if shoup(y) != expectedQuotient.Uint64() || mulShoup(x, y, shoup(y)) != want || mulMod(x, y) != want || reduce128(hi, lo) != want ||
			uint64(switchModulus(x)) != quotient&answerMask {
			t.Fatalf("arithmetic mismatch in row %d", i)
		}
		if i > 0 {
			fmt.Fprintln(out, ",")
		}
		fmt.Fprintf(out, "  ⟨%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d⟩", x, y, addMod(x, y), subMod(x, y), mulMod(x, y), shoup(y), mulShoup(x, y, shoup(y)), hi, lo, quotient, switchModulus(x))
	}
	fmt.Fprintln(out, "]\n\nend Ghost.PIR")
	if err := out.Close(); err != nil {
		t.Fatal(err)
	}
}

// Constant vectors make the inverse transform independently checkable.
// Reuse a single query column. The database itself has all MaxCols cells.
func TestMaxWidthRestore(t *testing.T) {
	shape, err := NewShape([32]byte{}, CellBytes, MaxRows*MaxCols)
	if err != nil || shape.Cols != MaxCols || shape.Rows != MaxRows {
		t.Fatalf("unexpected maximum grid: %v %v", shape, err)
	}
	if _, err := NewShape([32]byte{}, CellBytes, MaxRows*MaxCols+1); err == nil {
		t.Fatal("accepted an extra cell")
	}
	db := Database{shape: Shape{Rows: 1, Cols: MaxCols}, cells: make([]uint64, MaxCols*N)}
	queries := make([][]uint64, MaxCols)
	vector := make([]uint64, N)
	const left, right = Q - 1, Q - (1 << 35) - 1
	for k := range vector {
		vector[k] = right
	}
	for i := range db.cells {
		db.cells[i] = left
	}
	for j := range queries {
		queries[j] = vector
	}
	acc := newAccumulator()
	dst := make([]uint32, N)
	db.rowProduct(acc, 0, queries, dst)
	exact := new(big.Int).SetUint64(left)
	exact.Mul(exact, new(big.Int).SetUint64(right))
	exact.Mul(exact, big.NewInt(MaxCols))
	if exact.BitLen() != 114 {
		t.Fatalf("expected a 114-bit partial sum, got %d bits", exact.BitLen())
	}
	high := new(big.Int).Rsh(new(big.Int).Set(exact), 64).Uint64()
	low := exact.Uint64()
	residue := new(big.Int).Mod(exact, new(big.Int).SetUint64(Q)).Uint64()
	for k := range dst {
		want := uint64(0)
		if k == 0 {
			want = residue
		}
		if acc.hi[k] != high || acc.lo[k] != low || acc.out[k] != want || uint64(dst[k]) != rounded(want).Uint64()&answerMask {
			t.Fatalf("full row differs at coefficient %d", k)
		}
	}
	if dst[0] == 0 {
		t.Fatal("maximum row must exercise a nonzero answer")
	}
	// The same accumulator must not retain either word of this sum.
	db.shape.Cols = 1
	clear(vector)
	db.rowProduct(acc, 0, queries[:1], dst)
	for k := range dst {
		if acc.hi[k]|acc.lo[k]|acc.out[k]|uint64(dst[k]) != 0 {
			t.Fatal("saved carry across rows")
		}
	}
}
