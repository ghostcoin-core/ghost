// Read the two launch profiles and lock the integer reward calculation.
// Go syntax is read as data. The runtime comparison runs separately.
package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

type body []string
type source map[string]body

func show(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func read(name, digest string) source {
	b, err := os.ReadFile(filepath.Join(os.Args[1], name))
	if err != nil {
		panic(err)
	}
	if fmt.Sprintf("%x", sha256.Sum256(b)) != digest {
		panic("review reward mapping for " + name)
	}
	file, err := parser.ParseFile(token.NewFileSet(), name, b, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	out := make(source)
	for _, d := range file.Decls {
		switch decl := d.(type) {
		case *ast.FuncDecl:
			if decl.Body != nil {
				for _, line := range decl.Body.List {
					out[decl.Name.Name] = append(out[decl.Name.Name], show(line))
				}
			}
		case *ast.GenDecl:
			for _, s := range decl.Specs {
				if v, ok := s.(*ast.ValueSpec); ok && len(v.Values) == 1 && len(v.Names) == 1 {
					out[v.Names[0].Name] = body{show(v.Values[0])}
				}
			}
		}
	}
	return out
}

func (b body) expect(index int, expected string) {
	if index >= len(b) || b[index] != expected {
		panic("expected node statement: " + expected)
	}
}
func small(s string) int {
	v, err := strconv.Atoi(strings.ReplaceAll(s, "_", ""))
	if err != nil || v <= 0 {
		panic("expected a positive constant, got " + s)
	}
	return v
}

func multi(s string, pattern string) []string {
	m := regexp.MustCompile("^" + pattern + "$").FindStringSubmatch(s)
	if m == nil {
		panic("review expression " + s)
	}
	return m[1:]
}

func profile(b body) []string {
	return multi(b[0], `return Params\{BlockTime: ([0-9_]+), .*FirstReward: uint256.NewInt\(([0-9_]+)\), TailReward: uint256.NewInt\(([0-9_]+)\)\}`)
}
func clean(s string) string {
	x := strings.ReplaceAll(s, "_", "")
	if _, err := strconv.ParseUint(x, 10, 64); err != nil {
		panic(err)
	}
	return x
}
func main() {
	reward := read("consensus/ghostrules/reward.go", "1ed95f281af3d167920de97ee21ec6ca0695e6429c7470549885474ee0ad09b3")
	params := read("consensus/ghostrules/params.go", "022abcfb5c875896944d1fac40357c0716572de65a5ad108526211ad28f79945")
	consensus := read("consensus/randomx/consensus.go", "0d05c15b9ed4ca6e15e95ef163830803c41e908c643a145b19417c5e3beaf045")
	reward["BlockReward"].expect(0, `if height == 0 { return new(uint256.Int) }`)
	reward["BlockReward"].expect(1, `halfLife := EmissionHalfLife / p.BlockTime`)
	reward["BlockReward"].expect(2, `e := height - 1`)
	reward["BlockReward"].expect(3, `q := min(e/halfLife, maxHalvings)`)
	reward["BlockReward"].expect(4, `r := e % halfLife`)
	reward["BlockReward"].expect(5, `u := new(uint256.Int).Mul(uint256.NewInt(r), ln2Fixed)`)
	reward["BlockReward"].expect(6, `u.Div(u, uint256.NewInt(halfLife))`)
	reward["BlockReward"].expect(7, `one := new(uint256.Int).Lsh(uint256.NewInt(1), fixedBits)`)
	reward["BlockReward"].expect(8, `s := new(uint256.Int).Set(one)`)
	reward["BlockReward"].expect(9, `t := new(uint256.Int)`)
	reward["BlockReward"].expect(10, `for k := uint64(hornerTerms); k > 0; k-- { t.Mul(u, s) t.Rsh(t, fixedBits) t.Div(t, uint256.NewInt(k)) s.Sub(one, t) }`)
	reward["BlockReward"].expect(11, `decayed := new(uint256.Int).Mul(p.FirstReward, s)`)
	reward["BlockReward"].expect(12, `decayed.Rsh(decayed, uint(fixedBits+q))`)
	reward["BlockReward"].expect(13, `if decayed.Gt(p.TailReward) { return decayed }`)
	reward["BlockReward"].expect(14, `return new(uint256.Int).Set(p.TailReward)`)
	params["Launch30s"].expect(0, `return Params{BlockTime: 30, HalfLife: 3_600, StartDifficulty: big.NewInt(1 << 24), MinDifficulty: big.NewInt(1 << 17), FutureDrift: 30, FirstReward: uint256.NewInt(6_923_560_000_000_000_000), TailReward: uint256.NewInt(200_000_000_000_000_000)}`)
	params["Launch60s"].expect(0, `return Params{BlockTime: 60, HalfLife: 3_600, StartDifficulty: big.NewInt(1 << 25), MinDifficulty: big.NewInt(1 << 17), FutureDrift: 30, FirstReward: uint256.NewInt(13_847_120_000_000_000_000), TailReward: uint256.NewInt(400_000_000_000_000_000)}`)
	consensus["Finalize"].expect(0, `state.AddBalance(header.Coinbase, r.params.BlockReward(header.Number.Uint64()))`)
	consensus["FinalizeAndAssemble"].expect(0, `if len(withdrawals) > 0 { return nil, errNoWithdrawals }`)
	consensus["FinalizeAndAssemble"].expect(1, `if len(uncles) > 0 { return nil, errUnclesNotAllowed }`)
	consensus["FinalizeAndAssemble"].expect(5, `r.Finalize(chain, header, state, txs, nil, nil)`)
	fast := profile(params["Launch30s"])
	slow := profile(params["Launch60s"])
	factor := multi(reward["ln2Fixed"][0], `uint256.MustFromHex\("(0x[0-9a-f]+)"\)`)
	fmt.Printf(`import Std

/- Derived from the selected reward program and launch profiles. -/
namespace Ghost.Emission

def one : Nat := 2^%d
def factor : Nat := %s
def terms : Nat := %d
def shiftMax : Nat := %d
def lifetime : Nat := %d

inductive Profile where
  | fast
  | slow

def spacing : Profile → Nat
  | .fast => %s
  | .slow => %s

def initial : Profile → Nat
  | .fast => %s
  | .slow => %s

def floorReward : Profile → Nat
  | .fast => %s
  | .slow => %s

def period (p : Profile) := lifetime / spacing p

end Ghost.Emission
`, small(reward["fixedBits"][0]), factor[0], small(reward["hornerTerms"][0]), small(reward["maxHalvings"][0]), small(params["EmissionHalfLife"][0]), clean(fast[0]), clean(slow[0]), clean(fast[1]), clean(slow[1]), clean(fast[2]), clean(slow[2]))
}
