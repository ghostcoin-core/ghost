// Extract RandomX epoch, cache, seal, and header validation constants and lock
// the corresponding Go AST statements from the pinned ghost-node source.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"math/bits"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

type stmts []string

type parsedFile struct {
	funcs  map[string]stmts
	values map[string]string
	types  map[string]ast.Expr
}

func show(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func parseSource(root, rel string) parsedFile {
	path := filepath.Join(root, rel)
	file, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	if err != nil {
		panic(fmt.Sprintf("parse %s: %v", rel, err))
	}
	out := parsedFile{
		funcs:  make(map[string]stmts),
		values: make(map[string]string),
		types:  make(map[string]ast.Expr),
	}
	for _, d := range file.Decls {
		switch decl := d.(type) {
		case *ast.FuncDecl:
			if decl.Body != nil {
				key := decl.Name.Name
				if decl.Recv != nil && len(decl.Recv.List) == 1 {
					key = "(" + show(decl.Recv.List[0].Type) + ")." + key
				}
				for _, line := range decl.Body.List {
					out.funcs[key] = append(out.funcs[key], show(line))
				}
			}
		case *ast.GenDecl:
			for _, s := range decl.Specs {
				switch spec := s.(type) {
				case *ast.ValueSpec:
					for i, name := range spec.Names {
						if i < len(spec.Values) {
							out.values[name.Name] = show(spec.Values[i])
						}
					}
				case *ast.TypeSpec:
					out.types[spec.Name.Name] = spec.Type
				}
			}
		}
	}
	return out
}

func (s stmts) expectAt(index int, expected string) {
	if index >= len(s) || s[index] != expected {
		got := "<missing>"
		if index < len(s) {
			got = s[index]
		}
		panic(fmt.Sprintf("statement %d mismatch:\n  want: %s\n  got:  %s", index, expected, got))
	}
}

func (s stmts) expectContains(expected string) {
	for _, line := range s {
		if line == expected {
			return
		}
	}
	panic(fmt.Sprintf("missing statement: %s", expected))
}

func (s stmts) expectSubstr(substr string) {
	for _, line := range s {
		if strings.Contains(line, substr) {
			return
		}
	}
	panic(fmt.Sprintf("missing statement containing: %s", substr))
}

func parseUintExpr(raw string) uint64 {
	clean := strings.ReplaceAll(strings.TrimSpace(raw), "_", "")
	if m := regexp.MustCompile(`^1 << (\d+)$`).FindStringSubmatch(clean); m != nil {
		shift, err := strconv.ParseUint(m[1], 10, 64)
		if err != nil || shift >= 64 {
			panic("bad shift expression: " + raw)
		}
		return uint64(1) << shift
	}
	v, err := strconv.ParseUint(clean, 10, 64)
	if err != nil {
		panic("expected unsigned integer expression, got: " + raw)
	}
	return v
}

func exactLog2(v uint64) int {
	if v == 0 || bits.OnesCount64(v) != 1 {
		panic(fmt.Sprintf("expected power of two, got %d", v))
	}
	return bits.TrailingZeros64(v)
}

func matchGroups(s, pattern string) []string {
	m := regexp.MustCompile("^" + pattern + "$").FindStringSubmatch(s)
	if m == nil {
		panic(fmt.Sprintf("expression mismatch:\n  got:     %s\n  pattern: %s", s, pattern))
	}
	return m[1:]
}

func main() {
	if len(os.Args) != 2 {
		panic("usage: project.go <ghost-node-dir>")
	}
	root := os.Args[1]

	rx := parseSource(root, "consensus/randomx/randomx.go")
	key := parseSource(root, "consensus/randomx/key.go")
	cache := parseSource(root, "consensus/randomx/cache.go")
	cons := parseSource(root, "consensus/randomx/consensus.go")
	sealer := parseSource(root, "consensus/randomx/sealer.go")
	params := parseSource(root, "consensus/ghostrules/params.go")
	diff := parseSource(root, "consensus/ghostrules/difficulty.go")
	ts := parseSource(root, "consensus/ghostrules/timestamp.go")
	hdr := parseSource(root, "core/types/header_ghost.go")
	ghostGas := parseSource(root, "params/ghost/gaslimit.go")
	miscGas := parseSource(root, "consensus/misc/gaslimit.go")
	eip1559 := parseSource(root, "consensus/misc/eip1559/eip1559.go")
	vars := parseSource(root, "params/vars/protocol_params.go")

	// 1. Lock randomx.go constants and New() power-of-two checks.
	epochLen := parseUintExpr(rx.values["DefaultEpochLength"])
	keyLag := parseUintExpr(rx.values["DefaultKeyLag"])
	maxCaches := parseUintExpr(rx.values["maxCaches"])
	keyMemoSize := parseUintExpr(rx.values["keyMemoSize"])
	epochBits := exactLog2(epochLen)
	keyLagBits := exactLog2(keyLag)

	rx.funcs["New"].expectContains(`if bits.OnesCount64(config.EpochLength) != 1 { return nil, errBadEpoch }`)
	rx.funcs["New"].expectContains(`if bits.OnesCount64(config.KeyLag) != 1 { return nil, errBadKeyLag }`)
	rx.funcs["sharedCaches"].expectAt(0, `sharedOnce.Do(func() { shared = newCacheSet(maxCaches, detectFlags()) })`)

	// 2. Lock key.go SeedHeight and protectRecent.
	key.funcs["SeedHeight"].expectAt(0, `if h <= e+l { return 0 }`)
	key.funcs["SeedHeight"].expectAt(1, `return (h - l - 1) &^ (e - 1)`)
	key.funcs["(*RandomX).seedHeight"].expectAt(0, `return SeedHeight(h, r.epochLength, r.keyLag)`)
	key.funcs["(*RandomX).protectRecent"].expectContains(`current := r.seedHeight(height + 1)`)
	key.funcs["(*RandomX).protectRecent"].expectSubstr(`if current >= r.epochLength { prev := current - r.epochLength`)
	key.funcs["(*RandomX).protectRecent"].expectContains(`r.caches.protect(preferred)`)

	// 3. Lock cache.go recentKeys capacity and eviction/growth rules.
	recentStruct, ok := cache.types["recentKeys"].(*ast.StructType)
	if !ok {
		panic("recentKeys is not a struct")
	}
	var maxRecent uint64
	for _, f := range recentStruct.Fields.List {
		if len(f.Names) == 1 && f.Names[0].Name == "keys" {
			arr, ok := f.Type.(*ast.ArrayType)
			if !ok || arr.Len == nil {
				panic("recentKeys.keys is not a fixed array")
			}
			maxRecent = parseUintExpr(show(arr.Len))
		}
	}
	if maxRecent == 0 {
		panic("could not extract recentKeys.keys length")
	}
	cache.funcs["(*cacheSet).protect"].expectAt(0, `recent.count = min(recent.count, max(0, s.limit-1))`)
	cache.funcs["(*cacheSet).canGrow"].expectAt(0, `if len(s.entries) >= s.limit { return false }`)
	cache.funcs["(*cacheSet).canGrow"].expectAt(1, `if s.recent.count == 0 || s.recent.contains(key) { return true }`)
	cache.funcs["(*cacheSet).canGrow"].expectAt(2, `for k, e := range s.entries { if !s.recent.contains(k) && e.leases == 0 { return false } }`)
	cache.funcs["(*cacheSet).canGrow"].expectAt(3, `return true`)
	cache.funcs["(*cacheSet).oldestFree"].expectSubstr(`if s.recent.contains(e.key) { continue }`)
	cache.funcs["(*cacheSet).oldestFree"].expectSubstr(`if e.refs == 0 && (oldest == nil || e.used < oldest.used) { oldest = e }`)
	cache.funcs["(*cacheSet).oldestFree"].expectContains(`if oldest != nil || !leased { return oldest }`)
	cache.funcs["(*cacheSet).oldestFree"].expectContains(`for i := s.recent.count - 1; i >= 0; i-- { if e := s.entries[s.recent.keys[i]]; e != nil && e.refs == 0 { return e } }`)

	// 4. Lock consensus.go VerifyHeader, VerifyUncles, checkNumber, checkTreeRootFields, verifySeal, sealInput.
	cons.funcs["checkNumber"].expectAt(0, `if header.Number == nil || parent.Number == nil || header.Number.Cmp(new(big.Int).Add(parent.Number, common.Big1)) != 0 { return consensus.ErrInvalidNumber }`)
	cons.funcs["(*RandomX).VerifyUncles"].expectAt(0, `if len(block.Uncles()) > 0 { return errUnclesNotAllowed }`)
	vh := cons.funcs["(*RandomX).verifyHeader"]
	vh.expectAt(0, `if err := checkNumber(header, parent); err != nil { return err }`)
	vh.expectAt(1, `if header.ParentHash != parent.Hash() { return consensus.ErrUnknownAncestor }`)
	vh.expectSubstr(`if uint64(len(header.Extra)) > vars.MaximumExtraDataSize`)
	vh.expectSubstr(`if err := r.params.CheckTimestamp(parent.Time, header.Time, now)`)
	vh.expectSubstr(`if header.Difficulty == nil || header.Difficulty.Cmp(expected) != 0`)
	vh.expectSubstr(`if header.GasLimit > ghost.MaxBlockGasLimit`)
	vh.expectSubstr(`if header.GasLimit < ghost.MinBlockGasLimit`)
	vh.expectSubstr(`if header.GasUsed > header.GasLimit`)
	vh.expectSubstr(`misc.VerifyGaslimit(parent.GasLimit, header.GasLimit)`)
	vh.expectSubstr(`eip1559.VerifyEIP1559Header(config, parent, header)`)
	vh.expectSubstr(`case header.WithdrawalsHash != nil:`)
	vh.expectSubstr(`case header.BlobGasUsed != nil:`)
	vh.expectSubstr(`case header.ExcessBlobGas != nil:`)
	vh.expectSubstr(`case header.ParentBeaconRoot != nil:`)
	vh.expectSubstr(`checkTreeRootFields(config.IsEnabled(config.GetEIP1559Transition, header.Number), header)`)
	vh.expectContains(`if header.UncleHash != types.EmptyUncleHash { return errInvalidUncleHash }`)
	vh.expectContains(`if header.MixDigest != (common.Hash{}) { return errInvalidMixDigest }`)
	vh.expectContains(`if seal { return r.verifySeal(header, key) }`)

	treeFn := cons.funcs["checkTreeRootFields"]
	treeFn.expectAt(0, `fields := []struct { name string set bool }{{"coinTreeRoot", header.CoinTreeRoot != nil}, {"dataTreeRoot", header.DataTreeRoot != nil}, {"dataMarkerRoot", header.DataMarkerRoot != nil}, {"coinLookupRoot", header.CoinLookupRoot != nil}, {"dataLookupRoot", header.DataLookupRoot != nil}, {"coinMarkerRoot", header.CoinMarkerRoot != nil}, {"lookupDigest", header.LookupDigest != nil}}`)
	treeFn.expectSubstr(`case !london && f.set:`)
	treeFn.expectSubstr(`case london && !f.set:`)

	cons.funcs["(*RandomX).verifySeal"].expectAt(0, `if header.Difficulty == nil || header.Difficulty.Sign() <= 0 { return errInvalidDifficulty }`)
	cons.funcs["(*RandomX).verifySeal"].expectContains(`if !ghostrules.SealValid(hash, header.Difficulty) { return errInvalidPoW }`)
	cons.funcs["sealInput"].expectAt(0, `input := make([]byte, common.HashLength+8)`)
	cons.funcs["sealInput"].expectAt(2, `binary.BigEndian.PutUint64(input[common.HashLength:], nonce)`)

	// 5. Lock sealer.go target check and sealDelay.
	sealer.funcs["(*RandomX).Seal"].expectAt(1, `target := ghostrules.SealTarget(header.Difficulty)`)
	sealer.funcs["(*RandomX).Seal"].expectAt(2, `if target == nil { return errInvalidDifficulty }`)
	sealer.funcs["(*RandomX).sealDelay"].expectAt(1, `if timestamp <= drift || timestamp-drift <= now { return 0 }`)
	sealer.funcs["(*RandomX).mine"].expectSubstr(`if value.SetBytes(out[:]).Cmp(target) <= 0`)

	// 6. Lock ghostrules/difficulty.go, timestamp.go, params.go.
	if diff.values["maxUint256"] != `new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 256), big.NewInt(1))` {
		panic("unexpected maxUint256 definition: " + diff.values["maxUint256"])
	}
	diff.funcs["SealTarget"].expectAt(0, `if difficulty == nil || difficulty.Sign() <= 0 { return nil }`)
	diff.funcs["SealTarget"].expectAt(1, `return new(big.Int).Div(maxUint256, difficulty)`)
	diff.funcs["SealValid"].expectAt(0, `target := SealTarget(difficulty)`)
	diff.funcs["SealValid"].expectAt(1, `if target == nil { return false }`)
	diff.funcs["SealValid"].expectAt(2, `return new(big.Int).SetBytes(hash[:]).Cmp(target) <= 0`)

	maxTsExpr := ts.values["maxTimestamp"]
	maxTsBits := exactLog2(parseUintExpr(maxTsExpr))
	ts.funcs["(Params).CheckTimestamp"].expectAt(0, `if time >= maxTimestamp { return ErrTimestampOverflow }`)
	ts.funcs["(Params).CheckTimestamp"].expectAt(1, `if time <= parentTime { return ErrTimestampNotAfterParent }`)
	ts.funcs["(Params).CheckTimestamp"].expectAt(2, `if time > p.FutureDrift && time-p.FutureDrift > now { return ErrTimestampTooFarAhead }`)

	fastProf := matchGroups(params.funcs["Launch30s"][0],
		`return Params\{BlockTime: ([0-9_]+), HalfLife: ([0-9_]+), StartDifficulty: big\.NewInt\((1 << \d+)\), MinDifficulty: big\.NewInt\((1 << \d+)\), FutureDrift: ([0-9_]+), .*`)
	slowProf := matchGroups(params.funcs["Launch60s"][0],
		`return Params\{BlockTime: ([0-9_]+), HalfLife: ([0-9_]+), StartDifficulty: big\.NewInt\((1 << \d+)\), MinDifficulty: big\.NewInt\((1 << \d+)\), FutureDrift: ([0-9_]+), .*`)
	if fastProf[1] != slowProf[1] || fastProf[3] != slowProf[3] || fastProf[4] != slowProf[4] {
		panic("Launch30s and Launch60s differ on shared consensus fields")
	}

	// 7. Lock core/types/header_ghost.go layout constants and ghostLayout.
	ghostItems := parseUintExpr(hdr.values["ghostHeaderItems"])
	treeItems := parseUintExpr(hdr.values["treeHeaderItems"])
	ghostMaxExtra := parseUintExpr(hdr.values["ghostMaxExtra"])
	hdr.funcs["(*Header).lookupFields"].expectAt(0, `return []*common.Hash{obj.CoinLookupRoot, obj.DataLookupRoot, obj.CoinMarkerRoot, obj.LookupDigest}`)
	hdr.funcs["(*Header).ghostLayout"].expectSubstr(`case !coin && !data && !marker && lookups == 0: return 0, nil`)
	hdr.funcs["(*Header).ghostLayout"].expectSubstr(`case lookups == 0: return treeHeaderItems, nil`)
	hdr.funcs["(*Header).ghostLayout"].expectContains(`return ghostHeaderItems, nil`)

	// 8. Lock gas limit & EIP-1559 constants and checks.
	maxBlockGas := parseUintExpr(ghostGas.values["MaxBlockGasLimit"])
	minBlockGas := parseUintExpr(ghostGas.values["MinBlockGasLimit"])
	gasDivisor := parseUintExpr(vars.values["GasLimitBoundDivisor"])
	minGas := parseUintExpr(vars.values["MinGasLimit"])
	maxExtra := parseUintExpr(vars.values["MaximumExtraDataSize"])
	elasticity := parseUintExpr(vars.values["DefaultElasticityMultiplier"])
	baseFeeDenom := parseUintExpr(vars.values["DefaultBaseFeeChangeDenominator"])
	initBaseFee := parseUintExpr(vars.values["InitialBaseFee"])
	if ghostMaxExtra != maxExtra {
		panic("ghostMaxExtra disagrees with MaximumExtraDataSize")
	}
	miscGas.funcs["VerifyGaslimit"].expectContains(`limit := parentGasLimit / vars.GasLimitBoundDivisor`)
	miscGas.funcs["VerifyGaslimit"].expectSubstr(`if uint64(diff) >= limit`)
	miscGas.funcs["VerifyGaslimit"].expectSubstr(`if headerGasLimit < vars.MinGasLimit`)
	eip1559.funcs["VerifyEIP1559Header"].expectContains(`if err := misc.VerifyGaslimit(parentGasLimit, header.GasLimit); err != nil { return err }`)
	eip1559.funcs["VerifyEIP1559Header"].expectContains(`if header.BaseFee == nil { return errors.New("header is missing baseFee") }`)
	eip1559.funcs["VerifyEIP1559Header"].expectSubstr(`if header.BaseFee.Cmp(expectedBaseFee) != 0`)

	fmt.Printf(`-- Derived from the pinned ghost-node RandomX, ghostrules, header, and gas-limit sources.
namespace Ghost.RandomX

def defaultEpochBits : Nat := %d
def defaultEpochLength : Nat := %d
def defaultKeyLagBits : Nat := %d
def defaultKeyLag : Nat := %d
def maxCaches : Nat := %d
def maxRecentKeys : Nat := %d
def keyMemoSize : Nat := %d

def maxTimestampBits : Nat := %d
def maxTimestamp : Nat := 2 ^ maxTimestampBits
def maxUint256 : Nat := 2 ^ 256 - 1
def futureDrift : Nat := %d
def fastBlockTime : Nat := %d
def slowBlockTime : Nat := %d
def asertHalfLife : Nat := %d
def fastStartDifficulty : Nat := 2 ^ %d
def slowStartDifficulty : Nat := 2 ^ %d
def minDifficulty : Nat := 2 ^ %d

def maxBlockGasLimit : Nat := %d
def minBlockGasLimit : Nat := %d
def gasLimitBoundDivisor : Nat := %d
def minGasLimit : Nat := %d
def maxExtraDataSize : Nat := %d
def elasticityMultiplier : Nat := %d
def baseFeeChangeDenominator : Nat := %d
def initialBaseFee : Nat := %d

def ghostHeaderItems : Nat := %d
def treeHeaderItems : Nat := %d
def ghostFieldCount : Nat := 7
def sealHashBytes : Nat := 32
def nonceBytes : Nat := 8
def sealInputBytes : Nat := sealHashBytes + nonceBytes

end Ghost.RandomX
`,
		epochBits, epochLen, keyLagBits, keyLag, maxCaches, maxRecent, keyMemoSize,
		maxTsBits,
		parseUintExpr(fastProf[4]),
		parseUintExpr(fastProf[0]),
		parseUintExpr(slowProf[0]),
		parseUintExpr(fastProf[1]),
		exactLog2(parseUintExpr(fastProf[2])),
		exactLog2(parseUintExpr(slowProf[2])),
		exactLog2(parseUintExpr(fastProf[3])),
		maxBlockGas, minBlockGas, gasDivisor, minGas, maxExtra,
		elasticity, baseFeeDenom, initBaseFee,
		ghostItems, treeItems,
	)
}
