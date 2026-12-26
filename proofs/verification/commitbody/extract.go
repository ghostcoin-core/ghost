// Command extract reads the node's Go syntax without adding files to it.
// Only the current salted branches are translated. The complete selected
// declarations and caller branches are retained for the residual check.
package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

var (
	files    = token.NewFileSet()
	defs     = map[string]ast.Expr{}
	bodies   = map[string][]ast.Stmt{}
	residual = map[string]string{}
)

func must(ok bool) {
	if !ok {
		panic("review node structure")
	}
}
func text(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, files, n); err != nil {
		panic(err)
	}
	return b.String()
}

func collect(root, file, names string) {
	wanted := map[string]bool{}
	for _, n := range strings.Fields(names) {
		wanted[n] = true
	}
	path := filepath.Join(root, file)
	src, err := parser.ParseFile(files, path, nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	for _, decl := range src.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			for _, s := range d.Specs {
				if v, ok := s.(*ast.ValueSpec); ok && wanted[v.Names[0].Name] {
					k := v.Names[0].Name
					delete(wanted, k)
					if strings.HasPrefix(file, "core/ghosttree/") {
						k = "ghosttree." + k
					}
					defs[k] = v.Values[0]
					residual[k] = text(v)
				}
			}
		case *ast.FuncDecl:
			k := d.Name.Name
			if k == "Commitment" || k == "CommitVersion" {
				if d.Recv == nil {
					continue
				}
				k = strings.TrimPrefix(text(d.Recv.List[0].Type), "*") + "." + k
			}
			if !wanted[k] {
				continue
			}
			delete(wanted, k)
			bodies[k] = d.Body.List
			if k == "preCheck" || k == "TransitionDb" || k == "ValidateTransaction" {
				ast.Inspect(d.Body, func(n ast.Node) bool {
					switch x := n.(type) {
					case *ast.IfStmt:
						if x.Init != nil && text(x.Init) == "err := ValidateCommit(tx)" {
							residual["ValidateTransaction"] = text(x)
						}
						if text(x.Cond) == "msg.To != nil && ghost.IsCommitEntry(*msg.To)" {
							residual["preCheck"] = text(x)
						}
					case *ast.CaseClause:
						if len(x.List) != 0 && (text(x.List[0]) == "st.commit != nil" || text(x.List[0]) == "st.dataCommit != nil") {
							residual[text(x.List[0])] = text(x)
						}
					}
					return true
				})
			} else {
				residual[k] = text(d)
			}
		}
	}
	if len(wanted) > 0 {
		panic(fmt.Sprint("missing ", wanted))
	}
}

func width(e ast.Expr) int {
	switch v := e.(type) {
	case *ast.BasicLit:
		n, err := strconv.ParseInt(strings.ReplaceAll(v.Value, "_", ""), 0, 64)
		if err != nil {
			panic(err)
		}
		return int(n)
	case *ast.BinaryExpr:
		must(v.Op == token.ADD)
		return width(v.X) + width(v.Y)
	case *ast.Ident, *ast.SelectorExpr:
		next := defs[text(e)]
		must(next != nil && next != e)
		return width(next)
	default:
		panic("unknown width")
	}
}

func op(tok token.Token) string {
	x := map[token.Token]string{token.EQL: "=", token.NEQ: "≠", token.LSS: "<", token.LEQ: "≤", token.GTR: ">", token.GEQ: "≥", token.LAND: "∧", token.LOR: "∨"}[tok]
	must(x != "")
	return x
}
func statement(s ast.Stmt) *ast.CallExpr {
	switch t := s.(type) {
	case *ast.AssignStmt:
		return t.Rhs[0].(*ast.CallExpr)
	case *ast.ExprStmt:
		return t.X.(*ast.CallExpr)
	case *ast.ReturnStmt:
		return t.Results[0].(*ast.CallExpr)
	default:
		panic("expected call")
	}
}
func cmp(s ast.Stmt) *ast.BinaryExpr { return s.(*ast.IfStmt).Cond.(*ast.BinaryExpr) }
func piece(slice ast.Expr, source string) string {
	s := slice.(*ast.SliceExpr)
	must(text(s.X) == source && !s.Slice3)
	end := "w.length"
	if s.High != nil {
		end = strconv.Itoa(width(s.High))
	}
	return fmt.Sprintf("piece w %d %s", width(s.Low), end)
}

func output(s string, a ...any) { fmt.Printf(s+"\n", a...) }

func framing() {
	c := bodies["parseCommitData"]
	guard := cmp(c[1])
	read := statement(c[1].(*ast.IfStmt).Body.List[0])
	must(text(read) == "binary.BigEndian.Uint16(data[:2])")
	branch := c[2].(*ast.SwitchStmt).Body.List[0].(*ast.CaseClause)
	shape := branch.List[0].(*ast.BinaryExpr)
	n, v := shape.X.(*ast.BinaryExpr), shape.Y.(*ast.BinaryExpr)
	must(text(n.X) == "len(data)" && text(n.Y) == "SaltedCommitDataSize" && text(v.X) == "version" && text(v.Y) == "SaltedCommitVersion")
	output("def goFrame (w : Wire) : Bool := decide (w.length %s goSize %s\n  (if w.length %s %d then unsigned16 w else 0) %s goVersion)", op(n.Op), op(shape.Op), op(guard.Op), width(guard.Y), op(v.Op))
	ranges := []string{piece(statement(c[3]).Args[0], "data")}
	for i, dst := range []string{"salt[:]", "note[:]", "tag[:]"} {
		copyCall := statement(branch.Body[i+1])
		must(text(copyCall.Fun) == "copy" && text(copyCall.Args[0]) == dst)
		ranges = append(ranges, piece(copyCall.Args[1], "data"))
	}
	output("def goFields (w : Wire) : Parts :=\n  ⟨%s⟩", strings.Join(ranges, ", "))
	builder := bodies["LookupCommitData"]
	output("def goWrite (p : Parts) : Option Wire :=")
	for i, name := range []string{"salt", "note", "tag"} {
		x := cmp(builder[i])
		must(text(x.X) == "len("+name+")")
		prefix := "else if"
		if i == 0 {
			prefix = "if"
		}
		output("  %s p.%s.length %s %d then none", prefix, name, op(x.Op), width(x.Y))
	}
	must(text(builder[3].(*ast.IfStmt).Cond) == "ghosttree.LookupTag(tag).IsZero()")
	must(text(statement(builder[5])) == "binary.BigEndian.AppendUint16(data, SaltedCommitVersion)")
	parts := []string{"fixed 2 goVersion"}
	for _, s := range builder[6:] {
		call := statement(s)
		must(text(call.Fun) == "append" && text(call.Args[0]) == "data")
		p := map[string]string{"f[:]": "p.fp", "salt": "p.salt", "note": "p.note", "tag": "p.tag"}[text(call.Args[1])]
		must(p != "")
		parts = append(parts, p)
	}
	output("  else if !nonzero p.tag then none\n  else some (%s)", strings.Join(parts, " ++ "))
}

func decisions() {
	coin, data := bodies["ParseCommit"], bodies["ParseDataCommit"]
	left, v := cmp(coin[5]), cmp(data[5])
	must(text(left.X) == "value == nil" && text(v.X) == "value == nil")
	positive := left.Y.(*ast.BinaryExpr)
	reserve := v.Y.(*ast.BinaryExpr)
	must(text(positive.X) == "value.Sign()" && text(reserve.X) == "value.Cmp(DataReserve.ToBig())")
	must(width(positive.Y) == 0 && width(reserve.Y) == 0)
	must(text(statement(coin[6])) == "uint256.FromBig(value)")
	upper := cmp(coin[7])
	must(text(upper.X) == "overflow" && text(upper.Y) == "v.Gt(VMax)")
	output("def goAmount (k : Kind) (value : Option Int) : Outcome :=\n  match k, value with")
	output("  | .coinV2, none => .amount\n  | .coinV2, some v =>")
	output("    if v %s 0 then .amount\n    else if v ≥ (2: Int)^256 %s v > (goMax : Int) then .amount else .ok", op(positive.Op), op(upper.Op))
	output("  | .dataV2, none => .reserve\n  | .dataV2, some v => if v %s (goReserve : Int) then .reserve else .ok", op(reserve.Op))
	output("def goParse (k : Kind) (w : Wire) (value : Option Int) : Outcome :=\n  let p := goFields w")
	for i, index := range []int{1, 3, 4} {
		a, b := coin[index].(*ast.IfStmt), data[index].(*ast.IfStmt)
		must(text(a) == text(b))
		check := map[string]string{"err != nil": "!goFrame w", "c.F == (common.Hash{})": "!nonzero p.fp", "c.Tag.IsZero()": "!nonzero p.tag"}[text(a.Cond)]
		reason := map[string]string{"err": "frame", "ErrCommitZeroF": "zeroF", "ErrCommitLookupTag": "zeroTag"}[text(a.Body.List[0].(*ast.ReturnStmt).Results[1])]
		must(check != "" && reason != "")
		pre := "else "
		if i == 0 {
			pre = ""
		}
		output("  %sif %s then .%s", pre, check, reason)
	}
	output("  else goAmount k value")
}

func route() {
	pool, state := bodies["ValidateCommit"], bodies["checkCommit"]
	target := func(s ast.Stmt) string {
		call := statement(s)
		name := map[string]string{"ghostpriv.ParseCommit": "coinV2", "ghostpriv.ParseDataCommit": "dataV2"}[text(call.Fun)]
		must(name != "")
		return "goParse ." + name + " w v"
	}
	guard := bodies["IsCommitEntry"][0].(*ast.ReturnStmt).Results[0].(*ast.BinaryExpr)
	must(text(guard.X) == "addr == CommitEntryAddress" && text(guard.Y) == "addr == DataCommitEntryAddress")
	output("def goRoute (to : Option Nat) : Bool :=\n  decide (to = some goCoinEntry %s to = some goDataEntry)", op(guard.Op))
	must(text(cmp(pool[1])) == "to == nil || !ghost.IsCommitEntry(*to)" && residual["preCheck"] != "" && residual["ValidateTransaction"] != "")
	p := pool[3].(*ast.IfStmt)
	must(text(cmp(p).Y) == "ghost.DataCommitEntryAddress")
	output("def goPool (to : Option Nat) (w : Wire) (v : Option Int) : Outcome :=\n  if !goRoute to then .skip")
	output("  else if to %s some goDataEntry then %s else %s", op(cmp(p).Op), target(p.Body.List[0]), target(p.Else.(*ast.BlockStmt).List[0]))
	must(text(cmp(state[2])) == "err != nil")
	must(text(cmp(state[3]).X) == "msg.GasLimit" && text(cmp(state[3]).Y) == "gas")
	q := state[4].(*ast.IfStmt)
	must(text(cmp(q).Y) == "ghost.DataCommitEntryAddress")
	output("def goState (to : Option Nat) (w : Wire) (v : Option Int) (gas : Option Nat) (limit : Nat) : Outcome :=")
	output("  if !goRoute to then .skip else\n  match gas with\n  | none => .intrinsic")
	output("  | some g => if limit %s g then .gas", op(cmp(state[3]).Op))
	output("    else if to %s some goDataEntry then %s else %s", op(cmp(q).Op), target(q.Body.List[0]), target(state[5]))
}

func tag(k string) string {
	x := defs[k].(*ast.CompositeLit).Elts
	return fmt.Sprintf("[%d,%d]", width(x[0]), width(x[1]))
}

func operand(x ast.Expr) string {
	table := map[string]string{
		"TagCommitment": "nodeCoinTag", "TagDataCommitment": "nodeDataTag",
		"typ[:]": tag("CoinV2"), "DataV2[:]": tag("DataV2"), "f[:]": "p.fp",
		"v": "v", "c.Value": "v", "DataReserve": "goReserve", "c.Tag": "p.tag",
		"loc": "loc", "leaf[:]": "rawBytes leaf", "c.Note[:]": "p.note", "c.Salt[:]": "p.salt",
	}
	if v, ok := x.(*ast.CallExpr); ok && text(v.Fun) == "amountWord" {
		return "fixed 32 " + operand(v.Args[0])
	}
	res := table[text(x)]
	if res == "" {
		panic("unmapped argument " + text(x))
	}
	return res
}

func leaf() {
	output("def goLeaf (K : Hash) (k : Kind) (p : Parts) (v : Nat) : Digest :=\n  match k with")
	coin := bodies["CommitmentVersion"]
	must(text(coin[1].(*ast.IfStmt).Body.List[0]) == "typ = CoinV2")
	for i, ret := range []ast.Stmt{coin[2], bodies["DataCommitmentVersion"][0].(*ast.IfStmt).Body.List[0]} {
		q := statement(ret)
		must(text(q.Fun) == "ghosttree.K")
		var terms []string
		for _, arg := range q.Args {
			terms = append(terms, operand(arg))
		}
		output("  | .%s => K (%s)", []string{"coinV2", "dataV2"}[i], strings.Join(terms, " ++ "))
	}
}

func receipts() {
	output("def goReceipt (k : Kind) (atLoc : Location) (leaf : Digest) (p : Parts) (v : Nat) :=")
	location := bodies["receiptLocation"]
	must(text(statement(location[2])) == "binary.BigEndian.PutUint32(loc[:4], uint32(res.TreeIndex))")
	must(text(statement(location[3])) == "binary.BigEndian.PutUint32(loc[4:], res.Position)")
	output("  let loc := fixed 4 atLoc.tree ++ fixed 4 atLoc.position\n  match k with")
	effects := []string{}
	for i, group := range [][]string{{"ApplyCommit", "appendCommit"}, {"ApplyDataCommit"}} {
		kind := []string{"coinV2", "dataV2"}[i]
		var terms []string
		var check, add, debit, tag string
		for _, name := range group {
			for _, stmt := range bodies[name] {
				ast.Inspect(stmt, func(n ast.Node) bool {
					c, ok := n.(*ast.CallExpr)
					if !ok {
						return true
					}
					switch text(c.Fun) {
					case "st.GetBalance(from).Lt", "st.GetBalance(from).Gt":
						check = operand(c.Args[0])
					case "addTotal":
						must(text(c.Args[1]) == "SlotTotalIn")
						add = operand(c.Args[2])
					case "st.SubBalance":
						must(text(c.Args[0]) == "from")
						debit = operand(c.Args[1])
					case "ghosttree.AppendTagged":
						tag = operand(c.Args[4])
					case "append":
						must(text(c.Args[0]) == "data")
						terms = append(terms, operand(c.Args[1]))
					}
					return true
				})
			}
		}
		must(check != "" && add != "" && debit != "" && tag != "")
		output("  | .%s => %s", kind, strings.Join(terms, " ++ "))
		effects = append(effects, fmt.Sprintf("  | .%s => (%s,%s,%s,%s)", kind, check, add, debit, tag))
	}
	output("def goEffects (k : Kind) (p : Parts) (v : Nat) : Nat × Nat × Nat × Wire :=\n  match k with\n%s", strings.Join(effects, "\n"))
	var leaf, salt string
	notes := map[string]string{}
	for _, s := range bodies["HistoryRecords"] {
		ast.Inspect(s, func(n ast.Node) bool {
			if branch, ok := n.(*ast.CaseClause); ok && len(branch.List) > 0 && strings.Contains(text(branch.List[0]), "oldSaltedCommitLogSize") {
				return false
			}
			c, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			switch text(c.Fun) {
			case "common.BytesToHash":
				leaf = piece(c.Args[0], "data")
			case "copy":
				if text(c.Args[0]) == "r.Salt[:]" {
					sl := c.Args[1].(*ast.SliceExpr)
					must(text(sl.Low) == "len(data) - SaltSize" && sl.High == nil)
					salt = fmt.Sprintf("piece w (w.length - %d) w.length", width(defs["SaltSize"]))
				}
			case "salted":
				notes[text(c.Args[0])] = piece(c.Args[2], "d")
			}
			return true
		})
	}
	must(salt != "" && leaf != "" && len(notes) == 2)
	output("def goRecorded (k : Kind) (w : Wire) : Wire × Wire × Wire :=\n  let leg := match k with")
	output("    | .coinV2 => %s\n    | .dataV2 => %s", notes["ghosttree.Coin"], notes["ghosttree.Data"])
	output("  (%s, leg, %s)", leaf, salt)
}

// Assignment on a fresh StateTransition after the successful parser.
// Only the coin slot carries an amount. The data branch gets its
// reserve in ApplyDataCommit.
func installed() {
	state := bodies["checkCommit"]
	must(text(bodies["ParseCommit"][8]) == "c.Value = v")
	slot := func(stmt ast.Stmt) string {
		a := stmt.(*ast.AssignStmt)
		switch text(a.Rhs[0]) {
		case "nil":
			return "none"
		case "commit":
			must(text(a.Lhs[0]) == "st.commit")
			return "some (.coinV2,goFields w,some (v.getD 0).toNat)"
		case "dataCommit":
			must(text(a.Lhs[0]) == "st.dataCommit")
			return "some (.dataV2,goFields w,none)"
		default:
			panic("unexpected slot")
		}
	}
	q := state[4].(*ast.IfStmt)
	output("def goInstall (to : Option Nat) (w : Wire) (v : Option Int) (gas : Option Nat) (limit : Nat) :")
	output("    Option (Kind × Parts × Option Nat) :=")
	output("  if goState to w v gas limit = .ok then")
	output("    if to %s some goDataEntry then %s", op(cmp(q).Op), slot(q.Body.List[2]))
	output("    else %s", slot(state[7]))
	output("  else none")
	output("def goInsufficient (k : Kind) (balance v : Nat) : Bool :=\n  match k with")
	for i, fn := range []string{"ApplyCommit", "ApplyDataCommit"} {
		g := bodies[fn][1].(*ast.IfStmt).Cond.(*ast.CallExpr)
		sign := map[string]string{"st.GetBalance(from).Lt": "<", "st.GetBalance(from).Gt": ">"}[text(g.Fun)]
		must(sign != "")
		output("  | .%s => decide (balance %s %s)", []string{"coinV2", "dataV2"}[i], sign, operand(g.Args[0]))
	}
}

func main() {
	root := os.Args[1]
	collect(root, "core/ghosttree/history.go", "SaltBytes")
	collect(root, "core/ghosttree/lookup.go", "LookupTagSize IsZero")
	collect(root, "core/ghosttree/pages.go", "NoteBytes")
	collect(root, "params/ghost/privaccounts.go", "CommitEntryAddress DataCommitEntryAddress IsCommitEntry")
	collect(root, "core/ghostpriv/ghostpriv.go", "SaltedCommitVersion NoteSize SaltSize VMax DataReserve amountWord TagCommitment TagDataCommitment CoinV2 DataV2 CommitmentVersion DataCommitmentVersion receiptLocation")
	collect(root, "core/ghostpriv/commit.go", "SaltedCommitDataSize LookupTagSize LookupCommitData parseCommitData ParseCommit ParseDataCommit Commit.CommitVersion DataCommit.CommitVersion commitVersion Commit.Commitment DataCommit.Commitment ApplyCommit appendCommit ApplyDataCommit HistoryRecords")
	collect(root, "core/txpool/validation.go", "ValidateTransaction ValidateCommit")
	collect(root, "core/state_transition.go", "preCheck checkCommit TransitionDb")
	syntax, err := json.MarshalIndent(residual, "", "  ")
	if err != nil {
		panic(err)
	}
	if err := os.WriteFile("NodeSyntax.json", syntax, 0600); err != nil {
		panic(err)
	}
	output("import BodyTypes\nnamespace Ghost.CommitBody\nopen Opening\n")
	output("def goVersion : Nat := %d\ndef goSize : Nat := %d", width(defs["SaltedCommitVersion"]), width(defs["SaltedCommitDataSize"]))
	output("def goReserve : Nat := %d", width(defs["DataReserve"].(*ast.CallExpr).Args[0]))
	sub := defs["VMax"].(*ast.CallExpr)
	lsh := sub.Args[0].(*ast.CallExpr)
	must(text(sub.Fun) == "new(uint256.Int).Sub" && text(sub.Args[1]) == "uint256.NewInt(1)")
	must(text(lsh.Fun) == "new(uint256.Int).Lsh" && text(lsh.Args[0]) == "uint256.NewInt(1)")
	output("def goMax : Nat := 2^%d - 1", width(lsh.Args[1]))
	for i, name := range []string{"CommitEntryAddress", "DataCommitEntryAddress"} {
		c := defs[name].(*ast.CallExpr)
		must(text(c.Fun) == "common.HexToAddress")
		output("def go%sEntry : Nat := %s", []string{"Coin", "Data"}[i], strings.Trim(text(c.Args[0]), "\""))
	}
	framing()
	decisions()
	route()
	leaf()
	receipts()
	installed()
	output("end Ghost.CommitBody")
}
