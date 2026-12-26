// Check the archived reader control flow and translate its typed guards.
package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"
)

const path = "github.com/ethereum/go-ethereum/core/rawdb"

func require(ok bool, why string) {
	if !ok {
		panic("review archived reads: " + why)
	}
}

func render(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return b.String()
}

func digest(body *ast.BlockStmt) string {
	return fmt.Sprintf("%x", sha256.Sum256([]byte(render(body))))
}

// Full function bodies are checked independently of the emitted predicates.
// Each control is reparsed as Go before comparison with the same digest.
type reviewed struct {
	receiver, hash string
	controls       [][2]string
}

var bodies = map[string]reviewed{
	"unmarshalBinary": {"indexEntry", "2313edf3111758683a1e9ef761b5ef2b252fd7f04964483798d68708154accc8", [][2]string{
		{"b[:2]", "b[1:3]"}, {"b[2:6]", "b[1:5]"},
	}},
	"bounds": {"indexEntry", "8ad622bc9c21ab96808307dfc73a6e07dde917e4ee502e35276973eea0a627a1", [][2]string{
		{"i.filenum != end.filenum", "i.filenum == end.filenum"},
		{"return 0, end.offset", "return i.offset, end.offset"},
	}},
	"getIndices": {"freezerTable", "01ed0c75d93a6ebc184f9900ebf5b6e8718b5ccb70ae7262833fe1942006e2f3", [][2]string{
		{"from - t.itemOffset.Load()", "from + t.itemOffset.Load()"},
		{"(count+1)*indexEntrySize", "count*indexEntrySize"},
		{"int64(from*indexEntrySize)", "int64(from)"},
		{"make([]indexEntry, count+1)", "make([]indexEntry, count)"},
		{"buffer[i*indexEntrySize:]", "buffer[i:]"},
		{"from == 0", "from != 0"},
		{"indices[0].offset = 0", "indices[0].offset = 1"},
		{"= indices[1].filenum", "= indices[0].filenum"},
	}},
	"retrieveItems": {"freezerTable", "8cb70336aa474a1750efded69608fe7fa5e4934ec37f7c6b5e1ad13d7faadfc3", [][2]string{
		{"defer t.lock.RUnlock()", "t.lock.RUnlock()"},
		{"t.index == nil", "t.index != nil"},
		{"items <= start", "items < start"},
		{"hidden > start", "hidden >= start"},
		{"count == 0", "count == 1"},
		{"count > items-start", "start+count > items"},
		{"count = items - start", "count = items - start + 1"},
		{"indices[:len(indices)-1]", "indices[:len(indices)]"},
		{"int(hi - lo)", "int(hi)"},
		{"i > 0", "i >= 0"},
		{"uint64(totalSize+size) > maxBytes", "uint64(totalSize+size) >= maxBytes"},
		{"uint64(totalSize) > maxBytes", "uint64(totalSize) >= maxBytes"},
		{"make([]byte, totalSize)", "make([]byte, maxBytes)"},
		{"indices[i+1].filenum == fileID", "indices[i].filenum == fileID"},
		{"length += sizes[i]", "length = sizes[i]"},
		{"length == 0 && i < len(indices)-1", "length == 0"},
		{"t.files[fileID]", "t.files[0]"},
		{"output[written:written+length]", "output[:length]"},
		{"written += length", "written = length"},
		{"t.readMeter.Mark(int64(totalSize))", "t.readMeter.Mark(int64(count))"},
	}},
	"RetrieveItems": {"freezerTable", "798b088a9102e23bfac8b7b9662cba1402473f29fef3589f221d35cd35be889a", [][2]string{
		{"make([][]byte, 0, len(sizes))", "make([][]byte, 0, count)"},
		{"end := offset + diskSize", "end := diskSize"},
		{"diskData[offset:end:end]", "diskData[offset:end]"},
		{"offset = end", "offset = diskSize"},
		{"snappy.DecodedLen(item)", "snappy.DecodedLen(nil)"},
		{"uint64(outputSize+decompressedSize) > maxBytes", "uint64(outputSize+diskSize) > maxBytes"},
		{"snappy.Decode(nil, item)", "snappy.Decode(nil, nil)"},
		{"output = append(output, item)", "output = append(output, nil)"},
		{"outputSize += decompressedSize", "outputSize += diskSize"},
	}},
	"Retrieve": {"freezerTable", "f97c2156a5141cfeae45eed7f67246cf11a594287ae6f731dce2a2cc588ef05c", [][2]string{
		{"t.RetrieveItems(item, 1, 0)", "t.RetrieveItems(item, 0, 1)"}, {"return items[0]", "return items[1]"},
	}},
	"Ancient": {"Freezer", "fb4253cce14e1b658f9009415aaf325b2dd2c7dbbc35fad26f92fbcae2a5c46e", [][2]string{{"table.Retrieve(number)", "table.Retrieve(number+1)"}}},
	"AncientRange": {"Freezer", "5f12db37e161df1b8fb4ac6b94bf8813841962d840c0275c8376021aefad03e3", [][2]string{
		{"table.RetrieveItems(start, count, maxBytes)", "table.RetrieveItems(start, maxBytes, count)"},
	}},
	"ReadHeaderRange": {"", "85cf68cf076f19002b8ad8e01bdc8d77000cf1c0207fb549d4c5709069302bb3", [][2]string{
		{"2*1024*1024", "1024*1024"}, {"uint64(len(data)) != count", "uint64(len(data)) > count"},
		{"data[len(data)-1-i]", "data[i]"},
	}},
}

func verify(f *ast.FuncDecl, spec reviewed) {
	name := f.Name.Name
	parsed, err := parser.ParseFile(token.NewFileSet(), "", "package probe\nfunc trial() "+render(f.Body), parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	body := parsed.Decls[0].(*ast.FuncDecl).Body
	require(digest(body) == spec.hash, name+" body "+digest(body))
	src := render(body)
	for _, c := range spec.controls {
		require(strings.Count(src, c[0]) == 1, name+" control "+c[0])
		bad := strings.Replace(src, c[0], c[1], 1)
		file, err := parser.ParseFile(token.NewFileSet(), "", "package probe\nfunc trial() "+bad, parser.SkipObjectResolution)
		if err != nil {
			panic(err)
		}
		require(digest(file.Decls[0].(*ast.FuncDecl).Body) != spec.hash, name+" control admitted")
	}
}

type guard struct{ decl, goExpr string }

var gates = []guard{
	{"closed (badIndex badHead badMeta : Bool)", "t.index == nil || t.head == nil || t.meta == nil"},
	{"outOfBounds (items start hidden count : Nat)", "items <= start || hidden > start || count == 0"},
	{"clip (count items start : Nat)", "count > items-start"},
	{"baseEntry (relative : Nat)", "from == 0"},
	{"crossing (prev next : Nat)", "i.filenum != end.filenum"},
	{"diskStop (index budget used size : Nat)", "i > 0 && maxBytes != 0 && uint64(totalSize+size) > maxBytes"},
	{"diskFull (budget used : Nat)", "maxBytes != 0 && uint64(totalSize) > maxBytes"},
	{"extendSpan (index selected next file : Nat)", "i < len(sizes) && indices[i+1].filenum == fileID"},
	{"skipSpan (length index entries : Nat)", "length == 0 && i < len(indices)-1"},
	{"decodedStop (index budget used size : Nat)", "i > 0 && maxBytes != 0 && uint64(outputSize+decompressedSize) > maxBytes"},
	{"headerMismatch (received count : Nat)", "uint64(len(data)) != count"},
}

func expression(e ast.Expr) string {
	if result, ok := map[string]string{
		"t.index == nil": "(badIndex = true)", "t.head == nil": "(badHead = true)", "t.meta == nil": "(badMeta = true)",
		"items": "items", "start": "start", "hidden": "hidden", "count": "count", "from": "relative",
		"i.filenum": "prev", "end.filenum": "next", "i": "index", "maxBytes": "budget", "size": "size",
		"totalSize": "used", "outputSize": "used", "decompressedSize": "size", "len(sizes)": "selected", "len(data)": "received",
		"indices[i+1].filenum": "next", "fileID": "file", "offset": "offset", "diskSize": "diskSize", "end": "stop", "length": "length", "len(indices)": "entries", "0": "0", "1": "1",
	}[render(e)]; ok {
		return result
	}
	switch x := e.(type) {
	case *ast.BinaryExpr:
		op := map[token.Token]string{
			token.LAND: "∧", token.LOR: "∨", token.LEQ: "≤", token.LSS: "<", token.GTR: ">",
			token.EQL: "=", token.NEQ: "≠", token.ADD: "+", token.SUB: "-",
		}[x.Op]
		require(op != "", render(e))
		return "(" + expression(x.X) + " " + op + " " + expression(x.Y) + ")"
	case *ast.CallExpr:
		require(render(x.Fun) == "uint64" && len(x.Args) == 1, render(e))
		return expression(x.Args[0])
	}
	panic("untranslated guard " + render(e))
}

func main() {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax}, "./core/rawdb")
	if err != nil {
		panic(err)
	}
	require(len(pkgs) == 1 && packages.PrintErrors(pkgs) == 0 && pkgs[0].PkgPath == path, "typed package")
	p := pkgs[0]
	seen := map[string]bool{}
	predicates := map[string]ast.Expr{}
	budget := ""
	var stop, lo, hi, capacity string
	for _, f := range p.Syntax {
		for _, decl := range f.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			name := fn.Name.Name
			spec, ok := bodies[name]
			if !ok {
				continue
			}
			recv := p.TypesInfo.Defs[fn.Name].Type().(*types.Signature).Recv()
			if (recv == nil) != (spec.receiver == "") || (recv != nil && recv.Type().String() != "*"+path+"."+spec.receiver) {
				continue
			}
			require(!seen[name], name)
			seen[name] = true
			verify(fn, spec)
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				var cond ast.Expr
				switch x := n.(type) {
				case *ast.IfStmt:
					cond = x.Cond
				case *ast.ForStmt:
					cond = x.Cond
				case *ast.AssignStmt:
					if name == "RetrieveItems" && len(x.Lhs) == 1 && render(x.Lhs[0]) == "end" {
						require(len(x.Rhs) == 1 && stop == "", "raw slice endpoint")
						stop = expression(x.Rhs[0])
					}
				case *ast.SliceExpr:
					if name == "RetrieveItems" && render(x.X) == "diskData" {
						require(x.Slice3 && capacity == "" && x.Low != nil && x.High != nil && x.Max != nil, "raw slice bounds")
						lo, hi, capacity = expression(x.Low), expression(x.High), expression(x.Max)
					}
				case *ast.SelectorExpr:
					obj := p.TypesInfo.Uses[x.Sel]
					require(obj != nil, render(x))
					if sel := p.TypesInfo.Selections[x]; sel != nil {
						require(sel.Obj() == obj, render(x))
					}
					if render(x.X) == "snappy" {
						require(obj.Pkg().Path() == "github.com/golang/snappy", render(x))
					}
				case *ast.CallExpr:
					if name == "ReadHeaderRange" && render(x.Fun) == "db.AncientRange" {
						require(len(x.Args) == 4 && budget == "", "ambiguous header budget")
						budget = p.TypesInfo.Types[x.Args[3]].Value.ExactString()
					}
				}
				if cond != nil {
					require(p.TypesInfo.TypeOf(cond).Underlying().(*types.Basic).Info()&types.IsBoolean != 0, render(cond))
					predicates[render(cond)] = cond
				}
				return true
			})
		}
	}
	require(len(seen) == len(bodies) && budget != "" && stop != "" && capacity != "", "source coverage")
	width := p.Types.Scope().Lookup("indexEntrySize").(*types.Const).Val().ExactString()
	fmt.Print("namespace Ghost.FrozenRange\n\n")
	fmt.Printf("def indexBytes : Nat := %s\ndef headerBudget : Nat := %s\n", width, budget)
	for _, g := range gates {
		cond := predicates[g.goExpr]
		require(cond != nil, "missing "+g.goExpr)
		fmt.Printf("\ndef %s : Bool :=\n  decide %s\n", g.decl, expression(cond))
	}
	fmt.Printf("\ndef rawView (offset diskSize : Nat) : Nat × Nat × Nat :=\n  let stop := %s\n  (%s, %s, %s)\n", stop, lo, hi, capacity)
	fmt.Println("\nend Ghost.FrozenRange")
}
