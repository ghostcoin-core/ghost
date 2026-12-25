// Extract PIR parameters, wire framing, bulk limits, table record sizes, and
// protocol gate invariants from the selected node Go AST into PirLayout.lean.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"maps"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

func render(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return buf.String()
}

type env map[string]uint64

func (e env) eval(expr ast.Expr) (uint64, bool) {
	switch x := expr.(type) {
	case *ast.BasicLit:
		if x.Kind == token.INT {
			v, err := strconv.ParseUint(strings.ReplaceAll(x.Value, "_", ""), 0, 64)
			if err != nil {
				return 0, false
			}
			return v, true
		}
		if x.Kind == token.CHAR {
			s, err := strconv.Unquote(x.Value)
			if err != nil || len(s) != 1 {
				return 0, false
			}
			return uint64(s[0]), true
		}
		return 0, false
	case *ast.ParenExpr:
		return e.eval(x.X)
	case *ast.Ident:
		v, ok := e[x.Name]
		return v, ok
	case *ast.SelectorExpr:
		key := render(x)
		v, ok := e[key]
		return v, ok
	case *ast.BinaryExpr:
		l, lok := e.eval(x.X)
		r, rok := e.eval(x.Y)
		if !lok || !rok {
			return 0, false
		}
		switch x.Op {
		case token.ADD:
			if l > math.MaxUint64-r {
				return 0, false
			}
			return l + r, true
		case token.SUB:
			if l < r {
				return 0, false
			}
			return l - r, true
		case token.MUL:
			if r != 0 && l > math.MaxUint64/r {
				return 0, false
			}
			return l * r, true
		case token.QUO:
			if r == 0 {
				return 0, false
			}
			return l / r, true
		case token.SHL:
			if l > math.MaxUint64>>r {
				return 0, false
			}
			return l << r, true
		case token.SHR:
			return l >> r, true
		}
	}
	return 0, false
}

func parseFile(path string) *ast.File {
	f, err := parser.ParseFile(token.NewFileSet(), path, nil, 0)
	if err != nil {
		panic(fmt.Errorf("parse %s: %w", path, err))
	}
	return f
}

// Resolve forward references locally. Only qualified names cross package boundaries.
func loadConsts(values env, prefix string, snapshot *ast.File, files ...*ast.File) []string {
	local := maps.Clone(values)
	type binding struct {
		name  string
		expr  ast.Expr
		index uint64
	}
	var pending []binding
	var tables []string
	for _, file := range files {
		for _, decl := range file.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.CONST {
				continue
			}
			var exprs []ast.Expr
			var isTable bool
			for index, spec := range gd.Specs {
				vs := spec.(*ast.ValueSpec)
				if len(vs.Values) != 0 {
					exprs = vs.Values
					isTable = vs.Type != nil && render(vs.Type) == "Table"
				}
				if len(exprs) != len(vs.Names) {
					panic("invalid constant declaration")
				}
				for i, name := range vs.Names {
					if isTable && file == snapshot {
						tables = append(tables, name.Name)
					}
					pending = append(pending, binding{name.Name, exprs[i], uint64(index)})
				}
			}
		}
	}
	for len(pending) > 0 {
		unresolved := pending[:0]
		for _, b := range pending {
			local["iota"] = b.index
			v, ok := local.eval(b.expr)
			if !ok {
				unresolved = append(unresolved, b)
				continue
			}
			local[b.name] = v
			values[prefix+b.name] = v
		}
		if len(unresolved) == len(pending) {
			break
		}
		pending = unresolved
	}
	return tables
}

func extractByteArrayVar(file *ast.File, varName string) []uint64 {
	for _, decl := range file.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			continue
		}
		for _, spec := range gd.Specs {
			vs := spec.(*ast.ValueSpec)
			for i, name := range vs.Names {
				if name.Name != varName || i >= len(vs.Values) {
					continue
				}
				cl, ok := vs.Values[i].(*ast.CompositeLit)
				if !ok {
					panic("expected composite literal for " + varName)
				}
				array, ok := cl.Type.(*ast.ArrayType)
				if !ok || array.Len == nil || render(array.Elt) != "byte" {
					panic("expected byte array for " + varName)
				}
				e := env{}
				size := uint64(len(cl.Elts))
				if _, inferred := array.Len.(*ast.Ellipsis); !inferred {
					size, ok = e.eval(array.Len)
					if !ok || size < uint64(len(cl.Elts)) {
						panic("invalid array length for " + varName)
					}
				}
				out := make([]uint64, size)
				for i, elt := range cl.Elts {
					v, ok := e.eval(elt)
					if !ok || v > 255 {
						panic("invalid byte element in " + varName)
					}
					out[i] = v
				}
				return out
			}
		}
	}
	panic("missing var " + varName)
}

func extractBudgetFields(file *ast.File, varName string) (perClient, total uint64) {
	e := env{}
	for _, decl := range file.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			continue
		}
		for _, spec := range gd.Specs {
			vs := spec.(*ast.ValueSpec)
			for i, name := range vs.Names {
				if name.Name != varName || i >= len(vs.Values) {
					continue
				}
				cl, ok := vs.Values[i].(*ast.CompositeLit)
				if !ok {
					panic("expected Budget literal for " + varName)
				}
				for _, elt := range cl.Elts {
					kv, ok := elt.(*ast.KeyValueExpr)
					if !ok {
						continue
					}
					k := render(kv.Key)
					if k == "PerClient" {
						v, ok := e.eval(kv.Value)
						if !ok {
							panic("review PerClient")
						}
						perClient = v
					}
					if k == "Total" {
						v, ok := e.eval(kv.Value)
						if !ok {
							panic("review Total")
						}
						total = v
					}
				}
				if perClient == 0 || total == 0 {
					panic("incomplete DefaultBudget")
				}
				return perClient, total
			}
		}
	}
	panic("missing " + varName)
}

func countStructAtomicPointers(file *ast.File, structName, fieldName, targetType string) uint64 {
	var found uint64
	for _, decl := range file.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.TYPE {
			continue
		}
		for _, spec := range gd.Specs {
			ts := spec.(*ast.TypeSpec)
			if ts.Name.Name != structName {
				continue
			}
			st, ok := ts.Type.(*ast.StructType)
			if !ok {
				panic(structName + " is not a struct")
			}
			for _, f := range st.Fields.List {
				for _, n := range f.Names {
					if n.Name == fieldName {
						got := render(f.Type)
						want := "atomic.Pointer[" + targetType + "]"
						if got != want {
							panic(fmt.Sprintf("%s.%s has type %s, want %s", structName, fieldName, got, want))
						}
						found++
					}
				}
			}
		}
	}
	if found != 1 {
		panic(fmt.Sprintf("expected single %s.%s slot, found %d", structName, fieldName, found))
	}
	return found
}

func findFunc(file *ast.File, recvType, name string) *ast.FuncDecl {
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name.Name != name {
			continue
		}
		if recvType == "" {
			if fn.Recv == nil {
				return fn
			}
			continue
		}
		if fn.Recv != nil && len(fn.Recv.List) == 1 && render(fn.Recv.List[0].Type) == recvType {
			return fn
		}
	}
	panic(fmt.Sprintf("missing function (%s).%s", recvType, name))
}

func callOrder(fn *ast.FuncDecl, names ...string) []string {
	want := map[string]bool{}
	for _, n := range names {
		want[n] = true
	}
	var seen []string
	var visit func(ast.Node) bool
	visit = func(n ast.Node) bool {
		// Creating a function value does not execute its body.
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		// The function and arguments are evaluated before the call.
		ast.Inspect(call.Fun, visit)
		for _, arg := range call.Args {
			ast.Inspect(arg, visit)
		}
		if lit, ok := ast.Unparen(call.Fun).(*ast.FuncLit); ok {
			ast.Inspect(lit.Body, visit)
		}
		switch f := call.Fun.(type) {
		case *ast.Ident:
			if want[f.Name] {
				seen = append(seen, f.Name)
			}
		case *ast.SelectorExpr:
			if want[f.Sel.Name] {
				seen = append(seen, f.Sel.Name)
			}
		}
		return false
	}
	ast.Inspect(fn.Body, visit)
	return seen
}

func precedes(calls []string, first, second string) bool {
	i := slices.Index(calls, first)
	return i >= 0 && i < slices.Index(calls, second)
}

func mustVal(e env, key string) uint64 {
	v, ok := e[key]
	if !ok {
		panic("missing extracted constant: " + key)
	}
	return v
}

func fmtNatList(vals []uint64) string {
	parts := make([]string, len(vals))
	for i, v := range vals {
		parts[i] = strconv.FormatUint(v, 10)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func main() {
	if len(os.Args) != 2 {
		panic("expected selected node directory")
	}
	root := os.Args[1]

	// Seed standard Ethereum hash length (common.HashLength = 32 bytes).
	values := env{
		"common.HashLength": 32,
	}

	// Parse cross-package constants first.
	schemaFile := parseFile(filepath.Join(root, "core/rawdb/schema.go"))
	loadConsts(values, "rawdb.", nil, schemaFile)
	loadConsts(values, "ghosttree.", nil,
		parseFile(filepath.Join(root, "core/ghosttree/depth_32.go")),
		parseFile(filepath.Join(root, "core/ghosttree/pages.go")),
		parseFile(filepath.Join(root, "core/ghosttree/history.go")),
		parseFile(filepath.Join(root, "core/ghosttree/serve.go")),
		parseFile(filepath.Join(root, "core/ghosttree/buckets.go")))

	// Parse core/ghostpir source files.
	wireFile := parseFile(filepath.Join(root, "core/ghostpir/wire.go"))
	snapshotFile := parseFile(filepath.Join(root, "core/ghostpir/snapshot.go"))
	bulkFile := parseFile(filepath.Join(root, "core/ghostpir/bulk.go"))
	tableNames := loadConsts(values, "", snapshotFile,
		parseFile(filepath.Join(root, "core/ghostpir/params.go")),
		wireFile, snapshotFile, bulkFile,
		parseFile(filepath.Join(root, "core/ghostpir/tables.go")),
		parseFile(filepath.Join(root, "core/ghostpir/index.go")),
		parseFile(filepath.Join(root, "core/ghostpir/databases.go")),
		parseFile(filepath.Join(root, "core/ghostpir/capacity.go")))

	budgetFile := parseFile(filepath.Join(root, "core/ghostpir/budget.go"))
	serverFile := parseFile(filepath.Join(root, "core/ghostpir/server.go"))

	// Extract wire magic bytes and default request budget.
	queryMagic := extractByteArrayVar(wireFile, "queryMagic")
	answerMagic := extractByteArrayVar(wireFile, "answerMagic")
	defaultPerClient, defaultTotal := extractBudgetFields(budgetFile, "DefaultBudget")

	// Verify AST structural gates:
	// 1. Snapshotter and BulkServer each hold exactly one atomic snapshot pointer.
	snapshotterSlots := countStructAtomicPointers(snapshotFile, "Snapshotter", "cur", "Snapshot")
	bulkServerSlots := countStructAtomicPointers(bulkFile, "BulkServer", "cur", "bulkState")

	// 2. decodeQuery validates the wire header before unpacking coefficients.
	decodeCalls := callOrder(findFunc(wireFile, "", "decodeQuery"), "checkHeader", "unpackBits")
	if !precedes(decodeCalls, "checkHeader", "unpackBits") {
		panic("review decodeQuery header check order")
	}

	// 3. Server.AnswerContext decodes and bounds the query before answerDecoded.
	ansCalls := callOrder(findFunc(serverFile, "*Server", "AnswerContext"), "decodeQuery", "answerDecoded")
	if !precedes(ansCalls, "decodeQuery", "answerDecoded") {
		panic("review Server.AnswerContext decode order")
	}

	// 4. BulkServer.QueryContext checks client budget, locks, decodes query, commits total, then answers.
	want := []string{"chargeClient", "TryLock", "decodeQuery", "commitTotal", "answerDecoded"}
	qCalls := callOrder(findFunc(serverFile, "*BulkServer", "QueryContext"), want...)
	if !slices.Equal(qCalls, want) {
		panic(fmt.Sprintf("review BulkServer.QueryContext call order: %v", qCalls))
	}

	fmt.Println("-- Extracted from the pinned node Go AST by project.go.")
	fmt.Println("-- Structural checks: Snapshotter/BulkServer single atomic slot,")
	fmt.Println("-- decodeQuery header-before-unpack, AnswerContext/QueryContext decode-before-work.")
	fmt.Println("namespace Ghost.PIRProtocol")
	fmt.Println()
	fmt.Printf("def logN : Nat := %d\n", mustVal(values, "LogN"))
	fmt.Printf("def ringN : Nat := %d\n", mustVal(values, "N"))
	fmt.Printf("def modulusQ : Nat := %d\n", mustVal(values, "Q"))
	fmt.Printf("def qBits : Nat := %d\n", mustVal(values, "QBits"))
	fmt.Printf("def pBits : Nat := %d\n", mustVal(values, "PBits"))
	fmt.Printf("def delta : Nat := %d\n", mustVal(values, "Delta"))
	fmt.Printf("def answerBits : Nat := %d\n", mustVal(values, "AnswerBits"))
	fmt.Printf("def answerMask : Nat := %d\n", mustVal(values, "answerMask"))
	fmt.Printf("def cellBytes : Nat := %d\n", mustVal(values, "CellBytes"))
	fmt.Printf("def maxCols : Nat := %d\n", mustVal(values, "MaxCols"))
	fmt.Printf("def maxRows : Nat := %d\n", mustVal(values, "MaxRows"))
	fmt.Printf("def errorEta : Nat := %d\n", mustVal(values, "errorEta"))
	fmt.Println()
	fmt.Printf("def headerBytes : Nat := %d\n", mustVal(values, "headerBytes"))
	fmt.Printf("def queryMagic : List Nat := %s\n", fmtNatList(queryMagic))
	fmt.Printf("def answerMagic : List Nat := %s\n", fmtNatList(answerMagic))
	fmt.Println()
	fmt.Printf("def snapshotInterval : Nat := %d\n", mustVal(values, "SnapshotInterval"))
	fmt.Printf("def tableCount : Nat := %d\n", len(tableNames))
	fmt.Printf("def snapshotEntryBytes : Nat := %d\n", mustVal(values, "snapshotEntryBytes"))
	fmt.Printf("def snapshotterSlots : Nat := %d\n", snapshotterSlots)
	fmt.Printf("def bulkServerSlots : Nat := %d\n", bulkServerSlots)
	fmt.Println()
	fmt.Printf("def topLevel : Nat := %d\n", mustVal(values, "TopLevel"))
	fmt.Printf("def tagEntryBytes : Nat := %d\n", mustVal(values, "TagEntryBytes"))
	fmt.Printf("def markerEntryBytes : Nat := %d\n", mustVal(values, "MarkerEntryBytes"))
	fmt.Printf("def hintSlots : Nat := %d\n", mustVal(values, "HintSlots"))
	fmt.Printf("def hintEntryBytes : Nat := %d\n", mustVal(values, "HintEntryBytes"))
	fmt.Printf("def hintBucketHeaderBytes : Nat := %d\n", mustVal(values, "hintBucketHeader"))
	fmt.Printf("def hintBucketRecordSize : Nat := %d\n", mustVal(values, "HintBucketRecordSize"))
	fmt.Printf("def hintOverflowRecordSize : Nat := %d\n", mustVal(values, "HintOverflowRecordSize"))
	fmt.Printf("def indexBucketRecordSize : Nat := %d\n", mustVal(values, "IndexBucketRecordSize"))
	fmt.Printf("def maxIndexBucketBits : Nat := %d\n", mustVal(values, "maxIndexBucketBits"))
	fmt.Printf("def noteRecordSize : Nat := %d\n", mustVal(values, "NoteRecordSize"))
	fmt.Println()
	fmt.Printf("def defaultPerClient : Nat := %d\n", defaultPerClient)
	fmt.Printf("def defaultTotal : Nat := %d\n", defaultTotal)
	fmt.Printf("def fixedMiB : Nat := %d\n", mustVal(values, "fixedMiB"))
	fmt.Printf("def maxMiB : Nat := %d\n", mustVal(values, "maxMiB"))
	fmt.Printf("def recordKiB : Nat := %d\n", mustVal(values, "recordKiB"))
	fmt.Println()
	fmt.Printf("def releaseDepth : Nat := %d\n", mustVal(values, "ghosttree.releaseDepth"))
	fmt.Printf("def tagBytes : Nat := %d\n", mustVal(values, "rawdb.GhostTreeTagBytes"))
	fmt.Printf("def noteBytes : Nat := %d\n", mustVal(values, "ghosttree.NoteBytes"))
	fmt.Printf("def saltBytes : Nat := %d\n", mustVal(values, "ghosttree.SaltBytes"))
	fmt.Printf("def pageLeaves : Nat := %d\n", mustVal(values, "ghosttree.PageLeaves"))
	fmt.Printf("def pageLevels : Nat := %d\n", mustVal(values, "ghosttree.PageLevels"))
	fmt.Printf("def pageSetPages : Nat := %d\n", mustVal(values, "ghosttree.PageSetPages"))
	fmt.Printf("def tailPages : Nat := %d\n", mustVal(values, "ghosttree.TailPages"))
	fmt.Println()
	fmt.Println("end Ghost.PIRProtocol")
}
