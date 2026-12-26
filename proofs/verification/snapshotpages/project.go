// Project the checked restore paths and prepare a test-only copy of the
// actual page loop whose history receiver records the requests.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/packages"
)

const module = "github.com/ethereum/go-ethereum/"

func require(ok bool, why string) {
	if !ok {
		panic("review snapshot page projection: " + why)
	}
}

func show(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return buf.String()
}

func compact(s string) string { return strings.Join(strings.Fields(s), "") }

// Match in execution order. The source pins independently bind the rest
// of each file, including all error returns.
func ordered(f *ast.FuncDecl, pieces ...string) {
	s := compact(show(f.Body))
	for _, part := range pieces {
		var ok bool
		_, s, ok = strings.Cut(s, compact(part))
		require(ok, f.Name.Name+" missing or reordered "+part)
	}
}

func function(pkg *packages.Package, filename, name, receiver string) *ast.FuncDecl {
	for _, file := range pkg.Syntax {
		if filepath.Base(pkg.Fset.Position(file.Pos()).Filename) != filename {
			continue
		}
		for _, decl := range file.Decls {
			f, ok := decl.(*ast.FuncDecl)
			if !ok || f.Name.Name != name {
				continue
			}
			sig := pkg.TypesInfo.Defs[f.Name].Type().(*types.Signature)
			got := ""
			if sig.Recv() != nil {
				got = sig.Recv().Type().String()
			}
			if got != receiver {
				continue // Multiple receiver types can have a Release method.
			}
			ast.Inspect(f.Body, func(n ast.Node) bool {
				switch e := n.(type) {
				case *ast.IfStmt:
					typ := pkg.TypesInfo.TypeOf(e.Cond).Underlying().(*types.Basic)
					require(typ.Info()&types.IsBoolean != 0, show(e.Cond))
				case *ast.SelectorExpr:
					obj := pkg.TypesInfo.Uses[e.Sel]
					require(obj != nil, show(e))
					if sel := pkg.TypesInfo.Selections[e]; sel != nil {
						require(sel.Obj() == obj, show(e))
					} else if id, ok := e.X.(*ast.Ident); ok {
						if path := map[string]string{"ghosttree": "core/ghosttree", "rawdb": "core/rawdb", "common": "common"}[id.Name]; path != "" {
							require(obj.Pkg().Path() == module+path, show(e))
						}
					}
				}
				return true
			})
			return f
		}
	}
	panic("missing " + receiver + " " + name)
}

func value(v constant.Value) uint64 {
	n, ok := constant.Uint64Val(constant.ToInt(v))
	require(ok, "integer constant")
	return n
}

func number(p *packages.Package, name string) uint64 {
	return value(p.Types.Scope().Lookup(name).(*types.Const).Val())
}

func checkLoop(f *ast.FuncDecl) {
	ordered(f, "roots, err := h.PageRoots(kind, index, anchor)",
		"if err != nil { return nil, err }", "n := len(roots)",
		"pages: make([][]ghosttree.PageEntry, n)",
		"for start := 0; start < n; {",
		"size := min(ghosttree.PageSetPages, n-start)",
		"if start > 0 && size < ghosttree.PageSetPages {",
		"size = 1", "page, err := h.Page(kind, index, uint32(start), anchor)",
		"if err != nil { return nil, err }", "set = []*ghosttree.TreePage{page}",
		"else { want := make([]uint32, size)",
		"for i := range want { want[i] = uint32(start + i) }",
		"set, err = h.PageSet(kind, index, want, anchor)",
		"if err != nil { return nil, err }",
		"if len(set) != size", "for i, page := range set { p := start + i",
		"if page.Page != uint32(p) || page.Kind != kind || page.TreeIndex != index || int(page.Filled) != len(page.Entries)",
		"tr.pages[p] = page.Entries", "tr.count += uint64(len(page.Entries))",
		"start += size", "return tr, nil")
}

func checkWitnesses(f *ast.FuncDecl) {
	ordered(f,
		"if uint64(len(pages)) > (uint64(1)<<m.depth)/ghosttree.PageLeaves",
		"count := 0", "for p, leaves := range pages",
		"if len(leaves) == 0 || len(leaves) > ghosttree.PageLeaves || (p < len(pages)-1 && len(leaves) != ghosttree.PageLeaves)",
		"lower[p] = m.levels(0, ghosttree.PageLevels, leaves)",
		"count += len(leaves)", "if roots == nil", "roots[p] = m.top(0, lower[p])",
		"if len(roots) != len(pages)",
		"upper := m.levels(ghosttree.PageLevels, m.depth-ghosttree.PageLevels, roots)",
		"root := m.top(ghosttree.PageLevels, upper)",
		"size := m.depth * common.HashLength", "if withLeaf { size += common.HashLength }",
		"if count == 0 { return nil, root, nil }",
		"out := make([][]byte, 0, count)",
		"suffix := make([]byte, 0, (m.depth-ghosttree.PageLevels)*common.HashLength)",
		"for p, leaves := range pages", "if m.top(0, lower[p]) != roots[p]",
		"suffix = suffix[:0]",
		"for k := 0; k < m.depth-ghosttree.PageLevels; k++ { s := m.sibling(ghosttree.PageLevels, upper, k, uint64(p)>>k) suffix = append(suffix, s[:]...) }",
		"slab := make([]byte, len(leaves)*size)", "for off, leaf := range leaves",
		"rec := slab[off*size : off*size : (off+1)*size]",
		"if withLeaf { rec = append(rec, leaf[:]...) }",
		"for k := 0; k < ghosttree.PageLevels; k++ { s := m.sibling(0, lower[p], k, uint64(off)>>k) rec = append(rec, s[:]...) }",
		"rec = append(rec, suffix...)", "out = append(out, rec)", "return out, root, nil")
}

func checkHints(f *ast.FuncDecl) {
	ordered(f, "for _, set := range dbs.Notes",
		"roots, err := h.PageRoots(set.Kind, set.TreeIndex, dbs.Anchor)",
		"if err != nil { return nil, err }",
		"if ghosttree.RootFromPageRoots(set.Kind, roots) != set.Root { return nil, fmt.Errorf(",
		"tags := make([][ghosttree.TagBytes]byte, len(set.Records))",
		"for i, note := range set.Records { copy(tags[i][:], note[common.HashLength:]) }",
		"t, err := NewHintTable(set.Kind, set.TreeIndex, tags)",
		"if err != nil { return nil, err }", "out = append(out, t)", "return out, nil")
}

// All controls change only an in-memory copy of an already typed syntax
// tree. They must fail the structural check even after file pins pass.
func reject(f *ast.FuncDecl, match func(*ast.FuncDecl), expression string, change token.Token) {
	var target *ast.BinaryExpr
	ast.Inspect(f.Body, func(n ast.Node) bool {
		if b, ok := n.(*ast.BinaryExpr); ok && compact(show(b)) == compact(expression) {
			require(target == nil, "ambiguous control")
			target = b
		}
		return true
	})
	require(target != nil && target.Op != change, expression)
	saved := target.Op
	defer func() {
		target.Op = saved
		detail := fmt.Sprint(recover())
		require(strings.HasPrefix(detail, "review snapshot page projection: "+f.Name.Name+" missing or reordered "), "accepted control "+expression)
	}()
	target.Op = change
	match(f)
}

// Probe whether removing a cleanup or handoff step changes the projection.
func rejectOmission(f *ast.FuncDecl, match func(*ast.FuncDecl), statement string) {
	var target *ast.BlockStmt
	var at int
	ast.Inspect(f.Body, func(n ast.Node) bool {
		if block, ok := n.(*ast.BlockStmt); ok {
			for i, stmt := range block.List {
				if compact(show(stmt)) == compact(statement) {
					require(target == nil, "ambiguous statement control")
					target, at = block, i
				}
			}
		}
		return true
	})
	require(target != nil, statement)
	saved := target.List
	defer func() {
		target.List = saved
		detail := fmt.Sprint(recover())
		require(strings.HasPrefix(detail, "review snapshot page projection: "+f.Name.Name+" missing or reordered "), "accepted omission "+statement)
	}()
	target.List = append(saved[:at:at], saved[at+1:]...)
	match(f)
}

func traceCopy(f *ast.FuncDecl, target string) {
	sig := "func readTree(h *ghosttree.History,"
	decl := show(f)
	require(strings.HasPrefix(decl, sig), "page loop signature")
	decl = "func tracedReadTree(h *pageRecorder," + strings.TrimPrefix(decl, sig)
	src := `package ghostpir

import (
    "fmt"
    "github.com/ethereum/go-ethereum/common"
    "github.com/ethereum/go-ethereum/core/ghosttree"
)

` + decl
	if err := os.WriteFile(target, []byte(src), 0600); err != nil {
		panic(err)
	}
}

func checkHistory(tree *packages.Package) {
	history := func(name string) *ast.FuncDecl {
		return function(tree, "serve.go", name, "*"+module+"core/ghosttree.History")
	}
	for _, name := range []string{"Page", "PageSet", "PageRoots", "PageRootTail"} {
		ordered(history(name), "h.lock.RLock()", "defer h.lock.RUnlock()", "v, err := h.view(kind, treeIndex, anchor)")
	}
	ordered(history("PageSet"), "if len(pages) == 0 || len(pages) > PageSetPages",
		"if uint64(p) >= h.p.pagesPerTree() || (i > 0 && p <= pages[i-1])",
		"v, err := h.view(kind, treeIndex, anchor)", "if count == 0", "if count <= PageSetPages",
		"if uint64(len(pages)) != count || pages[0] != 0 || uint64(pages[len(pages)-1]) != count-1",
		"else if len(pages) != PageSetPages || uint64(pages[len(pages)-1]) >= count",
		"for _, p := range pages", "page, err := h.readPage(kind, treeIndex, p, v)", "out = append(out, page)")
	ordered(history("Page"), "if uint64(page) >= h.p.pagesPerTree()",
		"v, err := h.view(kind, treeIndex, anchor)", "if err != nil { return nil, err }",
		"return h.readPage(kind, treeIndex, page, v)")
	ordered(history("view"), "number, header, err := h.canonicalHeader(anchor)",
		"if err != nil", "return nil, err", "if cached := h.cachedView(key); cached != nil",
		"roots, err := h.pageRoots(kind, treeIndex, count)",
		"if got := rootFromPageRoots(h.p, kind, roots); got != *want",
		"h.storeView(key, v)")
	ordered(history("PageRoots"), "v, err := h.view(kind, treeIndex, anchor)",
		"if err != nil { return nil, err }", "return slices.Clone(v.roots), nil")
	ordered(history("readPage"), "if uint64(page) >= uint64(len(v.roots))",
		"first := uint64(page) * PageLeaves", "end := min(v.count, first+PageLeaves)",
		"out.Entries = make([]PageEntry, end-first)", "leaves := make([]common.Hash, end-first)",
		"if err := h.readLeaves(kind, treeIndex, first, leaves, out.Entries); err != nil { return nil, err }",
		"if PageRoot(kind, leaves) != v.roots[page]",
		"out.Filled = uint32(len(out.Entries))")
	ordered(history("MarkerPage"), "h.lock.RLock()", "defer h.lock.RUnlock()", "number, _, err := h.canonicalHeader(anchor)",
		"if err := h.covers(anchor, number); err != nil", "count, err := h.countAt(kind, index, number)",
		"first := uint64(page) * PageLeaves", "if first >= count { return out, nil }",
		"end := min(count, first+PageLeaves)", "out.Markers = make([]common.Hash, end-first)",
		"if err := h.readLeaves(kind, index, first, out.Markers, nil); err != nil { return nil, err }",
		"return out, nil")
	roots := history("pageRoots")
	checkPageRoots(roots)
	reject(roots, checkPageRoots, "count / PageLeaves", token.MUL)
	reject(roots, checkPageRoots, "full >= minLeafScan", token.GTR)
	reject(roots, checkPageRoots, "end-first == PageLeaves", token.NEQ)
	rejectOmission(roots, checkPageRoots, "roots = roots[:n]")
	ordered(history("mustRead"), "enc, err := h.encoded(s)", "if err != nil { return stored{}, err }",
		"if enc == nil { return stored{}, fmt.Errorf(", "ErrCorruptHistory, s.kind, s.treeIndex, s.position)",
		"return storedValue(enc)")
	ordered(function(tree, "history.go", "encoded", "*"+module+"core/ghosttree.History"),
		"return rawdb.ReadGhostTreeLeaf(h.db, uint8(s.kind), s.treeIndex, s.position)")
	ordered(function(tree, "history.go", "storedValue", ""),
		"if len(enc) != storedSize && len(enc) != storedSaltedSize",
		"number: binary.BigEndian.Uint64(enc)", "copy(s.leaf[:], enc[8:])",
		"copy(s.note[:], enc[8+common.HashLength:storedSize])", "if len(enc) == storedSaltedSize",
		"s.salt = new([SaltBytes]byte)", "copy(s.salt[:], enc[storedSize:])", "return s, nil")
}

func checkPageRoots(f *ast.FuncDecl) {
	ordered(f, "pages := (count + PageLeaves - 1) / PageLeaves", "roots := make([]common.Hash, 0, pages)",
		"if full := count / PageLeaves; full >= minLeafScan {",
		"n, err := rawdb.ReadGhostTreePageRootPrefix(h.db, uint8(kind), treeIndex, roots[:full])",
		"if err != nil { return nil, err }", "roots = roots[:n] }",
		"for pg := uint64(len(roots)); pg < pages; pg++",
		"first := pg * PageLeaves", "end := min(count, first+PageLeaves)",
		"if end-first == PageLeaves { root, ok, err := rawdb.ReadGhostTreePageRoot(h.db, uint8(kind), treeIndex, uint32(pg))",
		"if err != nil { return nil, err }", "if ok { roots = append(roots, root) continue } }",
		"leaves := make([]common.Hash, end-first)",
		"if err := h.readLeaves(kind, treeIndex, first, leaves, nil); err != nil { return nil, err }",
		"roots = append(roots, PageRoot(kind, leaves)) }", "return roots, nil")
}

func checkPrefix(f *ast.FuncDecl) {
	ordered(f, "if uint64(len(dst)) > 1<<32 { return 0, nil }",
		"for first := 0; first < len(dst); {", "end := first + min(4096, len(dst)-first)",
		"reader, err := openGhostTreeRange(db,ghostTreePageRootPrefix,kind,treeIndex,uint32(first))",
		"if err != nil || reader == nil { return first, err }",
		"next, err := reader.copyPageRoots(dst, first, end)",
		"if err != nil || next != end { return next, err }", "first = end }", "return len(dst), nil")
}

func checkCopy(f *ast.FuncDecl) {
	ordered(f, "defer r.Release()", "for i := first; i < end; i++ {",
		"data, err := r.Next(uint32(i))",
		"if err != nil || len(data) != common.HashLength { return i, err }",
		"copy(dst[i][:], data) }", "return end, nil")
}

func checkStoredRoots(raw *packages.Package) uint64 {
	prefix := function(raw, "ghosttree_leaves.go", "ReadGhostTreePageRootPrefix", "")
	checkPrefix(prefix)
	reject(prefix, checkPrefix, "uint64(len(dst)) > 1<<32", token.GEQ)
	reject(prefix, checkPrefix, "len(dst)-first", token.ADD)
	reject(prefix, checkPrefix, "next != end", token.EQL)
	rejectOmission(prefix, checkPrefix, "first = end")
	copyRoots := function(raw, "ghosttree_leaves.go", "copyPageRoots", "*"+module+"core/rawdb.GhostTreeLeafRange")
	checkCopy(copyRoots)
	reject(copyRoots, checkCopy, "i < end", token.LEQ)
	reject(copyRoots, checkCopy, "len(data) != common.HashLength", token.EQL)
	rejectOmission(copyRoots, checkCopy, "defer r.Release()")
	rejectOmission(copyRoots, checkCopy, "copy(dst[i][:], data)")
	ordered(function(raw, "accessors_ghosttree_history.go", "ReadGhostTreePageRoot", ""),
		"data, err := readOptional(db, ghostTreePageRootKey(kind,treeIndex,page))",
		"if err != nil || data == nil { return common.Hash{}, false, err }",
		"if len(data) != common.HashLength", "return common.Hash{}, false, fmt.Errorf",
		"return common.BytesToHash(data), true, nil")
	ordered(function(raw, "schema.go", "ghostTreePageRootKey", ""),
		"return ghostTreeKey(ghostTreePageRootPrefix,kind,treeIndex,page)")
	body := prefix.Body.List[1].(*ast.ForStmt).Body
	step := body.List[0].(*ast.AssignStmt).Rhs[0].(*ast.BinaryExpr).Y.(*ast.CallExpr)
	pos := body.List[1].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr).Args[4]
	require(raw.TypesInfo.TypeOf(pos) == types.Typ[types.Uint32], "root page suffix type")
	return value(raw.TypesInfo.Types[step.Args[0]].Value)
}

func checkLeaves(f *ast.FuncDecl) {
	require(len(f.Body.List) == 4, "ordered read body")
	ordered(f,
		"var reader *rawdb.GhostTreeLeafRange",
		"if len(leaves) >= minLeafScan { var err error",
		"reader, err = rawdb.OpenGhostTreeLeafRange(h.db, uint8(kind), index, uint32(first))",
		"if err != nil { return err } if reader != nil { defer reader.Release() } }",
		"for i := range leaves { position := uint32(first + uint64(i))",
		"var rec stored var err error if reader != nil { var enc []byte",
		"enc, err = reader.Next(position) if err != nil { return err }",
		"if enc == nil { reader.Release() reader = nil } else { rec, err = storedValue(enc) } }",
		"if reader == nil { rec, err = h.mustRead(slot{kind, index, position}) }",
		"if err != nil { return err } leaves[i] = rec.leaf",
		"if entries != nil { entries[i] = PageEntry{Leaf: rec.leaf, Note: rec.note, Salt: rec.salt} } }",
		"return nil")
}

func checkNext(f *ast.FuncDecl) {
	require(len(f.Body.List) == 7, "leaf range body")
	ordered(f,
		"if !r.it.Next() { return nil, r.it.Error() }",
		"if err := r.it.Error(); err != nil { return nil, err }",
		"k := r.it.Key() n := len(r.prefix)",
		"if len(k) != n+4 || !bytes.Equal(k[:n], r.prefix) || binary.BigEndian.Uint32(k[n:]) != position { return nil, r.it.Error() }",
		"value := r.it.Value() return value, r.it.Error()")
}

func checkAcquire(f *ast.FuncDecl) {
	ordered(f, "d.quitLock.RLock()", "if d.closed { d.quitLock.RUnlock() return nil, pebble.ErrClosed }",
		"return &readIterator{d.NewIterator(prefix, start), d}, nil")
}

func checkRelease(f *ast.FuncDecl) {
	ordered(f, "if r.it != nil { r.it.Release() r.it = nil }")
}

func checkUnlock(f *ast.FuncDecl) {
	ordered(f, "if it.db != nil { it.Iterator.Release() it.db.quitLock.RUnlock() it.db = nil }")
}

func checkOrderedReads(tree, raw, peb *packages.Package) uint64 {
	leaves := function(tree, "leaf_range.go", "readLeaves", "*"+module+"core/ghosttree.History")
	checkLeaves(leaves)
	loop := leaves.Body.List[2].(*ast.RangeStmt)
	pos := loop.Body.List[0].(*ast.AssignStmt).Rhs[0]
	require(tree.TypesInfo.TypeOf(pos) == types.Typ[types.Uint32], "leaf position type")
	reject(leaves, checkLeaves, "len(leaves) >= minLeafScan", token.GTR)
	reject(leaves, checkLeaves, "first + uint64(i)", token.SUB)
	reject(leaves, checkLeaves, "enc == nil", token.NEQ)
	reject(leaves, checkLeaves, "entries != nil", token.EQL)
	for _, stmt := range []string{"defer reader.Release()", "reader.Release()", "reader = nil"} {
		rejectOmission(leaves, checkLeaves, stmt)
	}

	ordered(function(raw, "ghosttree_leaves.go", "OpenGhostTreeLeafRange", ""),
		"return openGhostTreeRange(db, ghostTreeLeafPrefix, kind, treeIndex, first)")
	open := function(raw, "ghosttree_leaves.go", "openGhostTreeRange", "")
	ordered(open, "switch d := db.(type) { case *freezerdb: kv = d.KeyValueStore case *nofreezedb: kv = d.KeyValueStore default: return nil, nil }",
		"switch kv.(type) { case *pebble.Database, *leveldb.Database: default: return nil, nil }",
		"key := ghostTreeKey(family, kind, treeIndex, first)", "offset := len(key) - 4",
		"prefix, start := key[:offset:offset], key[offset:]",
		"if d, ok := kv.(*pebble.Database); ok { var err error it, err = d.AcquireReadIterator(prefix, start)",
		"if err != nil { return nil, err } } else { it = kv.NewIterator(prefix, start) }",
		"return &GhostTreeLeafRange{it, prefix}, nil")
	offset := open.Body.List[4].(*ast.AssignStmt).Rhs[0].(*ast.BinaryExpr)
	suffix := value(raw.TypesInfo.Types[offset.Y].Value)
	ordered(function(raw, "accessors_ghosttree_history.go", "ReadGhostTreeLeaf", ""),
		"return readOptional(db, ghostTreeLeafKey(kind, treeIndex, position))")
	ordered(function(raw, "accessors_ghosttree_history.go", "readOptional", ""),
		"ok, err := db.Has(key)", "if err != nil || !ok { return nil, err }", "return db.Get(key)")
	ordered(function(raw, "schema.go", "ghostTreeLeafKey", ""),
		"return ghostTreeKey(ghostTreeLeafPrefix, kind, treeIndex, position)")
	ordered(function(raw, "schema.go", "ghostTreeKey", ""),
		"key := make([]byte, len(prefix)+1+8+4)", "copy(key, prefix)", "key[len(prefix)] = kind", "binary.BigEndian.PutUint64(key[len(prefix)+1:], treeIndex)",
		"binary.BigEndian.PutUint32(key[len(prefix)+9:], n)", "return key")
	next := function(raw, "ghosttree_leaves.go", "Next", "*"+module+"core/rawdb.GhostTreeLeafRange")
	checkNext(next)
	reject(next, checkNext, "len(k) != n+4", token.EQL)
	reject(next, checkNext, "binary.BigEndian.Uint32(k[n:]) != position", token.EQL)
	release := function(raw, "ghosttree_leaves.go", "Release", "*"+module+"core/rawdb.GhostTreeLeafRange")
	checkRelease(release)
	rejectOmission(release, checkRelease, "r.it.Release()")
	rejectOmission(release, checkRelease, "r.it = nil")
	acquire := function(peb, "read_iterator.go", "AcquireReadIterator", "*"+module+"ethdb/pebble.Database")
	checkAcquire(acquire)
	rejectOmission(acquire, checkAcquire, "d.quitLock.RLock()")
	rejectOmission(acquire, checkAcquire, "d.quitLock.RUnlock()")
	unlock := function(peb, "read_iterator.go", "Release", "*"+module+"ethdb/pebble.readIterator")
	checkUnlock(unlock)
	rejectOmission(unlock, checkUnlock, "it.db.quitLock.RUnlock()")
	rejectOmission(unlock, checkUnlock, "it.Iterator.Release()")
	return suffix
}

func checkBackends(peb, level *packages.Package) {
	database := "*" + module + "ethdb/pebble.Database"
	iterator := "*" + module + "ethdb/pebble.pebbleIterator"
	ordered(function(peb, "pebble.go", "Close", database), "d.quitLock.Lock()", "defer d.quitLock.Unlock()",
		"if d.closed { return nil }", "d.closed = true", "return d.db.Close()")
	ordered(function(peb, "pebble.go", "NewIterator", database),
		"iter, _ := d.db.NewIter(&pebble.IterOptions{", "LowerBound: append(prefix, start...)",
		"UpperBound: upperBound(prefix)", "iter.First()", "return &pebbleIterator{iter: iter, moved: true, released: false}")
	ordered(function(peb, "pebble.go", "Next", iterator),
		"if iter.moved { iter.moved = false return iter.iter.Valid() }", "return iter.iter.Next()")
	for _, name := range []string{"Value", "Key", "Error"} {
		ordered(function(peb, "pebble.go", name, iterator), "return iter.iter."+name+"()")
	}
	ordered(function(peb, "pebble.go", "Release", iterator), "if !iter.released { iter.iter.Close() iter.released = true }")
	ordered(function(level, "leveldb.go", "NewIterator", "*"+module+"ethdb/leveldb.Database"),
		"return db.db.NewIterator(bytesPrefixRange(prefix, start), nil)")
	ordered(function(level, "leveldb.go", "bytesPrefixRange", ""),
		"r := util.BytesPrefix(prefix)", "r.Start = append(r.Start, start...)", "return r")
}

func checkBucketPage(f *ast.FuncDecl) {
	ordered(f, "if !kind.valid()", "if bits > MaxBucketBits", "if uint64(prefix) >= uint64(1)<<bits",
		"if err := h.p.pageable(); err != nil", "h.lock.RLock()", "defer h.lock.RUnlock()",
		"number, _, err := h.canonicalHeader(anchor)", "if err != nil { return nil, err }",
		"if err := h.tagged(anchor, number); err != nil { return nil, err }",
		"count, err := h.countAt(kind, treeIndex, number)", "if err != nil { return nil, err }",
		"if count == 0 && treeIndex > 0", "if want := BucketBits(count); bits != want",
		"out := &NoteBucket{Entries: []BucketEntry{}}", "if count == 0 || uint64(start) >= count { return out, nil }",
		"first, last := tagRange(bits, prefix)", "var positions []uint32",
		"if t.Position >= start { positions = append(positions, t.Position) }",
		"scan := bucketScan", "for level := uint32(0); level <= bits; level++",
		"read, err := rawdb.ScanGhostTreeTagRange(h.db, uint8(kind), uint8(level), treeIndex, first, last, count, scan, keep)",
		"if errors.Is(err, rawdb.ErrGhostTreeTagScan)", "ErrBucketTooLarge", "if err != nil", "ErrCorruptHistory,err",
		"scan -= read", "slices.Sort(positions)", "if limit > 0 && len(positions) > limit",
		"out.More, out.Next = true, positions[limit-1]+1", "positions = positions[:limit]",
		"out.Entries = make([]BucketEntry, 0, len(positions))", "var reader *rawdb.GhostTreeLeafRange", "var next uint64",
		"if denseBucket(positions) { reader, err = rawdb.OpenGhostTreeLeafRange(h.db, uint8(kind), treeIndex, positions[0])",
		"if err != nil { return nil, err } if reader != nil { next = uint64(positions[0]) defer reader.Release() } }",
		"for _, pos := range positions { var enc []byte if reader != nil { enc, err = nextBucketLeaf(reader, next, pos)",
		"if err != nil { return nil, err } if enc == nil { reader.Release() reader = nil } else { next = uint64(pos)+1 } }",
		"var rec stored if enc == nil { rec, err = h.mustRead(slot{kind, treeIndex, pos}) } else { rec, err = storedValue(enc) }",
		"if err != nil { return nil, err }", "if t := tagNumber(noteTag(&rec.note)); t < first || t > last",
		"ErrCorruptHistory, kind, treeIndex, pos)",
		"out.Entries = append(out.Entries, BucketEntry{Position: pos, PageEntry: PageEntry{Leaf: rec.leaf, Note: rec.note, Salt: rec.salt}})",
		"return out, nil")
	require(len(f.Body.List) == 28, "bucket body")
}

func checkDensity(f *ast.FuncDecl) {
	ordered(f, "if len(positions) < minLeafScan { return false }",
		"span := uint64(positions[len(positions)-1])+1-uint64(positions[0])",
		"return span <= 2*MaxBucketEntries && span <= 4*uint64(len(positions))")
}

func checkSkip(f *ast.FuncDecl) {
	ordered(f, "for ; next < uint64(pos); next++",
		"if data, err := reader.Next(uint32(next)); err != nil || data == nil { return nil,nil }",
		"if next != uint64(pos) { return nil,nil }", "return reader.Next(pos)")
}

func checkTagIndex(f *ast.FuncDecl) {
	ordered(f, "if first > last || last >= 1<<(8*GhostTreeTagBytes)", "if count == 0 { return 0,nil }",
		"prefix := ghostTreeTagTreeKey(kind, level, treeIndex)",
		"start := []byte{byte(first >> 16), byte(first >> 8), byte(first)}",
		"it := db.NewIterator(prefix,start)", "defer it.Release()", "read := 0", "for it.Next()",
		"if len(rest) != GhostTreeTagBytes+4", "if tag > last { break }",
		"if maxKeys >= 0 && read >= maxKeys { return read,ErrGhostTreeTagScan }", "read++",
		"if position := binary.BigEndian.Uint32(rest[GhostTreeTagBytes:]); uint64(position) < count",
		"keep(GhostTreeTagged{Tag: tag, Position: position})", "return read,it.Error()")
}

// Recompile the actual selection, clipping, fetch and tag checks. The
// recorder supplies successful tag-index hits and scripts the storage
// observations. Go's storedValue and the tag functions are unchanged.
func bucketTrace(page, skip *ast.FuncDecl, target string) {
	head := "package ghosttree\nimport (\"fmt\"; \"slices\"; \"" + module + "core/rawdb\")\n"
	src := head + show(skip) + "\nfunc tracedBucket(h *bucketRecorder, kind Kind, treeIndex uint64, bits, prefix uint32, count uint64, start uint32, limit int) (*NoteBucket,error) {\nvar err error\n"
	for _, stmt := range page.Body.List[13:18] {
		src += show(stmt) + "\n"
	}
	src += "for _, p := range h.hits { if uint64(p)<count {keep(rawdb.GhostTreeTagged{Position:p})} }\n"
	for _, stmt := range page.Body.List[20:] {
		src += show(stmt) + "\n"
	}
	src = strings.NewReplacer("*rawdb.GhostTreeLeafRange", "*bucketRecorder",
		"rawdb.OpenGhostTreeLeafRange(h.db,", "h.open(",
		"nextBucketLeaf(", "tracedNextBucketLeaf(").Replace(src + "}\n")
	out, err := format.Source([]byte(src))
	require(err == nil, fmt.Sprint(err))
	if err := os.WriteFile(target, out, 0600); err != nil {
		panic(err)
	}
}

func checkBuckets(tree, raw *packages.Package, target string) (uint64, uint64) {
	get := func(name string) *ast.FuncDecl { return function(tree, "buckets.go", name, "") }
	page, skip, dense := get("ReadNoteBucketPage"), get("nextBucketLeaf"), get("denseBucket")
	checkBucketPage(page)
	sig := tree.TypesInfo.Defs[page.Name].Type().(*types.Signature)
	require(sig.Params().At(6).Type() == types.Typ[types.Uint32] && sig.Params().At(7).Type() == types.Typ[types.Int], "bucket start and signed limit")
	checkSkip(skip)
	checkDensity(dense)
	span := dense.Body.List[1].(*ast.AssignStmt).Rhs[0]
	require(tree.TypesInfo.TypeOf(span) == types.Typ[types.Uint64], "bucket span type")
	bounds := dense.Body.List[2].(*ast.ReturnStmt).Results[0].(*ast.BinaryExpr)
	multiple := func(x ast.Expr) uint64 {
		factor := x.(*ast.BinaryExpr).Y.(*ast.BinaryExpr).X
		return value(tree.TypesInfo.Types[factor].Value)
	}
	ordered(get("noteTag"), "copy(tag[:], note[:TagBytes])", "return tag")
	ordered(get("tagNumber"), "return uint32(tag[0])<<16 | uint32(tag[1])<<8 | uint32(tag[2])")
	ordered(get("tagRange"), "shift := MaxBucketBits-bits", "return prefix << shift, (prefix+1)<<shift - 1")
	index := function(raw, "accessors_ghosttree_tags.go", "ScanGhostTreeTagRange", "")
	checkTagIndex(index)

	reject(index, checkTagIndex, "uint64(position) < count", token.LEQ)
	reject(dense, checkDensity, "len(positions) < minLeafScan", token.LEQ)
	reject(dense, checkDensity, "span <= 2*MaxBucketEntries", token.LSS)
	reject(dense, checkDensity, "span <= 4*uint64(len(positions))", token.LSS)
	reject(skip, checkSkip, "next < uint64(pos)", token.LEQ)
	reject(skip, checkSkip, "next != uint64(pos)", token.EQL)
	reject(skip, checkSkip, "err != nil || data == nil", token.LAND)
	reject(page, checkBucketPage, "t.Position >= start", token.GTR)
	reject(page, checkBucketPage, "len(positions) > limit", token.GEQ)
	reject(page, checkBucketPage, "uint64(pos) + 1", token.SUB)
	reject(page, checkBucketPage, "t < first || t > last", token.LAND)
	for _, stmt := range []string{"slices.Sort(positions)", "positions = positions[:limit]", "defer reader.Release()", "reader.Release()", "reader = nil"} {
		rejectOmission(page, checkBucketPage, stmt)
	}
	bucketTrace(page, skip, target)
	return multiple(bounds.X), multiple(bounds.Y)
}

func main() {
	cfg := packages.Config{
		Mode: packages.LoadSyntax, BuildFlags: []string{"-mod=readonly"},
		ParseFile: func(fs *token.FileSet, path string, src []byte) (*ast.File, error) {
			return parser.ParseFile(fs, path, src, parser.SkipObjectResolution)
		},
	}
	pkgs, err := packages.Load(&cfg, "./core/ghostpir", "./core/ghosttree", "./common", "./core/rawdb", "./ethdb/pebble", "./ethdb/leveldb")
	require(err == nil && len(pkgs) == 6 && packages.PrintErrors(pkgs) == 0, fmt.Sprint(err))
	byPath := map[string]*packages.Package{}
	for _, pkg := range pkgs {
		byPath[pkg.PkgPath] = pkg
	}
	pir, tree, common := byPath[module+"core/ghostpir"], byPath[module+"core/ghosttree"], byPath[module+"common"]
	require(tree != nil && pir != nil && common != nil, "node packages")
	raw, peb := byPath[module+"core/rawdb"], byPath[module+"ethdb/pebble"]
	level := byPath[module+"ethdb/leveldb"]
	require(raw != nil && peb != nil && level != nil, "ordered read packages")
	checkBackends(peb, level)
	suffix := checkOrderedReads(tree, raw, peb)
	rootLimit := checkStoredRoots(raw)
	span, density := checkBuckets(tree, raw, os.Args[2])
	checkHistory(tree)
	loop := function(pir, "databases.go", "readTree", "")
	checkLoop(loop)
	next := loop.Body.List[4].(*ast.ForStmt)
	require(pir.TypesInfo.TypeOf(next.Cond.(*ast.BinaryExpr).X) == types.Typ[types.Int], "page cursor")
	single := next.Body.List[2].(*ast.IfStmt)
	call := single.Body.List[1].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr)
	require(pir.TypesInfo.TypeOf(call.Args[2]) == types.Typ[types.Uint32], "single page width")
	witness := function(pir, "databases.go", "witnessRecords", module+"core/ghostpir.merkle")
	checkWitnesses(witness)
	hints := function(pir, "snapshot.go", "snapshotHints", "")
	checkHints(hints)
	reject(loop, checkLoop, "size < ghosttree.PageSetPages", token.LEQ)
	reject(loop, checkLoop, "page.Page != uint32(p)", token.EQL)
	reject(witness, checkWitnesses, "uint64(p)>>k", token.SHL)
	reject(hints, checkHints, "ghosttree.RootFromPageRoots(set.Kind, roots) != set.Root", token.EQL)
	traceCopy(loop, os.Args[1])

	ordered(function(pir, "snapshot.go", "buildSnapshotAt", ""),
		"dbs, err := BuildDatabases(h, hash)", "if err != nil { return nil, err }",
		"hints, err := snapshotHints(h, dbs)", "if err != nil { return nil, err }",
		"if last == nil || last.Root != want", "snap := &Snapshot{Databases: dbs, Hints: hints}",
		"for _, t := range hints", "t.BucketRecords()", "t.OverflowRecords()")
	ordered(function(pir, "databases.go", "BuildDatabases", ""),
		"depth := ghosttree.Release.Depth", "for _, kind := range []ghosttree.Kind{ghosttree.Coin, ghosttree.Data}",
		"trees, err := readTrees(h, kind, anchor)", "leaves[p][i] = page[i].Leaf",
		"withLeaf := kind == ghosttree.Data", "recs, root, err := m.witnessRecords(leaves, tr.roots, withLeaf)",
		"if want := ghosttree.RootFromPageRoots(kind, tr.roots); root != want",
		"Records: noteRecords(tr)", "recs, root, err := m.witnessRecords(pages, nil, true)")
	ordered(function(pir, "databases.go", "noteRecords", ""),
		"slab := make([]byte, int(tr.count)*NoteRecordSize)",
		"for _, page := range tr.pages", "for i := range page",
		"rec := slab[:NoteRecordSize:NoteRecordSize]", "slab = slab[NoteRecordSize:]",
		"copy(rec, page[i].Leaf[:])", "copy(rec[common.HashLength:], page[i].Note[:])",
		"if salt := page[i].Salt; salt != nil", "rec[common.HashLength+ghosttree.NoteBytes] = 1",
		"copy(rec[common.HashLength+ghosttree.NoteBytes+1:], salt[:])", "out = append(out, rec)")
	ordered(function(pir, "tables.go", "BuildHintTables", ""),
		"trees, err := readTrees(h, kind, anchor)", "for _, page := range tr.pages",
		"copy(tag[:], page[i].Note[:ghosttree.TagBytes])", "tags = append(tags, tag)",
		"t, err := NewHintTable(kind, tr.index, tags)")
	table := function(pir, "tables.go", "NewHintTable", "")
	ordered(table, "count := uint64(len(tags))", "if count > uint64(1)<<32",
		"for pos, tag := range tags", "k := HintBucketOf(count, tag)",
		"e := HintEntry{Tag: tag, Position: uint32(pos)}", "if len(b.Slots) < HintSlots",
		"b.Slots = append(b.Slots, e)", "spill[k] = append(spill[k], e)",
		"t.Buckets[k].Overflow = uint64(len(t.Overflow))", "t.Overflow = append(t.Overflow, spill[k]...)")
	maxCount := table.Body.List[1].(*ast.IfStmt).Cond.(*ast.BinaryExpr).Y
	fmt.Printf(`-- Generated by project.go from the selected node's typed restore builder.
import PageTypes

namespace Ghost.SnapshotPages

def width : Nat := %d
def pageLeaves : Nat := %d
def pageLevels : Nat := %d
def depth : Nat := %d
def hashBytes : Nat := %d
def tagBytes : Nat := %d
def noteBytes : Nat := %d
def saltBytes : Nat := %d
def storedSize : Nat := %d
def saltedSize : Nat := %d
def noteSize : Nat := %d
def hintSlots : Nat := %d
def maxNotes : Nat := %d
def scanThreshold : Nat := %d
def suffixBytes : Nat := %d
def rootLimit : Nat := %d

def fullRoots (count : Nat) := count / pageLeaves

def rootEnd (first size : Nat) := first + min rootLimit (size - first)

def scanEligible (n : Nat) (disk : Bool) := decide (n ≥ scanThreshold) && disk

def scanKey (length base : Nat) (samePrefix : Bool) (position requested : Nat) :=
  !(length != base+suffixBytes || !samePrefix || position != requested)

def bucketLimit : Nat := %d

def bucketScanLimit : Nat := %d

def bucketDense (size first last : Nat) :=
  let span := last+1-first
  decide (size ≥ scanThreshold) && decide (span ≤ %d*bucketLimit) && decide (span ≤ %d*size)

def tagNumber (a b c : UInt8) : Nat :=
  (a.toNat <<< 16) ||| (b.toNat <<< 8) ||| c.toNat

def tagWithin (first last tag : Nat) : Bool := !(tag < first || tag > last)

def request (start left : Nat) : Request :=
  let size := min width left
  if 0 < start ∧ size < width then ⟨.single, start, 1⟩
  else ⟨.pageSet, start, size⟩

def pageOK (kind tree start i : Nat) (reply : Reply) : Bool :=
  !(reply.page != start + i || reply.kind != kind ||
    reply.tree != tree || reply.filled != reply.entries)

def occupied (page count : Nat) : Nat :=
  let first := page * pageLeaves
  if first ≥ count then 0 else min count (first + pageLeaves) - first

def storedValue (raw : Bytes) : Option (Bytes × Note) :=
  if raw.length ≠ storedSize ∧ raw.length ≠ saltedSize then none
  else some (raw.take 8, ⟨(raw.drop 8).take hashBytes,
    (raw.drop (8 + hashBytes)).take noteBytes,
    if raw.length = saltedSize then some (raw.drop storedSize) else none⟩)

def packed (n : Note) : Bytes :=
  n.leaf ++ n.payload ++ match n.salt with
    | some salt => 1 :: salt
    | none => 0 :: List.replicate saltBytes 0

def copiedTag (record : Bytes) := (record.drop hashBytes).take tagBytes

def checkedHints (t : Tree) : Except HintError HintInput := do
  let some r := t.observed | throw .history
  if r ≠ t.root then throw .root
  let tags := (t.pages.flatten.map packed).map copiedTag
  if tags.length > maxNotes then throw .count
  return ⟨t.kind, t.index, tags⟩

def pathBytes (levels pos : Nat) (read : Siblings) (initial : Bytes) :=
  (List.range levels).foldl (fun rec k => rec ++ read k (pos >>> k)) initial

def witnessSize (withLeaf : Bool) :=
  depth * hashBytes + if withLeaf then hashBytes else 0

def sharedPage (p : Nat) (lower upper : Siblings) (withLeaf : Bool) (leaves : List Bytes) :=
  let suffix := pathBytes (depth - pageLevels) p upper []
  leaves.zipIdx.map fun (leaf, off) =>
    pathBytes pageLevels off lower (if withLeaf then leaf else []) ++ suffix

end Ghost.SnapshotPages
`, number(tree, "PageSetPages"), number(tree, "PageLeaves"), number(tree, "PageLevels"), number(tree, "releaseDepth"),
		number(common, "HashLength"), number(tree, "TagBytes"), number(tree, "NoteBytes"), number(tree, "SaltBytes"),
		number(tree, "storedSize"), number(tree, "storedSaltedSize"), number(pir, "NoteRecordSize"), number(pir, "HintSlots"),
		value(pir.TypesInfo.Types[maxCount].Value), number(tree, "minLeafScan"), suffix, rootLimit, number(tree, "MaxBucketEntries"), number(tree, "MaxBucketScan"), span, density)
}
