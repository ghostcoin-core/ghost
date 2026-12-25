// Extract candidate-execution rollback guards, ValidateState policy checks,
// snap-sync pivot constants/routing and checkpoint rules from the pinned node.
// Parse Go files as data.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

func text(n ast.Node) string {
	var out bytes.Buffer
	if err := format.Node(&out, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return out.String()
}

func parse(root, rel string) *ast.File {
	path := filepath.Join(root, rel)
	f, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.ParseComments)
	if err != nil {
		panic(fmt.Errorf("parse %s: %w", rel, err))
	}
	return f
}

func findFunc(f *ast.File, recv, name string) *ast.FuncDecl {
	for _, d := range f.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Name.Name != name {
			continue
		}
		if recv == "" {
			if fn.Recv == nil {
				return fn
			}
			continue
		}
		if fn.Recv != nil && len(fn.Recv.List) == 1 && text(fn.Recv.List[0].Type) == recv {
			return fn
		}
	}
	panic(fmt.Sprintf("missing function (%s).%s", recv, name))
}

func hasCall(fn *ast.FuncDecl, selName string) bool {
	found := false
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if found {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		switch fun := call.Fun.(type) {
		case *ast.SelectorExpr:
			if fun.Sel.Name == selName {
				found = true
				return false
			}
		case *ast.Ident:
			if fun.Name == selName {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func hasQualCall(fn *ast.FuncDecl, xName, selName string) bool {
	found := false
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if found {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		sel, ok := call.Fun.(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != selName {
			return true
		}
		if id, ok := sel.X.(*ast.Ident); ok && id.Name == xName {
			found = true
			return false
		}
		return true
	})
	return found
}

func hasIdent(fn *ast.FuncDecl, name string) bool {
	found := false
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if found {
			return false
		}
		if id, ok := n.(*ast.Ident); ok && id.Name == name {
			found = true
			return false
		}
		return true
	})
	return found
}

func findValueSpec(f *ast.File, tok token.Token, name string) string {
	for _, d := range f.Decls {
		gd, ok := d.(*ast.GenDecl)
		if !ok || gd.Tok != tok {
			continue
		}
		for _, sp := range gd.Specs {
			vs, ok := sp.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for i, id := range vs.Names {
				if id.Name == name && i < len(vs.Values) {
					return text(vs.Values[i])
				}
			}
		}
	}
	panic(fmt.Sprintf("missing %s %s", tok, name))
}

func parseUint(s, name string) uint64 {
	v, err := strconv.ParseUint(strings.ReplaceAll(s, "_", ""), 0, 64)
	if err != nil {
		panic(fmt.Errorf("parse uint %s=%q: %w", name, s, err))
	}
	return v
}

func parseBool(s, name string) bool {
	switch s {
	case "true":
		return true
	case "false":
		return false
	default:
		panic(fmt.Sprintf("parse bool %s=%q", name, s))
	}
}

func structFieldCount(f *ast.File, typeName string) int {
	for _, d := range f.Decls {
		gd, ok := d.(*ast.GenDecl)
		if !ok || gd.Tok != token.TYPE {
			continue
		}
		for _, sp := range gd.Specs {
			ts, ok := sp.(*ast.TypeSpec)
			if !ok || ts.Name.Name != typeName {
				continue
			}
			st, ok := ts.Type.(*ast.StructType)
			if !ok {
				panic(typeName + " is not a struct")
			}
			return st.Fields.NumFields()
		}
	}
	panic("missing struct " + typeName)
}

func hasBuildTag(f *ast.File, want string) bool {
	for _, cg := range f.Comments {
		for _, c := range cg.List {
			if c.Pos() < f.Package && strings.TrimSpace(c.Text) == "//go:build "+want {
				return true
			}
		}
	}
	return false
}

func main() {
	if len(os.Args) != 2 {
		panic("expected selected node directory")
	}
	root := os.Args[1]

	// 1. Miner candidate execution & rollback guards.
	workerFile := parse(root, "miner/worker.go")
	procFile := parse(root, "core/state_processor.go")

	type guardTarget struct {
		label string
		fn    *ast.FuncDecl
	}
	targets := []guardTarget{
		{"miner/worker.go (*worker).applyTransaction", findFunc(workerFile, "*worker", "applyTransaction")},
		{"miner/worker.go (*worker).applyPolicyAction", findFunc(workerFile, "*worker", "applyPolicyAction")},
		{"miner/worker.go (*worker).applyReveal", findFunc(workerFile, "*worker", "applyReveal")},
		{"core/state_processor.go ApplyGhostBundleForPacking", findFunc(procFile, "", "ApplyGhostBundleForPacking")},
	}
	var guardSummary []string
	allGuarded := true
	for _, t := range targets {
		snap := hasCall(t.fn, "Snapshot")
		gas := hasCall(t.fn, "Gas")
		rev := hasCall(t.fn, "RevertToSnapshot")
		setGas := hasCall(t.fn, "SetGas")
		ok := snap && gas && rev && setGas
		if !ok {
			allGuarded = false
		}
		guardSummary = append(guardSummary, fmt.Sprintf("%s [Snapshot=%t Gas=%t RevertToSnapshot=%t SetGas=%t]", t.label, snap, gas, rev, setGas))
	}
	applyBundleFn := findFunc(workerFile, "*worker", "applyBundle")
	bundleDelegates := hasQualCall(applyBundleFn, "core", "ApplyGhostBundleForPacking")
	if !bundleDelegates {
		allGuarded = false
	}
	commitTxFn := findFunc(workerFile, "*worker", "commitTransaction")
	commitDispatchesAll := hasCall(commitTxFn, "commitBlobTransaction") &&
		hasCall(commitTxFn, "applyPolicyAction") &&
		hasCall(commitTxFn, "applyBundle") &&
		hasCall(commitTxFn, "applyReveal") &&
		hasCall(commitTxFn, "applyTransaction")

	// 2. ValidateState & insertChain validation pipeline.
	valFile := parse(root, "core/block_validator.go")
	chainFile := parse(root, "core/blockchain.go")

	valStateFn := findFunc(valFile, "*BlockValidator", "ValidateState")
	checksGas := hasCall(valStateFn, "GasUsed")
	checksBloom := hasQualCall(valStateFn, "types", "CreateBloom")
	checksReceipts := hasQualCall(valStateFn, "types", "DeriveSha")
	checksPolicyCoinbase := hasQualCall(valStateFn, "ghost", "IsRegisteredPolicy") && hasIdent(valStateFn, "ErrPolicyCoinbase")
	checksTreeRoots := hasCall(valStateFn, "validateTreeRoots")
	checksStateRoot := hasCall(valStateFn, "IntermediateRoot")
	valCheckCount := 0
	for _, b := range []bool{checksGas, checksBloom, checksReceipts, checksPolicyCoinbase, checksTreeRoots, checksStateRoot} {
		if b {
			valCheckCount++
		}
	}

	insertChainFn := findFunc(chainFile, "*BlockChain", "insertChain")
	insertValidatesState := hasCall(insertChainFn, "Process") &&
		hasCall(insertChainFn, "ValidateState") &&
		hasCall(insertChainFn, "writeBlockWithState") &&
		hasCall(insertChainFn, "writeBlockAndSetHead")

	// 3. Snap-sync pivot boundary & downloader constants/routing.
	dlFile := parse(root, "eth/downloader/downloader.go")
	fsMinFullBlocks := parseUint(findValueSpec(dlFile, token.VAR, "fsMinFullBlocks"), "fsMinFullBlocks")
	fsHeaderForceVerify := parseUint(findValueSpec(dlFile, token.VAR, "fsHeaderForceVerify"), "fsHeaderForceVerify")
	fsHeaderCheckFrequency := parseUint(findValueSpec(dlFile, token.VAR, "fsHeaderCheckFrequency"), "fsHeaderCheckFrequency")
	reorgProtHeaderDelay := parseUint(findValueSpec(dlFile, token.VAR, "reorgProtHeaderDelay"), "reorgProtHeaderDelay")
	fsHeaderSafetyNet := parseUint(findValueSpec(dlFile, token.VAR, "fsHeaderSafetyNet"), "fsHeaderSafetyNet")

	splitFn := findFunc(dlFile, "", "splitAroundPivot")
	splitSrc := text(splitFn)
	splitChecksCases := strings.Contains(splitSrc, "num < pivot") &&
		strings.Contains(splitSrc, "num == pivot") &&
		strings.Contains(splitSrc, "lastNum < pivot")

	snapProcFn := findFunc(dlFile, "*Downloader", "processSnapSyncContent")
	importResFn := findFunc(dlFile, "*Downloader", "importBlockResults")
	commitPivotFn := findFunc(dlFile, "*Downloader", "commitPivotBlock")
	splitRoutesPostPivot := splitChecksCases &&
		hasCall(snapProcFn, "splitAroundPivot") &&
		hasCall(snapProcFn, "commitSnapSyncData") &&
		hasCall(snapProcFn, "commitPivotBlock") &&
		hasCall(snapProcFn, "importBlockResults") &&
		hasCall(importResFn, "InsertChain") &&
		hasCall(commitPivotFn, "SnapSyncCommitHead")

	// 4. Checkpoint & genesis rules.
	cpDevFile := parse(root, "eth/ethconfig/checkpoint.go")
	cpRelFile := parse(root, "eth/ethconfig/checkpoint_release.go")
	netParamsFile := parse(root, "params/vars/network_params.go")
	handlerFile := parse(root, "eth/handler.go")

	devTag := hasBuildTag(cpDevFile, "!ghostrelease")
	relTag := hasBuildTag(cpRelFile, "ghostrelease")
	devAllowed := parseBool(findValueSpec(cpDevFile, token.CONST, "CheckpointsAllowed"), "dev CheckpointsAllowed")
	relAllowed := parseBool(findValueSpec(cpRelFile, token.CONST, "CheckpointsAllowed"), "release CheckpointsAllowed")
	devFields := structFieldCount(cpDevFile, "checkpointConfig")
	relFields := structFieldCount(cpRelFile, "checkpointConfig")
	chtFreq := parseUint(findValueSpec(netParamsFile, token.CONST, "CHTFrequency"), "CHTFrequency")

	newHandlerFn := findFunc(handlerFile, "", "newHandler")
	runEthPeerFn := findFunc(handlerFile, "*handler", "runEthPeer")
	handlerSrc := text(newHandlerFn) + "\n" + text(runEthPeerFn)
	handlerEnforcesCP := strings.Contains(handlerSrc, "(config.Checkpoint.SectionIndex+1)*vars.CHTFrequency - 1") &&
		strings.Contains(handlerSrc, "headers[0].Hash() != h.checkpointHash") &&
		strings.Contains(handlerSrc, "len(headers) > 1") &&
		strings.Contains(handlerSrc, "h.snapSync.Load()")

	relSetFn := findFunc(cpRelFile, "*Config", "setCheckpointSettings")
	relSyncFn := findFunc(cpRelFile, "*Config", "SyncCheckpoint")
	relRefusesAll := hasIdent(relSetFn, "errCheckpointConfigured") &&
		hasIdent(relSyncFn, "errChainCheckpointConfigured") &&
		devTag && relTag

	sort.Strings(guardSummary)
	fmt.Println("-- Extracted candidate rollback guards, ValidateState checks, pivot constants and checkpoint rules.")
	for _, line := range guardSummary {
		fmt.Println("--", line)
	}
	fmt.Printf("-- miner/worker.go (*worker).applyBundle delegatesToApplyGhostBundleForPacking=%t\n", bundleDelegates)
	fmt.Printf("\nnamespace Ghost.Miner\n\n")
	fmt.Printf("def rollbackGuardedPaths : Nat := %d\n", len(targets))
	fmt.Printf("def allPathsSaveAndRestoreStateAndGas : Bool := %t\n", allGuarded)
	fmt.Printf("def commitDispatchesAllPaths : Bool := %t\n", commitDispatchesAll)
	fmt.Printf("def validateStateChecksPolicyCoinbase : Bool := %t\n", checksPolicyCoinbase)
	fmt.Printf("def validateStateCheckCount : Nat := %d\n", valCheckCount)
	fmt.Printf("def insertChainValidatesState : Bool := %t\n", insertValidatesState)
	fmt.Printf("def nodeFsMinFullBlocks : Nat := %d\n", fsMinFullBlocks)
	fmt.Printf("def nodeFsHeaderForceVerify : Nat := %d\n", fsHeaderForceVerify)
	fmt.Printf("def nodeFsHeaderCheckFrequency : Nat := %d\n", fsHeaderCheckFrequency)
	fmt.Printf("def nodeReorgProtHeaderDelay : Nat := %d\n", reorgProtHeaderDelay)
	fmt.Printf("def nodeFsHeaderSafetyNet : Nat := %d\n", fsHeaderSafetyNet)
	fmt.Printf("def splitRoutesPostPivotToFullImport : Bool := %t\n", splitRoutesPostPivot)
	fmt.Printf("def nodeDevCheckpointsAllowed : Bool := %t\n", devAllowed)
	fmt.Printf("def nodeReleaseCheckpointsAllowed : Bool := %t\n", relAllowed)
	fmt.Printf("def nodeDevCheckpointFieldCount : Nat := %d\n", devFields)
	fmt.Printf("def nodeReleaseCheckpointFieldCount : Nat := %d\n", relFields)
	fmt.Printf("def nodeReleaseRefusesAllCheckpoints : Bool := %t\n", relRefusesAll)
	fmt.Printf("def nodeCHTFrequency : Nat := %d\n", chtFreq)
	fmt.Printf("def handlerEnforcesCheckpointHash : Bool := %t\n", handlerEnforcesCP)
	fmt.Println("\nend Ghost.Miner")
}
