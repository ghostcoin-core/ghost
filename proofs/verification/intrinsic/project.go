// Project checked Go expressions for the currently enabled Ghost gas profile.
package main

import (
	"bytes"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"text/template"
)

var files = token.NewFileSet()
var functions = map[string]*ast.BlockStmt{}
var initializers = map[string]ast.Expr{}

func read(name string) {
	f, err := parser.ParseFile(files, filepath.Join(os.Args[1], name), nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	for _, d := range f.Decls {
		switch n := d.(type) {
		case *ast.FuncDecl:
			name := n.Name.Name
			if name == "checkShape" {
				name = spell(n.Recv.List[0].Type) + "." + name
			}
			functions[name] = n.Body
		case *ast.GenDecl:
			if n.Tok != token.CONST && n.Tok != token.VAR {
				continue
			}
			for _, spec := range n.Specs {
				v := spec.(*ast.ValueSpec)
				if len(v.Names) == 1 && len(v.Values) == 1 {
					initializers[v.Names[0].Name] = v.Values[0]
				}
			}
		}
	}
}

func spell(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, files, n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func ordered(name string, steps ...string) {
	s := spell(functions[name])
	for _, step := range steps {
		_, rest, ok := strings.Cut(s, step)
		if !ok {
			panic("missing ordered operation in " + name + " " + step)
		}
		s = rest
	}
}

func arm(stmt ast.Stmt) []ast.Stmt       { return stmt.(*ast.IfStmt).Body.List }
func otherwise(stmt ast.Stmt) []ast.Stmt { return stmt.(*ast.IfStmt).Else.(*ast.BlockStmt).List }
func result(stmt ast.Stmt) string        { return expr(stmt.(*ast.ReturnStmt).Results[0]) }
func guard(stmt ast.Stmt) string         { return expr(stmt.(*ast.IfStmt).Cond) }
func overflow(stmt ast.Stmt) string {
	if list := arm(stmt); len(list) != 1 || spell(list[0]) != "return 0, ErrGasUintOverflow" {
		panic("expected uint64 overflow branch")
	}
	return guard(stmt)
}

func rhs(stmt ast.Stmt, lhs string, op token.Token) string {
	a := stmt.(*ast.AssignStmt)
	if len(a.Lhs) != 1 || len(a.Rhs) != 1 || spell(a.Lhs[0]) != lhs || a.Tok != op {
		panic("unexpected assignment " + spell(a))
	}
	return expr(a.Rhs[0])
}

var names = map[string]string{
	"size": "size", "math.MaxUint64": "top", "byt": "b", "nz": "x.nz", "dataLen": "x.bytes",
	"gas": "gas", "z": "z", "lenWords": "words", "len(tuple.StorageKeys)": "a.keys.length",
	"len(accessList)": "x.tuples", "accessList.StorageKeys()": "x.keys",
	"msg.ExtraIntrinsicGas": "extra", "len(publicKey)": "pk", "len(signature)": "sig",
	"verify": "verify", "pubKey": "pk",
}

func expr(e ast.Expr) string {
	s := spell(e)
	if name := names[s]; name != "" {
		return name
	}
	if value := initializers[strings.TrimPrefix(strings.TrimPrefix(s, "vars."), "ghost.")]; value != nil {
		return expr(value)
	}
	switch n := e.(type) {
	case *ast.BasicLit:
		if n.Kind == token.INT {
			return strings.ReplaceAll(n.Value, "_", "")
		}
	case *ast.ParenExpr:
		return expr(n.X)
	case *ast.BinaryExpr:
		lhs, rhs := expr(n.X), expr(n.Y)
		switch n.Op {
		case token.ADD, token.SUB, token.MUL, token.QUO:
			return "(" + lhs + " " + n.Op.String() + " " + rhs + ")"
		case token.LSS, token.GTR, token.LEQ, token.GEQ:
			return lhs + " " + n.Op.String() + " " + rhs
		case token.NEQ:
			return lhs + " ≠ " + rhs
		case token.EQL:
			return lhs + " = " + rhs
		}
	case *ast.CallExpr:
		if spell(n.Fun) == "uint64" && len(n.Args) == 1 {
			return expr(n.Args[0])
		}
	}
	panic("unsupported gas expression " + s)
}

func checkPath() {
	ordered("TestNetGenesis", "Config: profileChainConfig(TestNetChainID)")
	ordered("profileChainConfig", "EIP2FBlock: zero()", "EIP2028FBlock: zero()", "EIP2930FBlock: zero()", "EIP3860FBlock: zero()")
	ordered("GhostAccountAuth", "tx.inner.(*GhostAccountTx)", "if !ok", "return 0, nil, nil, false",
		"return inner.SchemeID(), common.CopyBytes(inner.PublicKey), common.CopyBytes(inner.Signature), true")
	ordered("*GhostBindingTx.checkShape", "ghostSchemeSizes(tx.SchemeID())", "ErrGhostAccountScheme")
	ordered("GhostSchemeSizes", "return ghostSchemeSizes(scheme)")
	ordered("*GhostAccountTx.checkShape", "ghostSchemeSizes(id)", "ErrGhostAccountScheme",
		"len(tx.PublicKey) != pubKeySize || len(tx.Signature) != sigSize", "ErrGhostAccountLength")
	ordered("GhostAccountExtraIntrinsicGas", "tx.GhostAccountAuth()", "if !ok", "return 0, nil",
		"verify := ghost.AccountTxVerifyGas(scheme)", "if verify == 0", "ErrGhostAccountVerifyGas")
	ordered("GhostBindingExtraIntrinsicGas", "types.GhostSchemeSizes(scheme)", "if !ok",
		"types.ErrGhostAccountScheme", "if ghost.AccountTxVerifyGas(scheme) == 0", "ErrGhostAccountVerifyGas")
	ordered("TransactionToMessage", "To: tx.To()", "Data: tx.Data()", "AccessList: tx.AccessList()",
		"types.Sender(s, tx)", "msg.ExtraIntrinsicGas, err = GhostAccountExtraIntrinsicGas(tx)")
	ordered("applyGhostBindingTx", "tx.CheckGhostBindingShape()", "node, verifiedScheme, err := ghostpriv.CheckBindingForBlock",
		"ghostBindingMessage(tx, verifiedScheme,", "return applyTransaction(msg,")
	ordered("ghostBindingMessage", "To: tx.To()", "Data: tx.Data()", "AccessList: tx.AccessList()",
		"GhostBindingTx: true", "msg.ExtraIntrinsicGas, err = GhostBindingExtraIntrinsicGas(scheme)")
	ordered("IsCommitEntry", "return addr == CommitEntryAddress || addr == DataCommitEntryAddress")
	ordered("preCheck", "msg.To != nil && ghost.IsCommitEntry(*msg.To)", "st.checkCommit()", "return st.buyGas()")
	ordered("checkCommit", "msg.intrinsicGas(false, eip2f, eip2028f, eip3860f)", "if err != nil",
		"if msg.GasLimit < gas", "ErrIntrinsicGas", "ParseDataCommit(", "ParseCommit(")
	ordered("TransitionDb", "st.preCheck()", "contractCreation = msg.To == nil", "GetEIP2Transition",
		"GetEIP2028Transition", "GetEIP3860Transition", "gas, err := msg.intrinsicGas(contractCreation, eip2f, eip2028f, eip3860f)",
		"if err != nil", "if st.gasRemaining < gas", "ErrIntrinsicGas", "st.gasRemaining -= gas",
		"eip3860f && contractCreation && uint64(len(msg.Data)) > vars.MaxInitCodeSize", "ErrMaxInitCodeSizeExceeded", "st.state.Prepare(")
	ordered("StorageKeys", "sum := 0", "for _, tuple := range al", "return sum")
	ordered("IntrinsicGas", "if isContractCreation && isEIP2", "dataLen := uint64(len(data))",
		"if dataLen > 0", "var nz uint64", "for _, byt := range data", "nz++", "if isEIP2028",
		"if isContractCreation && isEIP3860", "lenWords := toWordSize(dataLen)", "if accessList != nil", "return gas, nil")
	ordered("intrinsicGas", "IntrinsicGas(msg.Data, msg.AccessList, isContractCreation, isEIP2, isEIP2028, isEIP3860)",
		"if err != nil", "return 0, err", "if msg.To != nil && ghost.IsCommitEntry(*msg.To)", "return gas, nil")
}

func main() {
	for _, name := range []string{
		"core/state_transition.go", "core/state_processor.go", "core/types/tx_access_list.go",
		"core/types/tx_ghost_public_root.go", "core/types/tx_ghost_account.go",
		"params/vars/protocol_params.go", "params/ghost/accounttx.go", "params/ghost/privaccounts.go",
		"params/ghost/proofadmit.go", "params/ghost/internalnet.go", "params/ghost/testnet.go",
	} {
		read(name)
	}
	checkPath()
	word := functions["toWordSize"].List
	raw := functions["IntrinsicGas"].List
	data := arm(raw[3])
	loop := data[1].(*ast.RangeStmt).Body.List
	if len(loop) != 1 || len(arm(loop[0])) != 1 || spell(arm(loop[0])[0]) != "nz++" {
		panic("unexpected nonzero byte count")
	}
	init := arm(data[9])
	access := arm(raw[4])
	keys := functions["StorageKeys"].List[1].(*ast.RangeStmt).Body.List
	msg := functions["intrinsicGas"].List
	commit := arm(msg[4])
	names["nonZeroGas"] = rhs(arm(data[3])[0], "nonZeroGas", token.ASSIGN)
	values := map[string]string{
		"accountLimit": expr(initializers["AccountTxMaxBytes"]), "proofLimit": expr(initializers["ProofTxMaxBytes"]),
		"maxInit": expr(initializers["MaxInitCodeSize"]),
		"byte":    guard(loop[0]), "keys": rhs(keys[0], "sum", token.ADD_ASSIGN),
		"wordGuard": guard(word[0]), "wordTop": result(arm(word[0])[0]), "word": result(word[1]),
		"account": result(functions["GhostAccountExtraIntrinsicGas"].List[4]),
		"binding": result(functions["GhostBindingExtraIntrinsicGas"].List[3]),
		"create":  rhs(arm(raw[1])[0], "gas", token.ASSIGN), "call": rhs(otherwise(raw[1])[0], "gas", token.ASSIGN),
		"nzGuard": overflow(data[4]), "nz": rhs(data[5], "gas", token.ADD_ASSIGN),
		"zCount": rhs(data[6], "z", token.DEFINE), "zGuard": overflow(data[7]), "z": rhs(data[8], "gas", token.ADD_ASSIGN),
		"initGuard": overflow(init[1]), "init": rhs(init[2], "gas", token.ADD_ASSIGN),
		"tuples": rhs(access[0], "gas", token.ADD_ASSIGN), "storage": rhs(access[1], "gas", token.ADD_ASSIGN),
		"extraGuard": overflow(msg[2]), "extra": rhs(msg[3], "gas", token.ADD_ASSIGN),
		"commitGuard": overflow(commit[0]), "commit": rhs(commit[1], "gas", token.ADD_ASSIGN),
	}
	t := template.Must(template.New("lean").Option("missingkey=error").Parse(output))
	if err := t.Execute(os.Stdout, values); err != nil {
		panic(err)
	}
}

const output = `-- Generated by project.go for the active Ghost profile.
import IntrinsicTypes

namespace Ghost.Intrinsic

def accountLimit : Nat := {{.accountLimit}}
def proofLimit : Nat := {{.proofLimit}}
def maxInit : Nat := {{.maxInit}}

def byteStep (n : Nat) (b : UInt8) : Nat := if {{.byte}} then n + 1 else n
def keyStep (n : Nat) (a : Access) : Nat := n + {{.keys}}

def wordSize (size : Nat) : Nat :=
  if {{.wordGuard}} then {{.wordTop}}
  else {{.word}}

def accountCharge (pk sig verify : Nat) : Nat := {{.account}}
def bindingCharge (pk : Nat) : Nat := {{.binding}}

def dataCharge (d : Destination) (x : Counts) : Option Nat := do
  let gas := if d = .create then {{.create}} else {{.call}}
  if x.bytes = 0 then return gas
  if {{.nzGuard}} then none else
    let gas := gas + {{.nz}}
    let z := {{.zCount}}
    if {{.zGuard}} then none else
      let gas := gas + {{.z}}
      if d = .create then
        let words := wordSize x.bytes
        if {{.initGuard}} then none else
          some (gas + {{.init}})
      else some gas

def accessCharge (gas : Nat) (x : Counts) : Nat :=
  let gas := (gas + {{.tuples}}) % modulus
  (gas + {{.storage}}) % modulus

def addExtra (gas extra : Nat) (d : Destination) : Option Nat :=
  if {{.extraGuard}} then none else
    let gas := gas + {{.extra}}
    if d.commit then
      if {{.commitGuard}} then none else some (gas + {{.commit}})
    else some gas

def projected (d : Destination) (x : Counts) (extra : Nat) : Option Nat :=
  (dataCharge d x).bind fun gas => addExtra (accessCharge gas x) extra d

end Ghost.Intrinsic
`
