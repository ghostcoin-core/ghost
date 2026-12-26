// Generate the Ghost launch-profile stack table from the node Go AST.
// Stack declarations and handler actions are extracted independently.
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
	"regexp"
	"slices"
	"strconv"
	"strings"
	"text/template"
)

func require(ok bool, msg string) {
	if !ok {
		panic("VM stack projection: " + msg)
	}
}

func text(node ast.Node) string {
	var buf bytes.Buffer
	require(format.Node(&buf, token.NewFileSet(), node) == nil, "format")
	return strings.Join(strings.Fields(buf.String()), "")
}

func number(x string) int {
	v, err := strconv.ParseUint(x, 0, 32)
	require(err == nil, "integer "+x)
	return int(v)
}

var (
	functions    = map[string]*ast.BlockStmt{}
	declarations = map[string]ast.Expr{}
	codes        = map[string]int{}
	table        [256]map[string]ast.Expr
)

func load(path string) {
	file, err := parser.ParseFile(token.NewFileSet(), filepath.Join(os.Args[1], path), nil, parser.SkipObjectResolution)
	require(err == nil, path)
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if d.Body == nil {
				continue
			}
			name := d.Name.Name
			if d.Recv != nil {
				name = strings.TrimPrefix(text(d.Recv.List[0].Type), "*") + "." + name
			}
			if name != "init" {
				require(functions[name] == nil, "duplicate "+name)
				functions[name] = d.Body
			}
		case *ast.GenDecl:
			if d.Tok != token.VAR && d.Tok != token.CONST {
				continue
			}
			var base string
			for i, item := range d.Specs {
				s := item.(*ast.ValueSpec)
				if len(s.Names) != 1 {
					continue
				}
				name := s.Names[0].Name
				if len(s.Values) == 1 {
					declarations[name] = s.Values[0]
					base = text(s.Values[0])
				}
				if path == "core/vm/opcodes.go" && d.Tok == token.CONST {
					if strings.HasSuffix(base, "+iota") {
						codes[name] = number(strings.TrimSuffix(base, "+iota")) + i
					} else {
						codes[name] = number(base)
					}
				}
			}
		}
	}
}

func code(name string) int {
	v, ok := codes[name]
	require(ok && v >= 0 && v < 256, "opcode "+name)
	return v
}

func body(name string, parts ...string) *ast.BlockStmt {
	fn := functions[name]
	require(fn != nil, name)
	src := text(fn)
	for _, part := range parts {
		pos := strings.Index(src, part)
		require(pos >= 0, name+" "+part)
		src = src[pos+len(part):]
	}
	return fn
}

func exact(name, src string) {
	require(text(body(name)) == "{"+src+"}", name)
}

func fields(expr ast.Expr) map[string]ast.Expr {
	if ptr, ok := expr.(*ast.UnaryExpr); ok {
		require(ptr.Op == token.AND, "address")
		expr = ptr.X
	}
	result := make(map[string]ast.Expr)
	for _, field := range expr.(*ast.CompositeLit).Elts {
		pair := field.(*ast.KeyValueExpr)
		result[text(pair.Key)] = pair.Value
	}
	return result
}

func frozen(name string) [256]bool {
	var mask [256]bool
	for _, sym := range declarations[name].(*ast.CompositeLit).Elts {
		mask[code(text(sym))] = true
	}
	alias := strings.ToLower(name[:1]) + name[1:]
	require(strings.Contains(text(declarations[alias]), "for_,op:=range"+name+"{table[op]=true}"), alias)
	return mask
}

// Apply table changes for the enabled profile. Gas-only assignments that
// never inspect stack words do not alter these rows.
func upgrade(block *ast.BlockStmt) {
	for _, line := range block.List {
		switch x := line.(type) {
		case *ast.ExprStmt:
			call := x.X.(*ast.CallExpr)
			name := text(call.Fun)
			require(strings.HasPrefix(name, "enable"), name)
			upgrade(body(name))
		case *ast.AssignStmt:
			require(len(x.Lhs) == 1 && len(x.Rhs) == 1 && x.Tok == token.ASSIGN, "upgrade assignment")
			lhs := x.Lhs[0]
			field := ""
			if s, ok := lhs.(*ast.SelectorExpr); ok {
				lhs, field = s.X, s.Sel.Name
			}
			index := lhs.(*ast.IndexExpr)
			name := text(index.X)
			require(name == "jt" || name == "instructionSet", "jump table receiver")
			op := code(text(index.Index))
			if field == "" {
				table[op] = fields(x.Rhs[0])
			} else {
				require(field == "constantGas" || field == "dynamicGas", "unexpected upgrade "+field)
				table[op][field] = x.Rhs[0]
			}
		default:
			panic("VM stack projection: upgrade " + text(line))
		}
	}
}

func profile() {
	base := body("newBaseInstructionSet", "fori,entry:=rangetbl{ifentry==nil{tbl[i]=&operation{execute:opUndefined,maxStack:maxStack(0,0)}}}")
	for name, op := range fields(base.List[0].(*ast.AssignStmt).Rhs[0]) {
		table[code(name)] = fields(op)
	}
	config := body("profileChainConfig")
	enabled := fields(config.List[1].(*ast.ReturnStmt).Results[0])
	for _, name := range []string{"InternalNetGenesis", "TestNetGenesis"} {
		body(name, "Config:profileChainConfig(")
	}
	rules := body("instructionSetForConfig", "instructionSet:=newBaseInstructionSet()", "returnvalidate(instructionSet)")
	transition := regexp.MustCompile(`Get(EIP[0-9]+)Transition`)
	for _, line := range rules.List[1 : len(rules.List)-1] {
		branch := line.(*ast.IfStmt)
		cond := text(branch.Cond)
		if strings.Contains(cond, "GetECIP1080Transition") {
			continue
		}
		id := transition.FindStringSubmatch(cond)
		require(len(id) == 2, "fork "+cond)
		active := false
		for _, key := range []string{id[1] + "FBlock", id[1] + "Block"} {
			if value, ok := enabled[key]; ok {
				require(text(value) == "zero()", "activation "+key)
				active = true
			}
		}
		if active {
			upgrade(branch.Body)
		}
	}
}

func operands(call *ast.CallExpr, side string) (int, int) {
	n := number(text(call.Args[0]))
	switch text(call.Fun) {
	case side + "Stack":
		return n, number(text(call.Args[1]))
	case side + "DupStack":
		return n, n + 1
	case side + "SwapStack":
		return n, n
	default:
		panic("VM stack projection: " + text(call))
	}
}

// Record stack reads in memory sizing and dynamic gas callbacks, including
// their factory parameters and calls into a wrapped gas function.
func reads(expr ast.Expr, positions map[int]bool) {
	if expr == nil {
		return
	}
	arg := -1
	if call, ok := expr.(*ast.CallExpr); ok {
		expr = call.Fun
		switch text(expr) {
		case "memoryCopierGas":
			arg = number(text(call.Args[0]))
		case "makeCallVariantGasCallEIP2929":
			reads(call.Args[0], positions)
		case "makeGasSStoreFunc", "makeSelfdestructGasFn", "makeGasLog":
		default:
			panic("VM stack projection: factory " + text(expr))
		}
	}
	name := text(expr)
	if alias := declarations[name]; alias != nil {
		reads(alias, positions)
		return
	}
	ast.Inspect(body(name), func(node ast.Node) bool {
		switch x := node.(type) {
		case *ast.IndexExpr:
			if text(x.X) == "stack.data" {
				require(text(x.Index) == "stack.len()-2", name+" data index")
				positions[1] = true
			}
		case *ast.CallExpr:
			switch fn := text(x.Fun); fn {
			case "stack.Back":
				index := text(x.Args[0])
				if index == "stackpos" {
					require(arg >= 0, name+" stackpos")
					positions[arg] = true
				} else {
					positions[number(index)] = true
				}
			case "stack.peek":
				positions[0] = true
			case "stack.len":
			case "gasExtCodeCopy":
				reads(x.Fun, positions)
			default:
				require(!strings.HasPrefix(fn, "stack.") || strings.HasPrefix(fn, "stack.Back(") ||
					strings.HasPrefix(fn, "stack.peek(") || strings.HasPrefix(fn, "stack.data["), name+" "+fn)
			}
		}
		return true
	})
}

func handler(expr ast.Expr) (string, []string) {
	n := 0
	if call, ok := expr.(*ast.CallExpr); ok {
		expr = call.Fun
		n = number(text(call.Args[0]))
		if text(expr) == "makePush" {
			require(n == number(text(call.Args[1])), "push width")
		}
	}
	name := text(expr)
	fn := body(name)
	var steps []string
	ast.Inspect(fn, func(node ast.Node) bool {
		call, ok := node.(*ast.CallExpr)
		if !ok {
			return true
		}
		sel, ok := call.Fun.(*ast.SelectorExpr)
		if !ok {
			return true
		}
		dst := text(sel.X)
		if dst != "stack" && dst != "scope.Stack" {
			return true
		}
		kind := sel.Sel.Name
		switch kind {
		case "pop", "peek", "push":
			steps = append(steps, "."+kind)
		case "dup":
			require(name == "makeDup" && text(call.Args[0]) == "int(size)", name)
			steps = append(steps, fmt.Sprintf(".dup %d", n))
		case "swap":
			require(name == "makeSwap" && text(call.Args[0]) == "int(size)", name)
			steps = append(steps, fmt.Sprintf(".swap %d", n+1))
		default:
			panic("VM stack projection: unhandled access " + text(call))
		}
		return true
	})
	// The only conditional stack access with two successful alternatives
	// is PUSH1. LOG has one counted loop over the additional topics.
	kind := ".next"
	switch name {
	case "opPush1":
		require(strings.Join(steps, ",") == ".push,.push", name)
		steps = steps[:1]
		kind = ".push 1"
	case "opPush0":
		kind = ".push 0"
	case "makePush":
		kind = fmt.Sprintf(".push %d", n)
	case "makeDup":
		kind = fmt.Sprintf(".dup %d", n)
	case "makeSwap":
		kind = fmt.Sprintf(".swap %d", n)
	case "makeLog":
		body(name, "fori:=0;i<size;i++{addr:=stack.pop()")
		require(strings.Join(steps, ",") == ".pop,.pop,.pop", name)
		steps = append(steps[:2], slices.Repeat(steps[2:], n)...)
	case "opStop", "opSelfdestruct6780", "opReturn":
		body(name, "errStopToken")
		kind = ".halt"
	case "opRevert":
		body(name, "ErrExecutionReverted")
		kind = ".revert"
	case "opJump":
		kind = ".jump"
	case "opJumpi":
		kind = ".jumpi"
	default:
		require(strings.HasPrefix(name, "op") && !strings.Contains(text(fn), "*pc="), name)
	}
	return kind, steps
}

func emitTable() {
	always := frozen("FrozenOpcodes")
	ctor := frozen("ConstructorOpcodes")
	ext := frozen("FrozenExtcodeOpcodes")
	var rows []string
	for opcode, entry := range table {
		low, give := 0, 0
		kind := ".invalid"
		var steps []string
		pos := map[int]bool{}
		if entry != nil {
			low, give = operands(entry["minStack"].(*ast.CallExpr), "min")
			high, out := operands(entry["maxStack"].(*ast.CallExpr), "max")
			require(high == low && out == give, fmt.Sprintf("min/max mismatch at %d", opcode))
			kind, steps = handler(entry["execute"])
			reads(entry["memorySize"], pos)
			reads(entry["dynamicGas"], pos)
		}
		var ordered []int
		for k := range pos {
			ordered = append(ordered, k)
		}
		slices.Sort(ordered)
		positions := strings.ReplaceAll(fmt.Sprint(ordered), " ", ",")
		rows = append(rows, fmt.Sprintf("⟨0x%02x,⟨%d,%d⟩,%s,[%s],%s,%t,%t,%t⟩",
			opcode, low, give, kind, strings.Join(steps, ","), positions, always[opcode], ctor[opcode], ext[opcode]))
	}
	out := "-- Generated from the Ghost opcode profile and Go stack accesses.\nimport VMValues\n\nnamespace Ghost.VMStack\n\ndef table : List Row := [\n  " + strings.Join(rows, ",\n  ") + "\n]\n\nend Ghost.VMStack\n"
	err := os.WriteFile(filepath.Join(os.Args[2], "VMTable.lean"), []byte(out), 0600)
	require(err == nil, "table output")
}

func bitMasks() string {
	exact("RightPadBytes", "ifl<=len(slice){returnslice}padded:=make([]byte,l)copy(padded,slice)returnpadded")
	body("Contract.isCode", "returnc.analysis.codeSegment(udest)", "codeBitmap(c.Code)")
	exact("bitvec.codeSegment", "return(((*bits)[pos/8]>>(pos%8))&1)==0")
	exact("bitvec.set1", "bits[pos/8]|=1<<(pos%8)")
	exact("bitvec.setN", "a:=flag<<(pos%8)bits[pos/8]|=byte(a)ifb:=byte(a>>8);b!=0{bits[pos/8+1]=b}")
	exact("bitvec.set8", "a:=byte(0xFF<<(pos%8))bits[pos/8]|=abits[pos/8+1]=^a")
	exact("bitvec.set16", "a:=byte(0xFF<<(pos%8))bits[pos/8]|=abits[pos/8+1]=0xFFbits[pos/8+2]=^a")
	body("codeBitmap", "make(bitvec,len(code)/8+1+4)", "returncodeBitmapInternal(code,bits)")
	scan := body("codeBitmapInternal", "forpc:=uint64(0);pc<uint64(len(code));{", "op:=OpCode(code[pc])", "pc++",
		"ifint8(op)<int8(PUSH1){continue}", "numbits:=op-PUSH1+1", "ifnumbits>=8{",
		"for;numbits>=16;numbits-=16{bits.set16(pc)pc+=16}",
		"for;numbits>=8;numbits-=8{bits.set8(pc)pc+=8}",
		"switchnumbits{case1:bits.set1(pc)pc+=1")
	masks := []int{0, 1}
	for i := 2; i < 8; i++ {
		id := fmt.Sprintf("set%dBitsMask", i)
		call := declarations[id].(*ast.CallExpr)
		require(text(call.Fun) == "uint16", id)
		masks = append(masks, number(text(call.Args[0])))
		require(strings.Contains(text(scan), fmt.Sprintf("case%d:bits.setN(%s,pc)pc+=%d", i, id, i)), id)
	}
	return strings.ReplaceAll(fmt.Sprint(masks), " ", ",")
}

func sourceRules() {
	exact("minStack", "returnpops")
	exact("maxStack", "returnint(vars.StackLimit)+pop-push")
	exact("minDupStack", "returnminStack(n,n+1)")
	exact("maxDupStack", "returnmaxStack(n,n+1)")
	exact("minSwapStack", "returnminStack(n,n)")
	exact("maxSwapStack", "returnmaxStack(n,n)")
	exact("Stack.len", "returnlen(st.data)")
	exact("Stack.push", "st.data=append(st.data,*d)")
	exact("Stack.pop", "ret=st.data[len(st.data)-1]st.data=st.data[:len(st.data)-1]return")
	exact("Stack.peek", "return&st.data[st.len()-1]")
	exact("Stack.Back", "return&st.data[st.len()-n-1]")
	exact("Stack.dup", "st.push(&st.data[st.len()-n])")
	exact("Stack.swap", "st.data[st.len()-n],st.data[st.len()-1]=st.data[st.len()-1],st.data[st.len()-n]")
	body("makeSwap", "size++", "scope.Stack.swap(int(size))")
	body("makeDup", "scope.Stack.dup(int(size))")
	body("Contract.GetOp", "ifn<uint64(len(c.Code)){returnOpCode(c.Code[n])}", "returnSTOP")
	body("Contract.validJumpdest", "dest.Uint64WithOverflow()", "overflow||udest>=uint64(len(c.Code))",
		"OpCode(c.Code[udest])!=JUMPDEST", "returnc.isCode(udest)")
	body("opJump", "pos:=scope.Stack.pop()", "!scope.Contract.validJumpdest(&pos)", "*pc=pos.Uint64()-1returnnil,nil}")
	body("opJumpi", "pos,cond:=scope.Stack.pop(),scope.Stack.pop()", "if!cond.IsZero()",
		"!scope.Contract.validJumpdest(&pos)", "*pc=pos.Uint64()-1}returnnil,nil}")
	require(code("PC") == 88 && text(table[code("PC")]["execute"]) == "opPc", "PC dispatch")
	exact("opPc", "scope.Stack.push(new(uint256.Int).SetUint64(*pc))returnnil,nil")
	body("opPush0", "scope.Stack.push(new(uint256.Int))")
	body("opPush1", "*pc+=1", "if*pc<codeLen{scope.Stack.push(integer.SetUint64(uint64(scope.Contract.Code[*pc])))}else{scope.Stack.push(integer.Clear())}")
	body("makePush", "startMin:=codeLen", "ifint(*pc+1)<startMin{startMin=int(*pc+1)}",
		"endMin:=codeLen", "ifstartMin+pushByteSize<endMin{endMin=startMin+pushByteSize}",
		"scope.Stack.push(integer.SetBytes(common.RightPadBytes(scope.Contract.Code[startMin:endMin],pushByteSize)))", "*pc+=sizereturnnil,nil}")
	body("opUndefined", "ErrInvalidOpCode{opcode:OpCode(scope.Contract.Code[*pc])}")
	body("NewEVMInterpreter", "instructionSetForConfig(evm.chainConfig,evm.Context.Random!=nil,evm.Context.BlockNumber,&evm.Context.Time)")
	run := body("EVMInterpreter.Run", "op=contract.GetOp(pc)",
		"ifcontract.frozen&&(frozenOpcodes[op]||contract.constructing&&constructorOpcodes[op]){returnnil,&ErrFrozenOpcode{opcode:op}}",
		"operation:=in.table[op]", "ifsLen:=stack.len();", "returnnil,&ErrStackUnderflow{stackLen:sLen,required:operation.minStack}",
		"returnnil,&ErrStackOverflow{stackLen:sLen,limit:operation.maxStack}",
		"ifcontract.frozen&&frozenExtcodeOpcodes[op]", "ifaddr:=common.Address(stack.peek().Bytes20());!in.evm.frozenExtcodeAllowed(addr){returnnil,&ErrFrozenOpcode{opcode:op}}",
		"if!contract.UseGas(cost)", "operation.memorySize(stack)", "operation.dynamicGas(in.evm,contract,stack,mem,memorySize)",
		"res,err=operation.execute(&pc,in,callContext)", "iferr!=nil{break}", "pc++")
	branches := regexp.MustCompile(`ifsLen:=stack\.len\(\);sLen(<|<=)operation\.minStack\{[^;]+?\}elseifsLen(>|>=)operation\.maxStack\{`).FindStringSubmatch(text(run))
	require(len(branches) == 3, "stack checks")
	values := map[string]any{
		"Limit": number(text(declarations["StackLimit"])), "Before": branches[1], "After": branches[2],
		"Masks": bitMasks(), "Stop": code("STOP"), "Push1": code("PUSH1"), "Dest": code("JUMPDEST"),
	}
	file, err := os.Create(filepath.Join(os.Args[2], "VMRules.lean"))
	require(err == nil, "rules output")
	require(template.Must(template.New("rules").Parse(rules)).Execute(file, values) == nil, "rules")
	require(file.Close() == nil, "close")
}

func main() {
	for _, name := range []string{"stack", "stack_table", "instructions", "eips", "jump_table", "opcodes", "interpreter", "contract", "frozen_policy", "gas_table", "memory_table", "operations_acl"} {
		load("core/vm/" + name + ".go")
	}
	load("core/vm/analysis.go")
	load("common/bytes.go")
	load("params/vars/protocol_params.go")
	load("params/ghost/internalnet.go")
	load("params/ghost/testnet.go")
	profile()
	emitTable()
	sourceRules()
}

const rules = `-- Generated from the interpreter, stack and instruction source.
import VMValues

namespace Ghost.VMStack

def limit : Nat := {{.Limit}}

def maximum (r : Row) := limit + r.declared.take - r.declared.give

def blocked (r : Row) (f : Frame) :=
  f.frozen && (r.frozen || (f.constructing && r.constructor))

def nodeGate (r : Row) (f : Frame) (depth : Nat) : Gate :=
  if blocked r f then .forbidden r.code
  else if depth {{.Before}} r.declared.take then .under depth r.declared.take
  else if depth {{.After}} maximum r then .over depth (maximum r)
  else if f.frozen && r.external && !f.allowed then .forbidden r.code
  else .execute

-- The data slice is bottom first. A supplied word models a new value
-- or the result written through peek. Access bounds are proved before
-- interpreting the defaults on List indexing.
def nodeAccess (stack : Data) (value : Word) : Access → Data
  | .push => stack ++ [value]
  | .pop => stack.take (stack.length - 1)
  | .peek => stack.set (stack.length - 1) value
  | .dup n => stack ++ [stack[stack.length - n]?.getD 0]
  | .swap n =>
    let top := stack.length - 1
    let other := stack.length - n
    (stack.set other (stack[top]?.getD 0)).set top (stack[other]?.getD 0)

def getOp (code : List UInt8) (pc : Nat) :=
  if pc < code.length then code[pc]!.toNat else {{.Stop}}

def pushData (code : List UInt8) (pc size : Nat) : List UInt8 :=
  if size = 0 then []
  else if size = 1 then [code[pc+1]?.getD 0]
  else
    let begin := min code.length (pc+1)
    let stop := min code.length (begin+size)
    let part := (code.drop begin).take (stop-begin)
    part ++ List.replicate (size-part.length) 0

def validDest (code : List UInt8) (isCode : Nat → Bool) (dest : Nat) : Bool :=
  if dest ≥ 2^64 || dest ≥ code.length then false
  else if getOp code dest ≠ {{.Dest}} then false
  else isCode dest

def branch (code : List UInt8) (isCode : Nat → Bool) (pc dest : Nat) (jump : Bool) : Option Nat :=
  if !jump then some ((pc+1) % 2^64)
  else if !(validDest code isCode dest) then none
  else some (((if dest = 0 then 2^64-1 else dest-1) + 1) % 2^64)

-- The signed byte comparison excludes all high-bit-set opcodes.
def width (op : Nat) : Nat :=
  if op ≥ 128 || op < {{.Push1}} then 0 else op - {{.Push1}} + 1

def masks : List Nat := {{.Masks}}

def bitGroup (n offset : Nat) : Nat :=
  let low := (255 * 2^offset) % 256
  if n = 16 then low + 256*255 + 65536*(255-low)
  else if n = 8 then low + 256*(255-low)
  else masks[n]?.getD 0 * 2^offset

def groups (n : Nat) : List Nat :=
  List.replicate (n/16) 16 ++ List.replicate (n%16/8) 8 ++
    (if n%8 = 0 then [] else [n%8])

def marked (target pos : Nat) : List Nat → Bool
  | [] => false
  | n :: ns => decide (pos ≤ target ∧ target < pos+n) || marked target (pos+n) ns

def advance (code : List UInt8) (pc : Nat) := pc+1+width (getOp code pc)

def nodeBitmap (code : List UInt8) (target : Nat) : Nat → Nat → Bool
  | 0,_ => false
  | fuel+1,pc =>
    if pc ≥ code.length then false
    else marked target (pc+1) (groups (width (getOp code pc))) ||
      nodeBitmap code target fuel (advance code pc)

def isInstruction (code : List UInt8) (target : Nat) :=
  !nodeBitmap code target code.length 0


-- Bitmap bytes indexed from zero. Only the first byte is merged. Later
-- bytes, when touched, are assigned directly by setN, set8 and set16.
abbrev Bytes := Nat → Nat

def slotMask (n off j : Nat) : Option Nat :=
  let a := (255 * 2^off) % 256
  let flag := masks[n]?.getD 0 * 2^off
  if j = 0 then some (if 8 ≤ n then a else flag % 256)
  else if j = 1 then
    if n = 16 then some 255
    else if n = 8 then some (255-a)
    else if n = 1 || flag/256 = 0 then none else some (flag/256)
  else if j = 2 && n = 16 then some (255-a)
  else none

def storeChunk (bits : Bytes) (pos n i : Nat) : Nat :=
  if i < pos/8 then bits i else
    match slotMask n (pos%8) (i - pos/8) with
    | none => bits i
    | some value => if i = pos/8 then bits i ||| value else value

def storeGroups (bits : Bytes) (pos : Nat) : List Nat → Bytes
  | [] => bits
  | n :: ns => storeGroups (storeChunk bits pos n) (pos+n) ns

def fillBitmap (code : List UInt8) : Nat → Nat → Bytes → Bytes
  | 0,_,bits => bits
  | fuel+1,pc,bits =>
    if pc ≥ code.length then bits else
      let sizes := groups (width (getOp code pc))
      fillBitmap code fuel (advance code pc) (storeGroups bits (pc+1) sizes)

def codeSegment (bits : Bytes) (pos : Nat) :=
  ((bits (pos/8) >>> (pos%8)) &&& 1) == 0

def packed (code : List UInt8) (target : Nat) :=
  codeSegment (fillBitmap code code.length 0 (fun _ => 0)) target

end Ghost.VMStack
`
