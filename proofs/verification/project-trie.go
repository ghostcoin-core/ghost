// Check the trie position, header limit and path selectors of the
// selected node. Parsing never invokes the input tree's build scripts.
package main

import (
	"fmt"
	"go/ast"
	"os"
	"strings"
)

func widthProjection(r *ast.File) string {
	body := function(r, "AppendUint64")
	if len(body) != 2 {
		panic("unexpected integer encoding")
	}
	expect(text(body[0]), "if i == 0 { return append(b, 0x80) } else if i < 128 { return append(b, byte(i)) }")
	branches := body[1].(*ast.SwitchStmt)
	if branches.Init != nil || branches.Tag != nil || len(branches.Body.List) != 8 {
		panic("integer encoding is not an eight-way width switch")
	}
	var out strings.Builder
	for k, raw := range branches.Body.List {
		c := raw.(*ast.CaseClause)
		width := k + 1
		shifts := []string{"b", fmt.Sprintf("0x%02x", 128+width)}
		for i := width - 1; i > 0; i-- {
			shifts = append(shifts, fmt.Sprintf("byte(i>>%d)", 8*i))
		}
		shifts = append(shifts, "byte(i)")
		if len(c.Body) != 1 {
			panic("unexpected variable-width return")
		}
		expect(text(c.Body[0]), "return append("+strings.Join(shifts, ", ")+")")
		if width == 8 {
			if len(c.List) != 0 {
				panic("missing eight-byte fallback")
			}
			fmt.Fprint(&out, width)
		} else {
			if len(c.List) != 1 {
				panic("missing single width condition")
			}
			bits := number(capture(c.List[0], `i < \(1 << ([0-9]+)\)`))
			fmt.Fprintf(&out, "  if n < 2^%d then %d else", bits, width)
			if width < 7 {
				out.WriteString("\n")
			} else {
				out.WriteString(" ")
			}
		}
	}
	return out.String()
}

func checkIndexedValues(dir string) {
	t := read(dir, "core/types/transaction.go", "281c5260f45dc163731c0f1afcd2e1a01416663b87c7b6ef7ce6735ed8057e7c")
	g := read(dir, "core/types/tx_ghost_private.go", "5c244e7613c101c2dc45fde9af6b2deb922ad06241ddd88972ef4f9d1f5a7974")
	h := read(dir, "core/types/hashing.go", "c5a68b2b213c50a3b9934420f30f963dde8c04a9c88b342097dda0fe50b485db")
	method(t, "Transactions", "EncodeIndex").exact("tx := s[i]",
		"if tx.Type() == LegacyTxType { rlp.Encode(w, tx.inner) } else { tx.encodeTyped(w) }")
	method(t, "*Transaction", "encodeTyped").exact("w.WriteByte(tx.Type())", "return tx.inner.encode(w)")
	branch := method(t, "*Transaction", "Hash")[2].(*ast.IfStmt)
	for _, typ := range []string{"GhostRevealTx", "GhostDataRevealTx"} {
		expect(text(branch.Init), "reveal, ok := tx.inner.(*"+typ+")")
		expect(text(branch.Cond), "ok")
		body(branch.Body.List).exact("h = reveal.hash()")
		branch = branch.Else.(*ast.IfStmt)
		method(g, "*"+typ, "txType").exact("return " + typ + "Type")
		method(g, "*"+typ, "hash").exact("return crypto.Keccak256Hash([]byte{" + typ + "Type}, tx.Payload)")
		method(g, "*"+typ, "encode").exact("_, err := b.Write(tx.Payload)", "return err")
	}
	function(h, "DeriveSha").contains(
		"for i := 1; i < list.Len() && i <= 0x7f; i++ { indexBuf = rlp.AppendUint64(indexBuf[:0], uint64(i)) value := encodeForDerive(list, i, valueBuf) hasher.Update(indexBuf, value) }",
		"if list.Len() > 0 { indexBuf = rlp.AppendUint64(indexBuf[:0], 0) value := encodeForDerive(list, 0, valueBuf) hasher.Update(indexBuf, value) }",
		"for i := 0x80; i < list.Len(); i++ { indexBuf = rlp.AppendUint64(indexBuf[:0], uint64(i)) value := encodeForDerive(list, i, valueBuf) hasher.Update(indexBuf, value) }")
}

func checkPathSelection(dir string) {
	p := read(dir, "trie/proof.go", "54b440deece84e2c804669b681e57ebb5c9be928c8bb546b44aa71235769bda2")
	d := read(dir, "trie/node.go", "5a313c8af1a84baca4d5dc0d82349f93b511c4f13e6aeb05f80ce008dac93172")
	e := read(dir, "trie/encoding.go", "027cb0502cea7890c2887ef96dcb5f61951c4b5537cf4d39684e1899ea832845")
	function(e, "keybytesToHex").exact("l := len(str)*2 + 1", "var nibbles = make([]byte, l)",
		"for i, b := range str { nibbles[i*2] = b / 16 nibbles[i*2+1] = b % 16 }",
		"nibbles[l-1] = 16", "return nibbles")
	function(e, "compactToHex").contains("base := keybytesToHex(compact)",
		"if base[0] < 2 { base = base[:len(base)-1] }",
		"chop := 2 - base[0]&1", "return base[chop:]")
	function(d, "decodeShort").contains("key := compactToHex(kbuf)",
		"if hasTerm(key) { val, _, err := rlp.SplitString(rest) if err != nil { return nil, fmt.Errorf(\"invalid value node: %v\", err) } return &shortNode{key, valueNode(val), flag}, nil }",
		"r, _, err := decodeRef(rest)")
	function(d, "decodeFull").contains(
		"for i := 0; i < 16; i++ { cld, rest, err := decodeRef(elems) if err != nil { return n, wrapError(err, fmt.Sprintf(\"[%d]\", i)) } n.Children[i], elems = cld, rest }",
		"val, _, err := rlp.SplitString(elems)", "if len(val) > 0 { n.Children[16] = valueNode(val) }")
	v := function(p, "VerifyProof")
	v[:2].exact("key = keybytesToHex(key)", "wantHash := rootHash")
	body(v[2].(*ast.ForStmt).Body.List).contains(
		"buf, _ := proofDb.Get(wantHash[:])", "n, err := decodeNode(wantHash[:], buf)",
		"keyrest, cld := get(n, key, true)",
		"switch cld := cld.(type) { case nil: return nil, nil case hashNode: key = keyrest copy(wantHash[:], cld) case valueNode: return cld, nil }")
	selector := function(p, "get")[0].(*ast.ForStmt).Body.List[0].(*ast.TypeSwitchStmt)
	short := selector.Body.List[0].(*ast.CaseClause)
	full := selector.Body.List[1].(*ast.CaseClause)
	expect(text(short.List[0]), "*shortNode")
	expect(text(full.List[0]), "*fullNode")
	body(short.Body).contains("if len(key) < len(n.Key) || !bytes.Equal(n.Key, key[:len(n.Key)]) { return nil, nil }", "tn = n.Val", "key = key[len(n.Key):]")
	body(full.Body).contains("tn = n.Children[key[0]]", "key = key[1:]")
}

func projectPosition(dir, dest string) {
	g := read(dir, "params/ghost/gaslimit.go", "f30f16e47b083b8de477922e5837839b28651c104fe08a17154b654fbf43de41")
	b := read(dir, "consensus/randomx/consensus.go", "0d05c15b9ed4ca6e15e95ef163830803c41e908c643a145b19417c5e3beaf045")
	r := read(dir, "rlp/raw.go", "3523b9b9f24a458e6f2cac148c70ea9e329c0a8c0c320627be9f3649d69a4738")
	method(b, "*RandomX", "verifyHeader").contains(
		`if header.GasLimit > ghost.MaxBlockGasLimit { return fmt.Errorf("%w: have %v, max %v", errGasLimitAboveMax, header.GasLimit, ghost.MaxBlockGasLimit) }`,
		`if header.GasUsed > header.GasLimit { return fmt.Errorf("invalid gasUsed: have %d, gasLimit %d", header.GasUsed, header.GasLimit) }`)
	checkIndexedValues(dir)
	checkPathSelection(dir)
	result := fmt.Sprintf(positionSource, value(g, "MaxBlockGasLimit"), widthProjection(r))
	if err := os.WriteFile(dest, []byte(result), 0600); err != nil {
		panic(err)
	}
}

const positionSource = `import ReceiptEncoding

-- Projected from the selected node index encoding and block limit.
namespace Ghost.Opening

def blockCeiling : Nat := %d

def positionWidth (n : Nat) : Nat :=
%s

def encodePosition (n : Nat) :=
  if n = 0 then [128] else
  if n < 128 then [n] else
  (128 + positionWidth n) :: fixed (positionWidth n) n

def pathKey : List Nat → List Nat
  | [] => [16]
  | b :: bs => b / 16 :: b %% 16 :: pathKey bs

end Ghost.Opening
`
