// Anchor the modeled balance movements to the selected node revision.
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
		panic("review supply mapping for " + name)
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
func main() {
	network := read("params/ghost/testnet.go", "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8")
	genesis := read("core/genesis.go", "0c502f838f230ad41342b229900c87c019ef401c20dbb6c7f8cb5375dbad8d60")
	network["TestNetGenesis"].expect(0, `return &genesisT.Genesis{Config: profileChainConfig(TestNetChainID), Timestamp: TestNetTimestamp, ExtraData: []byte(TestNetExtraData), GasLimit: InternalNetGasLimit, Difficulty: big.NewInt(TestNetStartDifficulty), BaseFee: big.NewInt(vars.InitialBaseFee), Alloc: genesisT.GenesisAlloc{}}`)
	network["TestNetParams"].expect(0, `launch := ghostrules.Launch30s()`)
	genesis["GenesisToBlock"].expect(1, `root, err := gaHash(&g.Alloc, g.IsVerkle())`)
	genesis["GenesisToBlock"].expect(3, `err = gaFlush(&g.Alloc, triedb.NewDatabase(db, nil), db)`)
	genesis["CommitGenesis"].expect(0, `block := GenesisToBlock(g, db)`)

	// Review the whole paths as well as the individual projected expressions.
	profile := read("params/ghost/mainnet.go", "3d149386571515b7ac115be33a2b5092a76dd7658d1a7c62c7c056655eaa4e33")
	profile["MainNetLaunchTime"].expect(0, "0")
	chain := read("internal/ghostgenesis/chain.go", "afa40927ee48a2478c53c43354db55b4e69e106ff4536d640ca5408b30ea42a4")
	chain["mainnetCheckpointHeight"].expect(0, "971712")
	read("internal/ghostgenesis/bitcoin.go", "2cb712aa04917acb55218db96f02d2c45d39f3bf458f1c19143d2e74427b62b6")
	rule := read("internal/ghostgenesis/rule.go", "fd4ce314ed191cbe0b91d2b7cdd6aac507db00e2fef89629dd5c68e878e0d436")
	rule["MedianTimeBlocks"].expect(0, "11")
	rule["Confirmations"].expect(0, "6")
	rule["GenesisOffset"].expect(0, "6000")
	rule["medianTimePast"].expect(0, `times := make([]uint32, 0, MedianTimeBlocks)`)
	rule["medianTimePast"].expect(1, `for b := n; b != nil && len(times) < MedianTimeBlocks; b = b.parent { times = append(times, b.header.Time) }`)
	rule["medianTimePast"].expect(2, `if len(times) < MedianTimeBlocks { return 0, false }`)
	rule["medianTimePast"].expect(3, `sort.Slice(times, func(i, j int) bool { return times[i] < times[j] })`)
	rule["medianTimePast"].expect(4, `return times[MedianTimeBlocks/2], true`)
	rule["selectBlock"].expect(1, `for _, n := range tree.nodes { switch { case len(best) == 0 || n.work.Cmp(best[0].work) > 0: best = []*headerNode{n} case n.work.Cmp(best[0].work) == 0: best = append(best, n) } }`)
	rule["selectBlock"].expect(2, `sel, err := selectOn(best[0], tl)`)
	rule["selectBlock"].expect(3, `for _, tip := range best[1:] { other, otherErr := selectOn(tip, tl) if (err == nil) != (otherErr == nil) || (err == nil && other.block != sel.block) { return nil, fmt.Errorf("%w: tips %x and %x", ErrTiedBranches, Display(best[0].hash), Display(tip.hash)) } }`)
	launch := read("internal/ghostgenesis/genesis.go", "133fb52e44b3686e870bbeca3d5b46cf02b6709ece2e01d69d70c030075a50a2")
	launch["genesisTime"].expect(0, `return uint64(medianTime) + GenesisOffset`)
	launch["genesisOf"].expect(2, `anchor := Display(bitcoinHash)`)
	launch["genesisOf"].expect(3, `return &genesisT.Genesis{Config: ghost.MainNetConfig(), Timestamp: genesisTime(medianTime), ExtraData: anchor[:], GasLimit: GenesisGasLimit, Difficulty: new(big.Int).Set(p.StartDifficulty), BaseFee: big.NewInt(vars.InitialBaseFee), Alloc: genesisT.GenesisAlloc{}}, nil`)
	start := read("eth/ethconfig/mainnet.go", "c3d1f970d8f2cb362dde19c938422907553af0702a751f146da15481c1072752")
	start["SelectMainNet"].expect(1, `return c.selectMainNet(path, ghost.MainNetLaunchTime, time.Now().Unix())`)
	start["selectMainNet"].expect(0, `if launch == 0 { return errMainNetUnscheduled }`)
	start["selectMainNet"].expect(3, `headers, err := ghostgenesis.ReadSnapshot(path)`)
	command := read("internal/ghostgenesis/command.go", "78c126c0ef5a245fb64316b38e3e831a6cbfd89560775ae6943addf7e1dd2a7d")
	command["Run"].expect(0, `if len(args) > 0 && args[0] == "launch" { return runLaunch(args[1:], ghost.MainNetLaunchTime, time.Now().Unix(), stdout, stderr) }`)
	command["runLaunch"].expect(5, `if cutoff == 0 { return errors.New("no mainnet launch time is frozen") }`)
	command["runLaunch"].expect(6, `if now < 0 || uint64(now) < cutoff { return errors.New("the mainnet launch cutoff has not arrived") }`)
	command["runLaunch"].expect(7, `headers, err := ReadSnapshot(*path)`)
	command["runLaunch"].expect(9, `return writeDerivation(mainnetChain(), cutoff, headers, stdout)`)
	read("eth/ethconfig/config.go", "3e538d369ac6f3c22952d03fee5c06e40ce9f8e6ab783fe831165de737bfa239")

	commit := read("core/ghostpriv/commit.go", "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958")
	reveal := read("core/ghostpriv/reveal.go", "737b7ad9d7050d0bfdb645d8c7396c31205bb69efa0813c855f1cc49e2aefc50")
	policy_reveal := read("core/ghostpriv/policy_reveal.go", "9c9dd346e22f5da7a858fc6a6bd31dfdbaaa955046e0f61237f72192ffae6f4f")
	policy_action := read("core/ghostpriv/policy_action.go", "b9de05c1c581a762cf1b9b30740d3cbd635357b85b2816d8e0e3abc838cd934c")
	escrow := read("core/ghostpriv/escrow.go", "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14")
	ghostpriv := read("core/ghostpriv/ghostpriv.go", "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf")
	consensus := read("consensus/randomx/consensus.go", "0d05c15b9ed4ca6e15e95ef163830803c41e908c643a145b19417c5e3beaf045")
	commit["ApplyCommit"].expect(1, `if st.GetBalance(from).Lt(c.Value) { return fmt.Errorf("%w: address %v", ErrCommitFunds, from.Hex()) }`)
	commit["ApplyCommit"].expect(2, `if err := appendCommit(st, height, c); err != nil { return err }`)
	commit["ApplyCommit"].expect(3, `st.SubBalance(from, c.Value)`)
	commit["ApplyDataCommit"].expect(1, `if st.GetBalance(from).Lt(DataReserve) { return fmt.Errorf("%w: address %v", ErrCommitFunds, from.Hex()) }`)
	commit["ApplyDataCommit"].expect(8, `if err := addTotal(st, SlotTotalIn, DataReserve); err != nil { st.RevertToSnapshot(snap) return err }`)
	commit["ApplyDataCommit"].expect(9, `st.SubBalance(from, DataReserve)`)
	commit["appendCommit"].expect(6, `if err := addTotal(st, SlotTotalIn, c.Value); err != nil { st.RevertToSnapshot(snap) return err }`)
	reveal["applyCheckedReveal"].expect(10, `if err := addTotal(st, SlotTotalOut, new(uint256.Int).Add(r.Out, r.Fee)); err != nil { return fail(err) }`)
	reveal["applyCheckedReveal"].expect(11, `st.AddBalance(r.Recipient, r.Out)`)
	reveal["applyCheckedReveal"].expect(12, `st.AddBalance(env.Header.Coinbase, fee.Tip)`)
	reveal["ApplyDataReveal"].expect(4, `if err := addTotal(st, SlotTotalOut, DataReserve); err != nil { st.RevertToSnapshot(snap) return err }`)
	reveal["ApplyDataReveal"].expect(5, `st.AddBalance(env.Header.Coinbase, fee.Tip)`)
	policy_reveal["ApplyPolicyReveal"].expect(20, `if !r.Out.IsZero() { err := OpenEscrowSlot(st, r.Marker, &EscrowSlot{Policy: r.Policy, Out: r.Out, Height: height, Timestamp: env.Header.Time, ParamsHash: r.ParamsHash, ActionTag: r.ActionTag, ActionSalt: r.ActionSalt, Instr: r.Instr}) if err != nil { return fail(err) } }`)
	policy_reveal["ApplyPolicyReveal"].expect(21, `if err := addTotal(st, SlotTotalOut, r.Fee); err != nil { return fail(err) }`)
	policy_reveal["ApplyPolicyReveal"].expect(22, `st.AddBalance(env.Header.Coinbase, fee.Tip)`)
	policy_action["SettleAction"].expect(2, `if fee.Total == nil || fee.Burn == nil || fee.Tip == nil || !new(uint256.Int).Add(fee.Burn, fee.Tip).Eq(fee.Total) || !fee.Total.Eq(a.Debit) { return nil, fmt.Errorf("%w: debit %v not split into burn and tip", ErrActionDebit, a.Debit) }`)
	policy_action["SettleAction"].expect(5, `if err := DebitEscrowSlot(st, height, slot.Policy, a.Marker, a.Debit); err != nil { st.RevertToSnapshot(snap) return nil, fmt.Errorf("%w: %w", ErrActionDebit, err) }`)
	policy_action["SettleAction"].expect(6, `st.AddBalance(env.Header.Coinbase, fee.Tip)`)
	escrow["OpenEscrowSlot"].expect(4, `if err := addTotal(st, SlotTotalOut, slot.Out); err != nil { st.RevertToSnapshot(snap) return err }`)
	escrow["OpenEscrowSlot"].expect(5, `if err := addTotal(st, SlotTotalEscrow, slot.Out); err != nil { st.RevertToSnapshot(snap) return err }`)
	escrow["OpenEscrowSlot"].expect(6, `writeEscrowSlot(st, marker, nil, slot)`)
	escrow["PayEscrowSlot"].expect(4, `if err := subTotal(st, SlotTotalEscrow, amount); err != nil { return err }`)
	escrow["PayEscrowSlot"].expect(6, `st.AddBalance(dest, amount)`)
	escrow["RecommitEscrowSlot"].expect(5, `if err := subTotal(st, SlotTotalEscrow, amount); err != nil { return err }`)
	escrow["RecommitEscrowSlot"].expect(6, `if err := appendCommit(st, height, &Commit{F: f, Value: new(uint256.Int).Set(amount), Note: note, Salt: &salt}); err != nil { st.RevertToSnapshot(snap) return err }`)
	escrow["CloseEscrowSlot"].expect(3, `if err := subTotal(st, SlotTotalEscrow, forfeited); err != nil { return err }`)
	escrow["CloseEscrowSlot"].expect(4, `s.Forfeited.Add(s.Forfeited, forfeited)`)
	escrow["DebitEscrowSlot"].expect(5, `if err := subTotal(st, SlotTotalEscrow, debit); err != nil { return err }`)
	ghostpriv["Totals"].expect(0, `in = new(uint256.Int).SetBytes32(st.GetState(ghost.PrivTotalsAccount, ghosttree.Slot(SlotTotalIn)).Bytes())`)
	ghostpriv["Totals"].expect(1, `out = new(uint256.Int).SetBytes32(st.GetState(ghost.PrivTotalsAccount, ghosttree.Slot(SlotTotalOut)).Bytes())`)
	ghostpriv["Hidden"].expect(0, `in, out := Totals(st)`)
	ghostpriv["Hidden"].expect(1, `if out.Gt(in) { return nil, fmt.Errorf("%w: total out %v above total in %v", ErrTotals, out, in) }`)
	ghostpriv["Hidden"].expect(2, `return new(uint256.Int).Sub(in, out), nil`)
	ghostpriv["addTotal"].expect(2, `sum, overflow := new(uint256.Int).AddOverflow(cur, v)`)
	ghostpriv["addTotal"].expect(3, `if overflow { return fmt.Errorf("%w: slot %d overflows", ErrTotals, slot) }`)
	ghostpriv["addTotal"].expect(6, `st.SetState(ghost.PrivTotalsAccount, key, common.Hash(sum.Bytes32()))`)
	ghostpriv["subTotal"].expect(2, `if v.Gt(cur) { return fmt.Errorf("%w: slot %d below zero", ErrTotals, slot) }`)
	ghostpriv["subTotal"].expect(3, `st.SetState(ghost.PrivTotalsAccount, key, common.Hash(new(uint256.Int).Sub(cur, v).Bytes32()))`)
	consensus["Finalize"].expect(0, `state.AddBalance(header.Coinbase, r.params.BlockReward(header.Number.Uint64()))`)
}
