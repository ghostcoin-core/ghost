// Command fixtures encodes artificial public receipt fields with the
// node's consensus serializer. Topic digests are supplied observations.
package main

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/rlp"
)

var (
	coin  = ghosttree.TreeAccount(ghosttree.Coin)
	data  = ghosttree.TreeAccount(ghosttree.Data)
	other = common.Address{0x41}
	bloom = make([]byte, 256)
)

func repeat(n int, v byte) []byte { return bytes.Repeat([]byte{v}, n) }
func topic(v byte) common.Hash    { return common.BytesToHash(repeat(32, v)) }
func log(addr common.Address, payload []byte, tags ...byte) *types.Log {
	l := &types.Log{Address: addr, Data: payload}
	for _, tag := range tags {
		l.Topics = append(l.Topics, topic(tag))
	}
	return l
}
func wire(typ byte, status, gas uint64, logs ...*types.Log) []byte {
	r := &types.Receipt{Type: typ, Status: status, CumulativeGasUsed: gas, Logs: logs}
	raw, err := r.MarshalBinary()
	if err != nil {
		panic(err)
	}
	var decoded types.Receipt
	if err := decoded.UnmarshalBinary(raw); err != nil {
		panic(err)
	}
	rerun, err := decoded.MarshalBinary()
	if err != nil || !bytes.Equal(raw, rerun) {
		panic("receipt round trip")
	}
	return raw
}
func encode(x any) []byte {
	b, err := rlp.EncodeToBytes(x)
	if err != nil {
		panic(err)
	}
	return b
}
func envelope(logs ...any) []byte { return encode([]any{uint64(1), uint64(7), bloom, logs}) }
func main() {
	push := func(label string, raw []byte, account string, refuse int) {
		fmt.Printf("%s %s %d x%x\n", label, account, refuse, raw)
	}
	emit := func(label string, raw []byte) { push(label, raw, "coin", -1) }
	header := binary.BigEndian.AppendUint32(nil, 0x01020304)
	header = binary.BigEndian.AppendUint32(header, 0xff102037)
	head := append(header, repeat(32, 0xaa)...)
	amount := append(repeat(20, 0), repeat(12, 0xee)...)
	note, salt, money, pay := repeat(380, 0x41), repeat(16, 0x35), repeat(32, 0x1e), repeat(20, 0x53)
	join := func(parts ...[]byte) []byte { return bytes.Join(parts, nil) }
	commit := log(coin, join(head, amount, note, salt), 11)
	short := log(coin, join(head, note[:156], pay, money), 12, 88)
	reveal := log(coin, join(head, note, pay, money), 12, 89)
	policy := log(coin, join(head, note, pay, money, repeat(32, 0x90)), 13, 90)
	unrelated := log(other, []byte{2, 3}, 7, 8, 9, 10)
	spill := log(data, []byte{9, 1, 2}, 14, 22, 23, 24, 25)
	gap := log(data, []byte{1})
	emit("empty", wire(0, 1, 0))
	emit("typed", wire(types.GhostAccountTxType, 1, math.MaxUint64))
	emit("legacy", wire(0, 1, 1, commit))
	emit("payment", wire(types.GhostAccountTxType, 1, 222333, commit))
	emit("older", wire(types.GhostRevealTxType, 1, 333, short))
	emit("remainder", wire(types.GhostRevealTxType, 1, 1, reveal))
	emit("policy", wire(types.GhostPolicyRevealTxType, 1, 2, policy))
	emit("adjacent", wire(0, 1, 5, unrelated, commit, spill, short))
	emit("failed", wire(0, 0, 0, unrelated))
	emit("failedCoin", wire(0, 0, 0, commit))
	emit("noTopics", wire(0, 1, 1, log(coin, nil)))
	emit("unknown", wire(0, 1, 1, log(coin, nil, 211)))
	emit("small", wire(0, 1, 1, log(coin, commit.Data[:467], 11)))
	emit("twoTopics", wire(0, 1, 1, log(coin, commit.Data, 11, 11)))
	emit("oneTopic", wire(0, 1, 1, log(coin, nil, 12)))
	emit("threeTopics", wire(0, 1, 1, log(coin, nil, 13, 99, 1)))
	emit("badWidth", wire(0, 1, 1, log(coin, nil, 12, 8)))
	emit("shortPolicy", wire(0, 1, 1, log(coin, nil, 13, 1)))
	push("spill", wire(0, 1, 8, unrelated, gap, spill, unrelated, log(data, nil, 4, 5)), "data", -1)
	push("refused", wire(0, 1, 8, unrelated, gap, spill, gap), "data", 2)
	push("failedData", wire(0, 0, 8, spill), "data", -1)
	emit("zero", nil)
	emit("typeOnly", []byte{82})
	emit("zeroTag", append([]byte{0}, wire(0, 1, 0)...))
	emit("tagBoundary", append([]byte{127}, wire(0, 1, 0)...))
	emit("notList", []byte{0x80})
	emit("extraOuter", append(wire(0, 1, 0), 0x80))
	emit("truncated", wire(0, 1, 0)[:20])
	emit("overlong", []byte{0xf8, 1, 0xc0})
	emit("fiveDigits", []byte{0xfc, 1, 0, 0, 0, 0})
	emit("zeroLengthDigit", []byte{0xf9, 0, 56})
	emit("wrappedLiteral", encode([]any{rlp.RawValue{0x81, 1}, uint64(1), bloom, []any{}}))
	emit("badStatus", encode([]any{[]byte{0}, uint64(7), bloom, []any{}}))
	emit("gasZero", encode([]any{uint64(1), []byte{0, 1}, bloom, []any{}}))
	emit("gasWidth", encode([]any{uint64(1), repeat(9, 1), bloom, []any{}}))
	emit("bloomWidth", encode([]any{uint64(1), uint64(1), bloom[:255], []any{}}))
	emit("missingLogs", encode([]any{uint64(1), uint64(1), bloom}))
	emit("extraField", encode([]any{uint64(1), uint64(1), bloom, []any{}, []byte{1}}))
	emit("stringLogs", encode([]any{uint64(1), uint64(1), bloom, []byte{2}}))
	emit("notLog", envelope([]byte{1, 2}))
	emit("address", envelope([]any{repeat(19, 0), []any{}, []byte{1}}))
	emit("badTopic", envelope([]any{other, []any{repeat(31, 1)}, []byte{}}))
	emit("lateTopic", envelope([]any{other, []any{topic(1), topic(2), topic(3), repeat(33, 7)}, []byte{}}))
	emit("topicList", envelope([]any{other, []any{[]any{}}, []byte{}}))
	emit("extraLogField", envelope([]any{coin, []any{}, []byte{}, []byte{}}))
	push("badAfter", envelope(gap, unrelated, []byte{9}), "data", -1)
	push("earlyRefusal", envelope(gap, unrelated, []byte{9}), "data", 0)
}
