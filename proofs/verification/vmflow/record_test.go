// Compiled as an overlay in the pinned node's core package.
package core

import (
	"bytes"
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/holiman/uint256"
)

type flowProgram struct {
	name               string
	code               []byte
	gas                uint64
	data, slots, warm  []byte
	accounts, warmPeer bool
	zero, policy       bool
	peerCode           []byte
	cancelEvent        int // One-based event number. Zero leaves the frame uninterrupted.
}

// Stable synthetic header values let the production GetHashFn exercise
// its cache and the full 256-block opcode window without a live chain.
type flowChain struct{ ChainContext }

func flowHeaderValue(n uint64) common.Hash {
	return common.BigToHash(new(big.Int).SetUint64(n + 32))
}

func (flowChain) GetHeader(label common.Hash, n uint64) *types.Header {
	if n == 0 || n > 256 || flowHeaderValue(n) != label {
		return nil
	}
	return &types.Header{Number: new(big.Int).SetUint64(n), ParentHash: flowHeaderValue(n - 1)}
}

func flowPrograms() []flowProgram {
	var cases []flowProgram
	add := func(label string, gas uint64, code ...byte) {
		cases = append(cases, flowProgram{name: label, code: code, gas: gas})
	}
	add("zeroBudget", 0, 0x00)
	add("implicitStop", 2, 0x5f)
	add("shortPush1", 3, 0x60)
	add("shortPush32", 3, 0x7f, 0x12, 0x34)
	add("skipData", 32, 0x63, 0x5b, 0x20, 0x56, 0xff, 0x58, 0x5a, 0x00)
	add("jump", 12, 0x60, 4, 0x56, 0x00, 0x5b, 0)
	add("jumpData", 32, 0x60, 4, 0x56, 0x60, 0x5b, 0)
	add("jumpEnd", 32, 0x60, 3, 0x56)
	add("jumpWrongByte", 32, 0x60, 3, 0x56, 0)
	add("wideJump", 32, 0x68, 1, 0, 0, 0, 0, 0, 0, 0, 11, 0x56, 0x5b)
	add("zeroCondition", 15, 0x5f, 0x60, 99, 0x57, 0)
	add("nonzeroCondition", 16, 0x60, 1, 0x60, 99, 0x57, 0)
	add("skippedInvalid", 32, 0x60, 1, 0x60, 6, 0x57, 0xfe, 0x5b, 0)
	add("countedLoop", 144, 0x60, 3, 0x5b, 0x60, 1, 0x90, 0x03, 0x80, 0x60, 2, 0x57, 0)
	add("outOfGasLoop", 30, 0x5b, 0x5f, 0x56)
	add("unpaidPush", 2, 0x60, 1)
	add("underflow", 0, 0x57)
	add("invalid", 100, 0xfe)
	add("invalidGap", 100, 0x0e)
	add("arithmetic", 100, 0x60, 2, 0x60, 3, 0x01, 0x60, 4, 0x02, 0x60, 5, 0x90, 0x04, 0x60, 3, 0x90, 0x06, 0)
	add("zeroDivisor", 100, 0x5f, 0x60, 9, 0x04, 0x60, 12, 0x06, 0)
	add("wrap", 100, 0x60, 1, 0x5f, 0x03, 0x60, 1, 0x01, 0)
	add("compare", 100, 0x60, 9, 0x60, 8, 0x10, 0x60, 8, 0x11, 0x5f, 0x14, 0x15, 0)
	add("bits", 100, 0x60, 5, 0x60, 3, 0x16, 0x60, 0x80, 0x17, 0x60, 1, 0x18, 0x19, 0x60, 31, 0x1a, 0)
	add("shift", 100, 0x60, 5, 0x60, 8, 0x1b, 0x60, 4, 0x1c, 0x61, 1, 0, 0x1b, 0)
	add("signedDiv", 100, 0x60, 3, 0x60, 7, 0x5f, 0x03, 0x05, 0)
	add("signedRem", 100, 0x60, 3, 0x60, 7, 0x5f, 0x03, 0x07, 0)
	add("negativeDivisor", 100, 0x60, 3, 0x5f, 0x03, 0x60, 7, 0x05, 0)
	add("signedZero", 100, 0x5f, 0x60, 7, 0x05, 0x60, 7, 0x07, 0)
	add("signedLimit", 100, 0x5f, 0x19, 0x60, 1, 0x60, 255, 0x1b, 0x05, 0)
	add("fullAdd", 100, 0x60, 3, 0x60, 1, 0x5f, 0x19, 0x08, 0)
	add("fullMul", 100, 0x60, 3, 0x60, 2, 0x60, 1, 0x60, 255, 0x1b, 0x09, 0)
	add("zeroModulus", 100, 0x5f, 0x60, 9, 0x60, 2, 0x08, 0x60, 9, 0x60, 2, 0x09, 0)
	add("signExtend", 100, 0x60, 128, 0x5f, 0x0b, 0x61, 255, 127, 0x5f, 0x0b, 0x60, 32, 0x0b, 0)
	add("signedCompare", 100, 0x5f, 0x5f, 0x19, 0x12, 0x5f, 0x19, 0x60, 1, 0x13, 0)
	add("shiftSigned", 100, 0x60, 7, 0x5f, 0x03, 0x60, 1, 0x1d, 0)
	add("shiftBoundary", 100, 0x60, 128, 0x5f, 0x0b, 0x61, 1, 0, 0x1d, 0x61, 1, 1, 0x1d, 0)
	add("shiftPositive", 100, 0x60, 128, 0x61, 1, 1, 0x1d, 0)
	add("underAddmod", 100, 0x60, 1, 0x60, 2, 0x08, 0)
	add("shortMulmod", 13, 0x5f, 0x5f, 0x5f, 0x09, 0)
	add("senderContext", 100, 0x30, 0x32, 0x33, 0x3a, 0x3d, 0x47, 0)
	add("blockContext", 100, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x48, 0)
	add("ancestorWindow", 200, 0x5f, 0x40, 0x60, 1, 0x40, 0x61, 1, 0, 0x40, 0x61, 1, 1, 0x40, 0x60, 2, 0x40, 0)
	add("ancestorOverflow", 100, 0x68, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0x40, 0)
	add("retainBalance", 30000, 0x47, 0x60, 2, 0x55, 0x47, 0)
	add("rollbackBalance", 30000, 0x47, 0x60, 2, 0x55, 0x47, 0x5f, 0x5f, 0xfd)
	add("value", 100, 0x34, 0x50, 0x38, 0x58, 0x5a, 0)
	add("writeReturn", 100, 0x60, 42, 0x5f, 0x53, 0x60, 1, 0x5f, 0x60, 1, 0x5e, 0x59, 0x60, 2, 0x5f, 0xf3)
	add("wordReturn", 100, 0x61, 1, 2, 0x5f, 0x52, 0x5f, 0x51, 0x60, 2, 0x60, 30, 0xf3)
	add("copyCode", 100, 0x60, 4, 0x60, 9, 0x5f, 0x39, 0x60, 4, 0x5f, 0xf3, 0x58, 0x59)
	add("zeroLength", 5, 0x5f, 0x5f, 0xf3)
	add("memoryOverflow", 100, 0x68, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0x51)
	add("unpaidExpansion", 5, 0x5f, 0x51)
	add("revertOutput", 100, 0x60, 99, 0x5f, 0x53, 0x60, 1, 0x5f, 0xfd)
	add("transient", 300, 0x60, 33, 0x5f, 0x5d, 0x5f, 0x5c, 0)
	add("coldWrite", 30000, 0x60, 42, 0x60, 1, 0x55, 0x60, 1, 0x54, 0)
	add("restoreZero", 30000, 0x60, 42, 0x5f, 0x55, 0x5f, 0x5f, 0x55, 0x5f, 0x54, 0)
	add("unfundedStore", 10000, 0x60, 42, 0x5f, 0x55, 0)
	add("sentry", 2304, 0x5f, 0x5f, 0x55, 0)
	add("unpaidLoad", 2101, 0x5f, 0x54, 0)
	cases = append(cases,
		flowProgram{name: "input", code: []byte{0x36, 0x5f, 0x35, 0x60, 5, 0x5f, 0x5f, 0x37, 0x60, 5, 0x5f, 0xf3}, gas: 100, data: []byte{2, 0, 7}},
		flowProgram{name: "prewarmed", code: []byte{0x60, 1, 0x54, 0x60, 1, 0x55, 0x60, 1, 0x54, 0}, gas: 1000, slots: []byte{1}, warm: []byte{1, 1}},
		flowProgram{name: "restoreOriginal", code: []byte{0x5f, 0x60, 1, 0x55, 0x60, 9, 0x60, 1, 0x55, 0}, gas: 30000, slots: []byte{1}},
	)
	for _, x := range []struct {
		name   string
		suffix []byte
	}{
		{"clear", []byte{0}}, {"rollback", []byte{0x5f, 0x5f, 0xfd}}, {"burn", []byte{0xfe}},
		{"failedJump", []byte{0x60, 42, 0x56}}, {"failedAfterClear", []byte{0x60, 42, 0x5f, 0x55}},
	} {
		code := append([]byte{0x5f, 0x60, 1, 0x55}, x.suffix...)
		cases = append(cases, flowProgram{name: x.name, code: code, gas: 12000, slots: []byte{1}})
	}
	var many []byte
	slots := []byte{1, 2, 3, 4, 5, 6}
	for _, key := range slots {
		many = append(many, 0x5f, 0x60, key, 0x55)
	}
	cases = append(cases, flowProgram{name: "cap", code: append(many, 0), gas: 40000, slots: slots})

	// LOG topics are popped after the memory offset and count. Exercise
	// non-word-aligned slices, topic order and memory reuse after AddLog.
	for n := byte(0); n <= 4; n++ {
		code := []byte{0x60, 0x9c, 0x60, 31, 0x53}
		for i := n; i != 0; i-- {
			code = append(code, 0x61, i, i+20)
		}
		code = append(code, 0x60, 4, 0x60, 29, byte(vm.LOG0)+n, 0)
		add(fmt.Sprintf("log%d", n), 3000, code...)
	}
	add("logExact", 379, 0x5f, 0x5f, 0xa0, 0)
	add("logShort", 378, 0x5f, 0x5f, 0xa0, 0)
	add("logZeroWidth", 500, 0x5f, 0x5f, 0x19, 0xa0, 0)
	add("logUnderflow", 3000, 0x5f, 0x5f, 0xa1, 0)
	add("logReuse", 2000, 0x60, 33, 0x5f, 0x53, 0x5f, 0x19, 0x60, 1, 0x5f, 0xa1,
		0x60, 44, 0x5f, 0x53, 0x60, 1, 0x5f, 0xa0, 0)
	add("logRollback", 3000, 0x5f, 0x5f, 0xa0, 0x5f, 0x5f, 0xfd)
	add("logException", 3000, 0x5f, 0x5f, 0xa0, 0xfe)
	add("returnEmpty", 9, 0x5f, 0x5f, 0x5f, 0x3e, 0)
	add("returnDstWide", 100, 0x5f, 0x5f, 0x5f, 0x19, 0x3e, 0)
	add("returnSrcWide", 100, 0x5f, 0x5f, 0x19, 0x5f, 0x3e, 0)
	add("returnEmptyOffset", 100, 0x5f, 0x60, 1, 0x5f, 0x3e, 0)
	add("returnResize", 100, 0x60, 1, 0x5f, 0x60, 33, 0x3e, 0)
	add("returnUnpaid", 16, 0x60, 1, 0x5f, 0x60, 33, 0x3e, 0)
	add("returnCountWide", 100, 0x5f, 0x19, 0x5f, 0x5f, 0x3e, 0)
	cases = append(cases, flowProgram{name: "returnRollback", code: []byte{0x5f, 0x60, 1, 0x55,
		0x5f, 0x5f, 0xa0, 0x60, 1, 0x5f, 0x5f, 0x3e}, gas: 12000, slots: []byte{1}})

	// Four adjacent synthetic addresses hold short code, balance only,
	// no account and a nonzero nonce with empty code respectively.
	read := func(name string, gas uint64, warm bool, code ...byte) {
		cases = append(cases, flowProgram{name: name, code: code, gas: gas, accounts: true, warmPeer: warm})
	}
	read("externalReads", 3000, false, 0x61, 0x10, 0x31, 0x31, 0x61, 0x10, 0x31, 0x3b, 0x61, 0x10, 0x31, 0x3f, 0)
	read("afterTransfer", 1000, false, 0x30, 0x31, 0x33, 0x31, 0x41, 0x31, 0x30, 0x3b, 0x30, 0x3f, 0)
	read("addressAlias", 3000, false, 0x60, 1, 0x60, 160, 0x1b, 0x61, 0x10, 0x31, 0x01, 0x31, 0x61, 0x10, 0x31, 0x31, 0)
	read("peerExact", 2603, false, 0x61, 0x10, 0x31, 0x31, 0)
	read("peerShort", 2602, false, 0x61, 0x10, 0x31, 0x31, 0)
	read("peerConstantShort", 102, false, 0x61, 0x10, 0x31, 0x31, 0)
	read("peerPrepared", 103, true, 0x61, 0x10, 0x31, 0x3b, 0)
	read("peerMissing", 3000, false, 0x61, 0x10, 0x33, 0x31, 0x61, 0x10, 0x33, 0x3b, 0x61, 0x10, 0x33, 0x3f, 0)
	read("emptyCodes", 6000, false, 0x61, 0x10, 0x32, 0x3b, 0x61, 0x10, 0x32, 0x3f, 0x61, 0x10, 0x34, 0x3f, 0)
	read("peerCopy", 3000, false, 0x60, 5, 0x60, 1, 0x60, 30, 0x61, 0x10, 0x31, 0x3c,
		0x61, 0x10, 0x31, 0x31, 0x60, 5, 0x60, 30, 0xf3)
	read("copyPrepared", 121, true, 0x60, 3, 0x5f, 0x5f, 0x61, 0x10, 0x31, 0x3c, 0x60, 3, 0x5f, 0xf3)
	read("copyAfterRead", 2724, false, 0x61, 0x10, 0x31, 0x31, 0x60, 3, 0x5f, 0x5f,
		0x61, 0x10, 0x31, 0x3c, 0x60, 3, 0x5f, 0xf3)
	read("copyRollback", 3000, false, 0x60, 3, 0x5f, 0x5f, 0x61, 0x10, 0x31, 0x3c, 0x60, 3, 0x5f, 0xfd)
	read("copyWideCodeOffset", 3000, false, 0x60, 99, 0x5f, 0x53, 0x60, 2, 0x5f, 0x19, 0x5f, 0x61, 0x10, 0x31, 0x3c, 0x60, 2, 0x5f, 0xf3)
	read("copyEmptyCode", 3000, false, 0x60, 99, 0x5f, 0x53, 0x60, 1, 0x5f, 0x5f, 0x61, 0x10, 0x32, 0x3c, 0x60, 1, 0x5f, 0xf3)
	read("copyZeroWidth", 3000, false, 0x5f, 0x5f, 0x5f, 0x19, 0x61, 0x10, 0x31, 0x3c, 0)
	read("copyOverflow", 3000, false, 0x60, 1, 0x5f, 0x5f, 0x19, 0x61, 0x10, 0x31, 0x3c, 0)
	read("copyColdShort", 2615, false, 0x60, 1, 0x5f, 0x5f, 0x61, 0x10, 0x31, 0x3c, 0)
	read("peerRollback", 6000, false, 0x61, 0x10, 0x31, 0x31, 0x5f, 0x5f, 0xa0, 0x5f, 0x5f, 0xfd)
	read("peerPreparedRollback", 5000, true, 0x61, 0x10, 0x32, 0x3b, 0x61, 0x10, 0x31, 0x31, 0xfe)
	// EXP consumes the top base and the next exponent. Exact budgets
	// distinguish zero-width, one-byte and two-byte charges.
	add("powerZero", 14, 0x5f, 0x5f, 0x0a, 0)
	add("powerBaseZero", 65, 0x60, 9, 0x5f, 0x0a, 0)
	add("powerOrder", 66, 0x60, 3, 0x60, 7, 0x0a, 0)
	add("powerByte", 66, 0x60, 255, 0x60, 2, 0x0a, 0)
	add("powerWord", 116, 0x61, 1, 0, 0x60, 2, 0x0a, 0)
	add("powerByteShort", 115, 0x61, 1, 0, 0x60, 2, 0x0a, 0)
	add("powerFull", 1618, 0x5f, 0x19, 0x60, 1, 0x0a, 0)
	add("powerUnderflow", 500, 0x60, 1, 0x0a, 0)
	add("powerRollback", 30000, 0x60, 3, 0x60, 7, 0x0a, 0x5f, 0x55, 0x5f, 0x5f, 0xfd)

	// Capture the node's actual digest observations. The comparator
	// checks memory, tariff and result routing without a second hash.
	add("digestEmpty", 34, 0x5f, 0x5f, 0x20, 0)
	add("digestEmptyOffset", 37, 0x5f, 0x5f, 0x19, 0x20, 0)
	add("digestBytes", 100, 0x62, 0x61, 0x70, 0x32, 0x5f, 0x52, 0x60, 3, 0x60, 29, 0x20, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3)
	add("digestTwoWords", 53, 0x60, 33, 0x5f, 0x20, 0)
	add("digestShort", 52, 0x60, 33, 0x5f, 0x20, 0)
	add("digestOverflow", 100, 0x60, 1, 0x5f, 0x19, 0x20, 0)
	add("digestRepeat", 300, 0x60, 52, 0x5f, 0x53, 0x60, 1, 0x5f, 0x20, 0x60, 1, 0x5f, 0x20, 0x14, 0)
	add("digestReset", 300, 0x60, 52, 0x5f, 0x53, 0x60, 1, 0x5f, 0x20, 0x60, 19, 0x5f, 0x53, 0x60, 1, 0x5f, 0x20, 0)
	add("digestRollback", 30000, 0x5f, 0x5f, 0x20, 0x5f, 0x55, 0x5f, 0x5f, 0xa0, 0x5f, 0x5f, 0xfd)
	add("digestFault", 3000, 0x5f, 0x5f, 0x20, 0x5f, 0x5f, 0xa1, 0xfe)

	// Exercise the host's actual cancellation entry point at deterministic
	// dispatch boundaries without a concurrent goroutine or timing race.
	cancel := func(name string, at int, gas uint64, code ...byte) {
		cases = append(cases, flowProgram{name: name, code: code, gas: gas, cancelEvent: at})
	}
	cancel("cancelLoop", 7, 100, 0x5b, 0x5f, 0x56)
	cancel("cancelValidJump", 2, 11, 0x60, 4, 0x56, 0xfe, 0x5b, 0xfe)
	cancel("cancelBeforeTarget", 2, 63, 0x60, 42, 0x56)
	cancel("cancelZeroCondition", 3, 57, 0x5f, 0x60, 4, 0x57, 0xfe)
	cancel("cancelTaken", 1, 58, 0x60, 1, 0x60, 9, 0x57, 0xfe)
	cancel("cancelUnderflow", 1, 100, 0x5b, 0x56)
	cancel("cancelUnpaid", 1, 9, 0x5f, 0x56)
	cancel("cancelStraight", 2, 40, 0x60, 7, 0x60, 3, 0x01, 0)
	cancel("cancelReturned", 3, 100, 0x60, 42, 0x5f, 0x53, 0x60, 1, 0x5f, 0xf3)
	cancel("cancelReverted", 1, 100, 0x5f, 0x5f, 0xfd)
	for _, test := range []struct {
		name   string
		suffix []byte
	}{
		{"cancelPreserve", []byte{0x60, 42, 0x56}},
		{"cancelDiscard", []byte{0x5f, 0x5f, 0xfd}},
	} {
		code := append([]byte{0x5f, 0x60, 1, 0x55, 0x5f, 0x5f, 0xa0}, test.suffix...)
		cases = append(cases, flowProgram{name: test.name, code: code, gas: 12000, slots: []byte{1}, cancelEvent: 4})
	}

	// Precommitted code is never a same-transaction creation. Check
	// both the access surcharge and the zero/nonzero transfer rule.
	read("releasePeer", 7603, false, 0x61, 0x10, 0x31, 0xff, 0xfe)
	read("releasePrewarmed", 5003, true, 0x61, 0x10, 0x31, 0xff)
	read("releaseBalance", 7603, false, 0x61, 0x10, 0x32, 0xff)
	read("releaseNonce", 7603, false, 0x61, 0x10, 0x34, 0xff)
	read("releaseNew", 32603, false, 0x61, 0x10, 0x33, 0xff)
	read("releaseNewWarm", 32608, false, 0x61, 0x10, 0x33, 0x80, 0x31, 0x50, 0xff)
	read("releaseNewShort", 32602, false, 0x61, 0x10, 0x33, 0xff)
	read("releaseColdShort", 7602, false, 0x61, 0x10, 0x31, 0xff)
	read("releaseBaseShort", 5002, false, 0x61, 0x10, 0x31, 0xff)
	read("releaseSelf", 5002, false, 0x30, 0xff)
	read("releaseSender", 5002, false, 0x33, 0xff)
	read("releaseMiner", 5002, false, 0x41, 0xff)
	read("releaseEmptyStack", 40000, false, 0xff)
	read("releaseAlias", 8000, false, 0x60, 1, 0x60, 160, 0x1b, 0x61, 0x10, 0x31, 0x01, 0xff)
	cases = append(cases,
		flowProgram{name: "releaseZero", code: []byte{0x61, 0x10, 0x33, 0xff}, gas: 7603, accounts: true, zero: true},
		flowProgram{name: "releaseZeroPolicy", code: []byte{0x61, 0x10, 0x31, 0xff}, gas: 7603, accounts: true, zero: true, policy: true},
		flowProgram{name: "releaseUnpaidPolicy", code: []byte{0x61, 0x10, 0x31, 0xff}, gas: 7602, accounts: true, policy: true},
	)
	for _, test := range []struct {
		name   string
		policy bool
		gas    uint64
	}{
		{"releaseStore", false, 20000},
		{"releasePolicy", true, 20000},
		{"releaseNoGas", false, 11000},
	} {
		cases = append(cases, flowProgram{name: test.name, gas: test.gas, accounts: true,
			policy: test.policy, slots: []byte{1, 2}, code: []byte{
				0x5f, 0x60, 1, 0x55, 0x5f, 0x5f, 0xa0, 0x61, 0x10, 0x31, 0xff,
			}})
	}
	return append(cases, flowCalls()...)
}

// Calls are ordinary bytecode, with a code address that differs from
// the caller. No child retains writes. The caller stores the success
// flag and return buffer length at offsets zero and one before exit.
func flowCalls() []flowProgram {
	var rows []flowProgram
	echo := []byte{0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xf3}
	revert := []byte{0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xfd}
	value := []byte{0x34, 0x5f, 0x53, 0x60, 1, 0x5f, 0xf3}
	header := []byte{0x63, 0xaa, 0xbb, 0xcc, 0xdd, 0x5f, 0x52}
	stop := []byte{0x3d, 0x60, 1, 0x53, 0x5f, 0x53, 0x60, 32, 0x5f, 0xf3}
	copyAll := []byte{0x3d, 0x80, 0x60, 1, 0x53, 0x5f, 0x60, 16, 0x3e, 0x5f, 0x53, 0x60, 32, 0x5f, 0xf3}
	copyPast := []byte{0x60, 4, 0x5f, 0x60, 16, 0x3e, 0}
	args := func(op, to, val, offset, size byte, ask uint16) []byte {
		code := []byte{0x60, size, 0x60, offset, 0x60, 3, 0x60, 28}
		if op == 0xf1 || op == 0xf2 {
			code = append(code, 0x60, val)
		}
		return append(code, 0x61, 0x10, to, 0x61, byte(ask>>8), byte(ask), op)
	}
	add := func(name string, gas uint64, child []byte, parts ...[]byte) *flowProgram {
		test := flowProgram{name: name, gas: gas, accounts: true, peerCode: child}
		for _, part := range parts {
			test.code = append(test.code, part...)
		}
		rows = append(rows, test)
		return &rows[len(rows)-1]
	}
	for _, item := range []struct {
		name string
		op   byte
	}{
		{"call", 0xf1}, {"callCode", 0xf2}, {"delegate", 0xf4}, {"static", 0xfa},
	} {
		first := args(item.op, 0x31, 0, 4, 2, 2000)
		add(item.name+"Return", 18000, echo, header, first, copyAll)
		add(item.name+"Revert", 18000, revert, header, first, copyAll)
		add(item.name+"Exception", 18000, []byte{0xfe}, header, first, stop)
		add(item.name+"Value", 18000, value, header, first, stop).warmPeer = true
	}
	call := args(0xf1, 0x31, 0, 4, 2, 2000)
	transferring := args(0xf1, 0x31, 7, 4, 2, 2000)
	refused := args(0xf1, 0x31, 121, 4, 2, 2000)
	add("stipendRevert", 30000, revert, header, transferring, copyAll)
	add("stipendFailure", 30000, []byte{0xfe}, header, transferring, stop)
	add("callCodeStipend", 30000, value, header, args(0xf2, 0x31, 9, 4, 2, 0), copyAll)
	add("rejectTransfer", 30000, echo, header, refused, stop)
	add("rejectCallCode", 30000, echo, header, args(0xf2, 0x31, 121, 4, 2, 2000), stop)
	add("rejectPolicy", 30000, echo, header, transferring, stop).policy = true
	add("noAccount", 18000, echo, header, args(0xf1, 0x33, 0, 4, 2, 2000), stop)
	add("noCode", 18000, echo, header, args(0xf1, 0x32, 0, 4, 2, 2000), stop)
	add("noChildGas", 18000, echo, header, args(0xf1, 0x31, 0, 4, 2, 0), stop)
	add("clippedGrant", 18000, echo, header, args(0xfa, 0x31, 0, 4, 2, 65535), stop)
	add("sameAddressTwice", 18000, echo, header, call, []byte{0x50}, call, copyAll)
	add("discardReturn", 40000, echo, header, call, []byte{0x50}, refused, stop)
	add("directOutput", 18000, echo, header, args(0xfa, 0x31, 0, 28, 4, 2000), stop)
	add("zeroOutput", 18000, echo, header, args(0xfa, 0x31, 0, 4, 0, 2000), copyAll)
	add("extendedOutput", 18000, echo, header, args(0xf1, 0x31, 0, 65, 3, 2000), []byte{0x60, 3, 0x60, 65, 0xf3})
	add("parentBounds", 18000, echo, header, call, copyPast)
	add("parentRevert", 18000, echo, header, call, []byte{0x60, 2, 0x60, 4, 0xfd})
	add("parentFault", 18000, revert, header, call, []byte{0xfe})
	add("callAfterSignal", 18000, echo, header, call, stop).cancelEvent = 1
	add("callUnderflow", 18000, echo, []byte{0x5f, 0xf1})
	add("coldUnpaid", 1200, echo, header, call)
	add("constantUnpaid", 99, echo, header, call)
	add("callRegionOverflow", 18000, echo, []byte{0x60, 1, 0x5f, 0x19, 0x5f, 0x5f, 0x61, 0x10, 0x31, 0x61, 7, 208, 0xfa})
	for _, suffix := range []struct {
		name string
		end  byte
	}{
		{"callerRetained", 0x00}, {"callerDiscarded", 0xfd},
	} {
		x := add(suffix.name, 25000, revert, []byte{0x5f, 0x60, 1, 0x55, 0x5f, 0x5f, 0xa0}, header,
			call, []byte{0x5f, 0x5f, suffix.end})
		x.slots = []byte{1}
	}
	return rows
}

type flowContact struct {
	request string
	gas     uint64
	events  []string
}

func flowList(items []string) string { return "[" + strings.Join(items, ",") + "]" }
func flowBytes(bs []byte) string {
	var items []string
	for _, b := range bs {
		items = append(items, fmt.Sprint(b))
	}
	return flowList(items)
}

// Callbacks observe execution and issue Cancel only for scheduled
// cases. A deferred fault after CaptureState is not a second dispatch.
type flowTrace struct {
	t                               *testing.T
	env                             *vm.EVM
	gas, limit, left, rest, counter uint64
	events                          []string
	cancelEvent                     int
	requests                        []string
	digestPending                   bool
	digestStart, digestSize         uint64
	contacts                        []string
	active                          *flowContact
	release                         *common.Address
	releaseOpen                     bool
	targetBalance                   uint64
	last                            vm.OpCode
	why                             string
	out                             []byte
}

func (x *flowTrace) CaptureTxStart(limit uint64) { x.limit = limit }
func (x *flowTrace) CaptureTxEnd(rest uint64)    { x.rest = rest }
func (x *flowTrace) CaptureStart(env *vm.EVM, from, to common.Address, create bool, input []byte, gas uint64, value *big.Int) {
	if create || x.env != nil {
		x.t.Fatal("unexpected top frame")
	}
	x.env = env
	x.gas = gas
}
func (x *flowTrace) CaptureEnter(op vm.OpCode, from, to common.Address, input []byte, gas uint64, value *big.Int) {
	if op != vm.SELFDESTRUCT {
		kind, ok := map[vm.OpCode]string{
			vm.CALL: "call", vm.CALLCODE: "callCode", vm.DELEGATECALL: "delegate", vm.STATICCALL: "static",
		}[op]
		if !ok || x.last != op || x.active != nil || (value == nil) != (op == vm.STATICCALL) || !x.env.StateDB.AddressInAccessList(to) {
			x.t.Fatal("unexpected call entry")
		}
		if value == nil {
			value = new(big.Int)
		}
		// Capture now. The caller may overwrite the input memory on return.
		request := fmt.Sprintf(".%s,%s,%s,%d,%s,%s", kind, from.Big(), to.Big(), gas, value, flowBytes(input))
		x.active = &flowContact{request: request, gas: gas}
		return
	}
	if op != vm.SELFDESTRUCT || x.last != op || x.release != nil || len(input) != 0 || gas != 0 ||
		from != (common.Address{0x16}) || value == nil || !value.IsUint64() || value.Uint64() != x.targetBalance {
		x.t.Fatal("unexpected release callback")
	}
	x.release, x.releaseOpen = &to, true
}
func (x *flowTrace) CaptureExit(out []byte, used uint64, err error) {
	if call := x.active; call != nil {
		if used > call.gas {
			x.t.Fatal("child overcharged")
		}
		status := "success"
		if errors.Is(err, vm.ErrExecutionReverted) {
			status = "revert"
		} else if err != nil {
			status = "exception"
		}
		x.contacts = append(x.contacts, fmt.Sprintf("⟨⟨%s,⟨.%s,%d,%s⟩⟩,%s⟩", call.request, status, call.gas-used, flowBytes(out), flowList(call.events)))
		x.active = nil
		return
	}
	if !x.releaseOpen || len(out) != 0 || used != 0 || err != nil {
		x.t.Fatal("unexpected release exit")
	}
	x.releaseOpen = false
}
func (x *flowTrace) CaptureFault(uint64, vm.OpCode, uint64, uint64, *vm.ScopeContext, int, error) {}
func (x *flowTrace) CaptureState(pc uint64, op vm.OpCode, gas, cost uint64, scope *vm.ScopeContext, rData []byte, depth int, err error) {
	stack := scope.Stack.Data()
	top := new(big.Int)
	if len(stack) > 0 {
		top = stack[len(stack)-1].ToBig()
	}
	row := fmt.Sprintf("⟨%d,%d,%d,%d,%s⟩", pc, byte(op), gas, len(stack), top)
	if depth == 2 && x.active != nil {
		x.active.events = append(x.active.events, row)
		return
	}
	if depth != 1 || x.active != nil {
		x.t.Fatal("wrong depth")
	}
	event := len(x.events) + 1
	if x.env.Cancelled() != (x.cancelEvent != 0 && event > x.cancelEvent) {
		x.t.Fatal("unexpected cancellation state")
	}
	if event == x.cancelEvent {
		if err != nil {
			x.t.Fatal("cannot issue cancellation after a deferred failure")
		}
		x.env.Cancel()
		if !x.env.Cancelled() {
			x.t.Fatal("cancellation was not visible")
		}
	}
	// CaptureState precedes memory expansion. The next event sees the
	// resized bytes read by the operation and the word it just returned.
	if x.digestPending {
		if len(stack) == 0 {
			x.t.Fatal("missing digest result")
		}
		var input []byte
		if x.digestSize != 0 {
			mem := scope.Memory.Data()
			if x.digestStart > uint64(len(mem)) || x.digestSize > uint64(len(mem))-x.digestStart {
				x.t.Fatal("missing digest input")
			}
			input = mem[x.digestStart : x.digestStart+x.digestSize]
		}
		x.requests = append(x.requests, fmt.Sprintf("(%s,%s)", flowBytes(input), top))
		x.digestPending = false
	}
	if op == vm.KECCAK256 && err == nil {
		x.digestStart = stack[len(stack)-1].Uint64()
		x.digestSize = stack[len(stack)-2].Uint64()
		x.digestPending = true
	}
	x.events = append(x.events, row)
	x.last = op
}
func (x *flowTrace) CaptureEnd(output []byte, gasUsed uint64, err error) {
	if x.active != nil || x.releaseOpen || x.digestPending || x.gas < gasUsed || x.env == nil || x.why != "" {
		x.t.Fatal("bad frame accounting")
	}
	x.left = x.gas - gasUsed
	x.out = append([]byte{}, output...)
	x.counter = x.env.StateDB.GetRefund()
	var under *vm.ErrStackUnderflow
	var over *vm.ErrStackOverflow
	var unknown *vm.ErrInvalidOpCode
	switch {
	case err == nil && x.last == vm.SELFDESTRUCT && x.release != nil:
		x.why = fmt.Sprintf("released %s", x.release.Big())
	case errors.Is(err, vm.ErrPolicyValue) && x.release == nil:
		x.why = "policy"
	case err == nil && x.last == vm.RETURN:
		x.why = "returned"
	case err == nil && x.env.Cancelled() && (x.last == vm.JUMP || x.last == vm.JUMPI):
		x.why = "stop"
	case err == nil && x.last == vm.STOP:
		x.why = "stop"
	case errors.Is(err, vm.ErrExecutionReverted):
		x.why = "reverted"
	case errors.Is(err, vm.ErrReturnDataOutOfBounds):
		x.why = "returnBounds"
	case errors.Is(err, vm.ErrInvalidJump):
		x.why = "badJump"
	case errors.Is(err, vm.ErrOutOfGas):
		x.why = "noGas"
	case errors.Is(err, vm.ErrGasUintOverflow):
		x.why = "gasOverflow"
	case errors.As(err, &under):
		x.why = "underflow"
	case errors.As(err, &over):
		x.why = "overflow"
	case errors.As(err, &unknown):
		x.why = "invalid"
	default:
		x.t.Fatalf("unexpected exit at %s: %v", x.last, err)
	}
}
func flowRecord(t *testing.T, p flowProgram) (string, int) {
	t.Helper()
	// Synthetic already-admitted public message. The envelope supplies
	// transaction metadata to applyTransaction only. No signing or key use.
	g := ghost.TestNetGenesis()
	sender, target, miner := common.Address{0x15}, common.Address{0x16}, common.Address{0x17}
	peer := common.Address{18: 0x10, 19: 0x31}
	empty := common.Address{18: 0x10, 19: 0x32}
	nonce := common.Address{18: 0x10, 19: 0x34}
	var access types.AccessList
	if p.warmPeer {
		access = append(access, types.AccessTuple{Address: peer})
	}
	if len(p.warm) > 0 {
		a := types.AccessTuple{Address: target}
		for _, k := range p.warm {
			a.StorageKeys = append(a.StorageKeys, common.Hash{31: k})
		}
		access = append(access, a)
	}
	msg := &Message{
		From: sender, To: &target, Value: big.NewInt(101), GasPrice: big.NewInt(11), GasFeeCap: big.NewInt(20),
		GasTipCap: big.NewInt(4), Data: p.data, AccessList: access, ExtraIntrinsicGas: 62744,
	}
	initialBalance := uint64(19)
	if p.zero {
		msg.Value = new(big.Int)
		initialBalance = 0
	}
	intrinsic, err := msg.intrinsicGas(false, true, true, true)
	if err != nil {
		t.Fatal(err)
	}
	msg.GasLimit = intrinsic + p.gas
	tx := types.NewTx(&types.GhostAccountTx{
		ChainID: g.Config.GetChainID(), To: &target, Value: msg.Value, Gas: msg.GasLimit, GasTipCap: msg.GasTipCap,
		GasFeeCap: msg.GasFeeCap, Data: p.data, AccessList: access,
	})
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	backend := state.NewDatabase(db)
	open := func(root common.Hash) *state.StateDB {
		s, err := state.New(root, backend, nil)
		if err != nil {
			t.Fatal(err)
		}
		return s
	}
	st := open(types.EmptyRootHash)
	st.SetBalance(sender, uint256.NewInt(4_000_101))
	st.SetBalance(target, uint256.NewInt(initialBalance))
	st.SetBalance(miner, uint256.NewInt(29))
	st.SetCode(target, p.code)
	peerCode := p.peerCode
	if peerCode == nil {
		peerCode = []byte{0x60, 0xab, 0x00}
	}
	if p.accounts {
		st.SetBalance(peer, uint256.NewInt(77))
		st.SetCode(peer, peerCode)
		st.SetBalance(empty, uint256.NewInt(7))
		st.SetNonce(nonce, 1)
		if p.policy {
			ghost.RegisterPolicy(st, peer, 1, st.GetCodeHash(peer))
		}
	}
	var initial []string
	for _, k := range p.slots {
		st.SetState(target, common.Hash{31: k}, common.Hash{31: 9})
		initial = append(initial, fmt.Sprintf("(%d,9)", k))
	}
	root, err := st.Commit(0, true)
	if err != nil {
		t.Fatal(err)
	}
	st = open(root)
	labels := "none"
	if p.accounts {
		// All identifiers are supplied directly by the ordinary state
		// reader. No code identity is derived inside the Lean model.
		if ghost.IsRegisteredPolicy(st, peer) != p.policy || !bytes.Equal(st.GetCode(peer), peerCode) {
			t.Fatal("policy fixture")
		}
		labels = fmt.Sprintf("some ⟨%t,%t,%t,%s,%s,%s⟩", p.warmPeer, p.zero, p.policy, st.GetCodeHash(target).Big(),
			st.GetCodeHash(peer).Big(), st.GetCodeHash(empty).Big())
	}
	// Start with a previous transaction's log and a nonzero global index.
	old, next, block := common.Hash{31: 201}, common.Hash{31: 202}, common.Hash{31: 73}
	if tx.Hash() == old || tx.Hash() == next {
		t.Fatal("expected three distinct transaction labels")
	}
	st.SetTxContext(old, 0)
	st.AddLog(&types.Log{Address: miner, Data: []byte{19}})
	st.Finalise(false)
	st.SetTxContext(tx.Hash(), 1)
	before := uint64(17000)
	pool := new(GasPool).AddGas(800000)
	header := &types.Header{Number: big.NewInt(257), ParentHash: flowHeaderValue(256), Difficulty: big.NewInt(37), BaseFee: big.NewInt(7), GasLimit: 817000, Time: g.Timestamp + 30}
	ctx := NewEVMBlockContext(header, flowChain{}, &miner)
	tr := &flowTrace{t: t, cancelEvent: p.cancelEvent, targetBalance: initialBalance + msg.Value.Uint64()}
	evm := vm.NewEVM(ctx, NewEVMTxContext(msg), st, g.Config, vm.Config{Tracer: tr})
	receipt, err := applyTransaction(msg, g.Config, pool, st, header.Number, block, tx, &before, evm)
	if err != nil {
		t.Fatalf("%s: %v", p.name, err)
	}
	if evm.Cancelled() != (p.cancelEvent > 0) {
		t.Fatalf("unreached or unexpected cancellation for %s", p.name)
	}
	if tr.gas != p.gas || tr.limit != msg.GasLimit || len(tr.events) == 0 || tr.why == "" ||
		receipt.Type != tx.Type() || receipt.CumulativeGasUsed != before || receipt.TransactionIndex != 1 {
		t.Fatalf("unexpected frame or receipt for %s", p.name)
	}
	var logs []string
	for _, l := range receipt.Logs {
		// Use opaque transaction label 1 only after checking the actual hash.
		if l.TxHash != tx.Hash() || l.Removed {
			t.Fatalf("wrong transaction or removed log for %s", p.name)
		}
		var topics []string
		for _, topic := range l.Topics {
			topics = append(topics, topic.Big().String())
		}
		logs = append(logs, fmt.Sprintf("⟨%s,⟨%s,%s⟩,%d,1,%d,%s,%d⟩", l.Address.Big(),
			flowList(topics), flowBytes(l.Data), l.BlockNumber, l.TxIndex, l.BlockHash.Big(), l.Index))
	}
	earlier := st.GetLogs(old, 257, block)
	if len(earlier) != 1 || earlier[0].Index != 0 || earlier[0].TxHash != old || earlier[0].TxIndex != 0 ||
		earlier[0].Address != miner || len(earlier[0].Data) != 1 || earlier[0].Data[0] != 19 {
		t.Fatalf("earlier log changed for %s", p.name)
	}
	st.SetTxContext(next, 2)
	probe := &types.Log{Address: sender}
	st.AddLog(probe)
	if probe.Index != uint(1+len(receipt.Logs)) {
		t.Fatalf("unexpected next log index for %s", p.name)
	}
	var warm []string
	for k := byte(0x31); k <= 0x34; k++ {
		warm = append(warm, fmt.Sprint(st.AddressInAccessList(common.Address{18: 0x10, 19: k})))
	}
	after, err := st.Commit(header.Number.Uint64(), true)
	if err != nil {
		t.Fatal(err)
	}
	read := open(after)
	if read.GetNonce(sender) != 1 {
		t.Fatal("sender nonce")
	}
	var slots []string
	for k := byte(0); k < 7; k++ {
		slots = append(slots, read.GetState(target, common.Hash{31: k}).Big().String())
	}
	balances := []string{read.GetBalance(sender).ToBig().String(), read.GetBalance(target).ToBig().String(), read.GetBalance(miner).ToBig().String()}
	if !bytes.Equal(read.GetCode(target), p.code) || read.GetNonce(target) != 0 || !read.Exist(target) {
		t.Fatalf("pre-existing target changed for %s", p.name)
	}
	if p.accounts {
		for k := byte(0x31); k <= 0x34; k++ {
			balances = append(balances, read.GetBalance(common.Address{18: 0x10, 19: k}).ToBig().String())
		}
		missing := common.Address{18: 0x10, 19: 0x33}
		if read.Exist(missing) != (tr.release != nil && *tr.release == missing && !p.zero) {
			t.Fatalf("unfunded or missing beneficiary for %s", p.name)
		}
	}
	if err := read.Error(); err != nil {
		t.Fatal(err)
	}
	result := fmt.Sprintf("⟨.%s,%d,%d,%s,%t,%d,%d,%d,%d,%s,%s,%s,%s,%s⟩", tr.why, tr.left, tr.counter,
		flowBytes(tr.out), receipt.Status == types.ReceiptStatusSuccessful, receipt.GasUsed,
		receipt.CumulativeGasUsed, tr.rest, pool.Gas(), flowList(balances), flowList(slots), flowList(logs), flowList(warm), flowList(tr.requests))
	if p.accounts {
		labels = strings.TrimSuffix(labels, "⟩") + "," + flowBytes(peerCode) + "," + flowList(tr.contacts) + "⟩"
	} else if len(tr.contacts) != 0 {
		t.Fatal("contact without a fixture account")
	}
	trigger := "none"
	if p.cancelEvent > 0 {
		trigger = fmt.Sprintf("some %d", p.cancelEvent-1)
	}
	return fmt.Sprintf("  ⟨%q,%s,%s,%s,%s,%d,%d,\n    %s,\n    %s,%s,%s⟩", p.name, flowBytes(p.code),
		flowBytes(p.data), flowList(initial), flowBytes(p.warm), p.gas, intrinsic, flowList(tr.events), result, labels, trigger), len(tr.events)
}

// These additional samples isolate return copying when a child supplied
// bytes. They are separate from the full transaction observations.
func flowCopies(t *testing.T) []string {
	t.Helper()
	g := ghost.TestNetGenesis()
	sender, target, miner := common.Address{0x15}, common.Address{0x16}, common.Address{0x17}
	child := common.Address{18: 0x10, 19: 0x21}
	header := &types.Header{Number: big.NewInt(257), ParentHash: flowHeaderValue(256), Difficulty: big.NewInt(37), BaseFee: big.NewInt(7), GasLimit: 817000, Time: g.Timestamp + 30}
	ctx := NewEVMBlockContext(header, flowChain{}, &miner)
	tx := vm.TxContext{Origin: sender, GasPrice: big.NewInt(11)}
	db := rawdb.NewMemoryDatabase()
	defer db.Close()
	backend := state.NewDatabase(db)
	buf := []byte{7, 11, 13, 17, 19}
	fill := []byte{20, 21, 22, 23, 24, 25, 26, 27}
	var rows []string
	for _, halt := range []vm.OpCode{vm.RETURN, vm.REVERT} {
		inner := append([]byte{0x64}, buf...)
		inner = append(inner, 0x5f, 0x52, 0x60, 5, 0x60, 27, byte(halt))
		for _, sample := range []struct{ dst, src, count byte }{
			{24, 0, 5}, {26, 1, 3}, {30, 3, 2}, {32, 5, 0}, {24, 6, 0}, {24, 4, 2},
		} {
			st, err := state.New(types.EmptyRootHash, backend, nil)
			if err != nil {
				t.Fatal(err)
			}
			// A nonzero sentinel occupies memory[24:32]. CALL has no output
			// region. Store its success flag at byte 23 and copy explicitly.
			outer := append([]byte{0x67}, fill...)
			outer = append(outer, 0x5f, 0x52, 0x5f, 0x5f, 0x5f, 0x5f, 0x5f,
				0x61, 0x10, 0x21, 0x61, 0x20, 0, 0xf1, 0x60, 23, 0x53,
				0x60, sample.count, 0x60, sample.src, 0x60, sample.dst, 0x3e, 0x60, 32, 0x5f, 0xf3)
			st.SetCode(target, outer)
			st.SetCode(child, inner)
			st.Prepare(true, true, sender, miner, &target, nil, nil)
			evm := vm.NewEVM(ctx, tx, st, g.Config, vm.Config{})
			out, left, err := evm.Call(vm.AccountRef(sender), target, nil, 100000, new(uint256.Int))
			before := append(make([]byte, 24), fill...)
			if halt == vm.RETURN {
				before[23] = 1
			}
			after := "none"
			if err == nil {
				if len(out) != len(before) || out[23] != before[23] {
					t.Fatalf("unexpected child status or output for %v %v", halt, sample)
				}
				after = "some " + flowBytes(out)
			} else if !errors.Is(err, vm.ErrReturnDataOutOfBounds) || left != 0 || len(out) != 0 {
				t.Fatalf("unexpected copy result for %v %v, left %d, error %v", halt, sample, left, err)
			}
			rows = append(rows, fmt.Sprintf("  ⟨%t,%s,%s,%d,%d,%d,%s⟩", halt == vm.REVERT,
				flowBytes(buf), flowBytes(before), sample.dst, sample.src, sample.count, after))
		}
	}
	return rows
}

func TestVMFlowProjection(t *testing.T) {
	var rows []string
	n := 0
	for _, p := range flowPrograms() {
		row, events := flowRecord(t, p)
		rows = append(rows, row)
		n += events
	}
	copies := flowCopies(t)
	src := "-- Generated by the pinned core processor and VM.\nimport FlowTrials\n\nnamespace Ghost.VMFlow\n\n"
	// Keep per-declaration elaboration and reductions bounded. Every
	// group contributes to the same checked list in encounter order.
	groups := []struct {
		name string
		size int
	}{
		{"Words", 40},
		{"State", 29},
		{"Logs", 20},
		{"Accounts", 20},
		{"Dynamic", 19},
		{"Cancellation", 12},
		{"Releases", 20},
		{"ValueCalls", 8},
		{"ContextCalls", 8},
		{"Payments", 8},
		{"ReturnData", 8},
		{"CallerExits", 9},
	}
	var names []string
	pos := 0
	for _, g := range groups {
		if pos+g.size > len(rows) {
			t.Fatal("missing observations")
		}
		name := "observed" + g.name
		names = append(names, name)
		src += "def " + name + " : List Trial := [\n" + strings.Join(rows[pos:pos+g.size], ",\n") + "\n]\n\n"
		pos += g.size
	}
	if pos != len(rows) {
		t.Fatal("ungrouped observations")
	}
	src += "def observed : List Trial :=\n  " + strings.Join(names, " ++\n  ") + "\n\n"
	src += "def observedCopies : List CopySample := [\n" + strings.Join(copies, ",\n") + "\n]\n\nend Ghost.VMFlow\n"
	if err := os.WriteFile(os.Getenv("GHOST_VM_FLOW"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d real frames, %d parent VM dispatches, %d committed slot reads, %d nested copy outcomes", len(rows), n, len(rows)*7, len(copies))
}
