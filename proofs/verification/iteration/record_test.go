package core

import (
	"fmt"
	"math/big"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/params/types/goethereum"
)

type iterationError int

func (i iterationError) Error() string { return fmt.Sprintf("iteration result %d", i) }

type iterationBodies struct {
	Validator
	errs  []error
	calls int
	last  *types.Block
}

func (v *iterationBodies) ValidateBody(block *types.Block) error {
	v.calls++
	v.last = block
	return v.errs[block.NumberU64()-1]
}

func iterBlocks(counts []int) types.Blocks {
	blocks := make(types.Blocks, len(counts))
	for i, size := range counts {
		h := &types.Header{Number: big.NewInt(int64(i + 1)), Difficulty: big.NewInt(1), Time: uint64((i + 1) * 100)}
		if i > 0 {
			h.ParentHash = blocks[i-1].Hash()
		}
		txs := make([]*types.Transaction, size)
		for j := range txs {
			txs[j] = types.NewTx(&types.GhostAccountTx{Nonce: uint64(i*100 + j)})
		}
		blocks[i] = types.NewBlockWithHeader(h).WithBody(txs, nil)
	}
	return blocks
}

func iterErrors(n, mask, base int) []error {
	errors := make([]error, n)
	for i := range errors {
		if mask&(1<<i) != 0 {
			errors[i] = iterationError(base + i)
		}
	}
	return errors
}

func iterLabel(err error) string {
	if err == nil {
		return "none"
	}
	return fmt.Sprintf("some %d", err.(iterationError))
}

func iterList[T any](xs []T, label func(T) string) string {
	items := make([]string, len(xs))
	for i, x := range xs {
		items[i] = label(x)
	}
	return "[" + strings.Join(items, ", ") + "]"
}

func headerIndex(h *types.Header) int {
	if h == nil {
		return -1
	}
	return int(h.Number.Uint64()) - 1
}

// Compare with a direct random-access list oracle. Each actual operation
// also checks header identity, result consumption and body calls.
func runIteration(t *testing.T, blocks types.Blocks, hm, bm int, ops string, record bool) string {
	t.Helper()
	n := len(blocks)
	headers := iterErrors(n, hm, 100)
	body := &iterationBodies{errs: iterErrors(n, bm, 200)}
	results := make(chan error, n)
	for _, e := range headers {
		results <- e
	}
	close(results)
	it := newInsertIterator(blocks, results, body)
	index, consumed := -1, 0
	check := func() {
		current, previous := -1, -1
		if index >= 0 && index < n {
			current = index
		}
		if index >= 1 {
			previous = index - 1
		}
		if it.index != index || it.processed() != index+1 || it.remaining() != n-index ||
			headerIndex(it.previous()) != previous || headerIndex(it.current()) != current ||
			(n > 0 && it.first() != blocks[0]) || !slices.Equal(it.errors, headers[:consumed]) ||
			len(results) != n-consumed {
			t.Fatalf("iterator position mismatch: n=%d headers=%d bodies=%d ops=%s index=%d read=%d",
				n, hm, bm, ops, index, consumed)
		}
	}
	check()
	var probes []string
	for _, op := range ops {
		wantIndex := index + 1
		var want, got *types.Block
		var err, expected error
		var validate bool
		if wantIndex < n {
			want = blocks[wantIndex]
			expected = headers[wantIndex]
			consumed = max(consumed, wantIndex+1)
			validate = op == 'N' && expected == nil
			if validate {
				expected = body.errs[wantIndex]
			}
		}
		before := body.calls
		switch op {
		case 'P':
			got, err = it.peek()
		case 'N':
			index = min(n, wantIndex)
			got, err = it.next()
		default:
			t.Fatalf("unknown operation %q", op)
		}
		delta := body.calls - before
		if got != want || err != expected || (validate && (delta != 1 || body.last != want)) || (!validate && delta != 0) {
			t.Fatalf("unexpected result for n=%d headers=%d bodies=%d ops=%s at %d", n, hm, bm, ops, index)
		}
		check()
		if record {
			reply := "none"
			if got != nil {
				reply = fmt.Sprintf("some (%d, ⟨%s, %t⟩)", got.NumberU64(), iterLabel(err), delta > 0)
			}
			probes = append(probes, fmt.Sprintf("⟨%s, %d, %d, %d, %d, %d, %d⟩",
				reply, it.processed(), it.remaining(), len(it.errors), len(results),
				headerIndex(it.previous())+1, headerIndex(it.current())+1))
		}
	}
	if !record {
		return ""
	}
	commands := iterList([]byte(ops), func(op byte) string {
		if op == 'P' {
			return ".peek"
		}
		return ".next"
	})
	return fmt.Sprintf("  ⟨%s, %s,\n   %s,\n   [%s]⟩", iterList(headers, iterLabel),
		iterList(body.errs, iterLabel), commands, strings.Join(probes, ",\n    "))
}

// All header and body success/error masks through four blocks, crossed
// with every seven-operation word over next and peek.
func TestIterationExhaustive(t *testing.T) {
	total := 0
	for n := 0; n <= 4; n++ {
		blocks := iterBlocks(make([]int, n))
		for h := 0; h < 1<<n; h++ {
			for b := 0; b < 1<<n; b++ {
				for word := range 1 << 7 {
					var ops [7]byte
					for i := range ops {
						ops[i] = "PN"[(word>>i)&1]
					}
					runIteration(t, blocks, h, b, string(ops[:]), false)
					total++
				}
			}
		}
	}
	if total != 43648 {
		t.Fatalf("ran %d traces", total)
	}
	t.Logf("%d traces, %d operations", total, total*7)
}

// Block until each selected input is released. The queue collects tasks
// without computing senders. Before releasing the next result, verify the
// entire assignment, including signer, suffix and stride, then stop at a
// deterministic prefix by withholding the next input.
func recordForwarding(t *testing.T, counts []int, hm, wins int) string {
	t.Helper()
	blocks := iterBlocks(counts)
	headers := iterErrors(len(blocks), hm, 100)
	cfg := &goethereum.ChainConfig{ChainID: big.NewInt(17), HomesteadBlock: big.NewInt(1),
		EIP155Block: big.NewInt(2), BerlinBlock: big.NewInt(4), LondonBlock: big.NewInt(5)}
	bc := &BlockChain{chainConfig: cfg, genesisBlock: types.NewBlockWithHeader(
		&types.Header{Number: new(big.Int), Difficulty: big.NewInt(1)})}
	const threads = 3
	tasks := make(chan *txSenderCacherRequest, threads*len(blocks))
	saved := SenderCacher
	SenderCacher = &txSenderCacher{threads: threads, tasks: tasks}
	defer func() { SenderCacher = saved }()

	in := make(chan error)
	out, stop := bc.recoverSendersAfterHeaders(blocks, in)
	defer func() {
		stop()
		if len(tasks) != 0 || len(out) != 0 {
			t.Errorf("unexpected handoff after %d results", wins)
		}
	}()
	if cap(out) != len(blocks) {
		t.Fatalf("unexpected output capacity %d", cap(out))
	}
	body := &iterationBodies{errs: iterErrors(len(blocks), 0, 200)}
	it := newInsertIterator(blocks, out, body)
	var published []error
	var scheduled []string
	for i := 0; i < wins; i++ {
		block := blocks[i]
		if len(tasks) != 0 || len(out) != 0 {
			t.Fatalf("premature handoff %d", i)
		}
		in <- headers[i]
		before := body.calls
		for range 2 {
			b, err := it.peek()
			if b != block || err != headers[i] || body.calls != before {
				t.Fatalf("unexpected peek at %d", i)
			}
		}
		published = append(published, it.errors[i])
		queued := len(tasks)
		if queued > 0 {
			scheduled = append(scheduled, fmt.Sprintf("(%d, %d)", block.NumberU64(), queued))
		}
		if headers[i] != nil || counts[i] == 0 {
			if queued != 0 {
				t.Fatalf("unexpected recovery at %d", i)
			}
		} else {
			if queued < 1 || queued > threads {
				t.Fatalf("invalid task count %d at %d", queued, i)
			}
			want := types.NewGhostAccountSigner(types.MakeSigner(cfg, block.Number(), block.Time()), bc.genesisBlock.Hash())
			hits := make([]int, counts[i])
			for k := 0; k < queued; k++ {
				task := <-tasks
				if !task.signer.Equal(want) || task.inc != queued || !slices.Equal(task.txs, block.Transactions()[k:]) {
					t.Fatalf("wrong signer or task slice at %d", i)
				}
				for j := 0; j < len(task.txs); j += task.inc {
					hits[k+j]++
				}
			}
			for _, hit := range hits {
				if hit != 1 {
					t.Fatalf("transaction assigned %d times", hit)
				}
			}
		}
		b, err := it.next()
		if b != block || err != headers[i] || (body.calls == before) != (err != nil) {
			t.Fatalf("unexpected body decision at %d", i)
		}
	}
	return fmt.Sprintf("  ⟨%s, %s, %d,\n   %s, [%s]⟩",
		iterList(counts, func(n int) string { return fmt.Sprint(n) }), iterList(headers, iterLabel),
		wins, iterList(published, iterLabel), strings.Join(scheduled, ", "))
}

func TestIterationRecord(t *testing.T) {
	var rows []string
	for _, sample := range []struct {
		n, headers, bodies int
		commands           string
	}{
		{0, 0, 0, "PNPN"},
		{1, 0, 1, "PPPNPN"},
		{1, 1, 1, "PPNNP"},
		{3, 2, 5, "NPNPPNPN"},
		{4, 9, 6, "PPNPNNPPNNN"},
		{4, 0, 0, "NNPNN"},
	} {
		rows = append(rows, runIteration(t, iterBlocks(make([]int, sample.n)),
			sample.headers, sample.bodies, sample.commands, true))
	}
	counts := []int{0, 1, 4, 5, 8, 9, 11, 12, 13}
	var schedules []string
	for _, n := range []int{0, 1, 3, 7, len(counts)} {
		schedules = append(schedules, recordForwarding(t, counts, 0b001000100, n))
	}
	schedules = append(schedules, recordForwarding(t, counts, 0, len(counts)))
	src := "-- Observed by TestIterationRecord on the selected node.\nimport IterationFixtures\n\nnamespace Ghost.Iteration\n\n" +
		"def observed : List Row := [\n" + strings.Join(rows, ",\n") + "]\n\n" +
		"def forwardingRows : List ScheduleRow := [\n" + strings.Join(schedules, ",\n") + "]\n\nend Ghost.Iteration\n"
	if err := os.WriteFile(os.Getenv("GHOST_ITERATION_ROWS"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
}

// Observe the real worker loop with a single synchronous consumer.
// Returning an error prevents the sender cache from hiding duplicate calls.
type iterationSigner struct {
	types.Signer
	seen []*types.Transaction
}

func (s *iterationSigner) Sender(tx *types.Transaction) (common.Address, error) {
	s.seen = append(s.seen, tx)
	return common.Address{}, iterationError(1)
}

func TestIterationWorkers(t *testing.T) {
	txs := iterBlocks([]int{128})[0].Transactions()
	for threads := 1; threads <= 8; threads++ {
		for n := 0; n <= len(txs); n++ {
			signer := new(iterationSigner)
			cacher := &txSenderCacher{threads: threads, tasks: make(chan *txSenderCacherRequest, threads)}
			cacher.Recover(signer, txs[:n])
			close(cacher.tasks)
			k := min(threads, (n+3)/4)
			if len(cacher.tasks) != k {
				t.Fatalf("incorrect task count at threads=%d count=%d", threads, n)
			}
			cacher.cache()
			if len(signer.seen) != n {
				t.Fatalf("sender called %d times for %d transactions", len(signer.seen), n)
			}
			for i, tx := range txs[:n] {
				// The first (i % k) tasks precede this suffix, and the
				// first (n % k) tasks each have one extra transaction.
				want := i%k*(n/k) + min(i%k, n%k) + i/k
				if signer.seen[want] != tx {
					t.Fatalf("sender call out of order at threads=%d count=%d index=%d", threads, n, i)
				}
			}
		}
	}
}
