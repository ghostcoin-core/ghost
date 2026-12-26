// Test-only overlay. Read the actual stored bytes and compare the callback
// with the ordinary full receipt decoder on the same in-memory database.
package core

import (
	"bytes"
	"errors"
	"fmt"
	"math/big"
	"os"
	"reflect"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/rlp"
)

func callbackList(rows []string) string { return "[" + strings.Join(rows, ",") + "]" }

func callbackSource(t *testing.T, wire []byte) string {
	if len(wire) == 0 {
		return "⟨0,none⟩"
	}
	var rows []struct {
		Tag   []byte
		Total uint64
		Logs  []*types.Log
	}
	if err := rlp.DecodeBytes(wire, &rows); err != nil {
		t.Fatal(err)
	}
	labels := map[common.Hash]int{
		ghosttree.K(ghostpriv.TagCommitReceipt):       1,
		ghosttree.K(ghostpriv.TagRevealReceipt):       2,
		ghosttree.K(ghostpriv.TagPolicyRevealReceipt): 3,
		ghosttree.K(ghostpriv.TagDataCommitReceipt):   4,
		ghosttree.K(ghostpriv.TagDataRevealReceipt):   5,
	}
	accounts := map[common.Address]int{ghosttree.TreeAccount(ghosttree.Coin): 1, ghosttree.TreeAccount(ghosttree.Data): 2}
	var input []string
	for _, r := range rows {
		var tag, logs []string
		for _, x := range r.Tag {
			tag = append(tag, fmt.Sprint(x))
		}
		for _, l := range r.Logs {
			var topics []string
			for _, x := range l.Topics {
				topics = append(topics, fmt.Sprint(labels[x]))
			}
			if !bytes.Equal(l.Data, make([]byte, len(l.Data))) {
				t.Fatal("expected zero-filled fixture")
			}
			logs = append(logs, fmt.Sprintf("⟨%d,%s,List.replicate %d 0⟩", accounts[l.Address], callbackList(topics), len(l.Data)))
		}
		input = append(input, fmt.Sprintf("⟨%s,%d,%s⟩", callbackList(tag), r.Total, callbackList(logs)))
	}
	return fmt.Sprintf("⟨%d,some %s⟩", len(wire), callbackList(input))
}

func callbackView(t *testing.T, out []ghosttree.Record, err error) string {
	if err == nil {
		var kinds []string
		names := map[ghosttree.Kind]string{ghosttree.Coin: ".coin", ghosttree.Data: ".data", ghosttree.CoinMarkers: ".coinMarkers", ghosttree.DataMarkers: ".dataMarkers"}
		for _, r := range out {
			kinds = append(kinds, names[r.Kind])
		}
		return ".logs " + callbackList(kinds)
	}
	if out != nil {
		t.Fatal("unexpected partial records")
	}
	if err.Error() == "body of block 7 missing" {
		return ".missing"
	}
	var i, j int
	if errors.Is(err, ghostpriv.ErrReceiptLog) {
		if _, e := fmt.Sscanf(strings.TrimPrefix(err.Error(), ghostpriv.ErrReceiptLog.Error()+": "), "receipt %d, log %d", &i, &j); e == nil &&
			err.Error() == fmt.Sprintf("%s: receipt %d, log %d", ghostpriv.ErrReceiptLog, i, j) {
			return fmt.Sprintf(".invalid ⟨%d,some %d⟩", i, j)
		}
	}
	const count = "%d receipts for %d transactions in block 7"
	if _, e := fmt.Sscanf(err.Error(), count, &i, &j); e == nil && err.Error() == fmt.Sprintf(count, i, j) {
		return fmt.Sprintf(".wrong %d %d", i, j)
	}
	t.Fatal(err)
	return ""
}

func TestStoredHistoryProjection(t *testing.T) {
	coin, data := ghosttree.TreeAccount(ghosttree.Coin), ghosttree.TreeAccount(ghosttree.Data)
	c := &types.Log{Address: coin, Topics: []common.Hash{ghosttree.K(ghostpriv.TagCommitReceipt)}, Data: make([]byte, 72+ghostpriv.NoteSize+ghostpriv.SaltSize)}
	d := &types.Log{Address: data, Topics: []common.Hash{ghosttree.K(ghostpriv.TagDataCommitReceipt)}, Data: make([]byte, 40+ghostpriv.NoteSize)}
	r := &types.Log{Address: coin, Topics: []common.Hash{ghosttree.K(ghostpriv.TagRevealReceipt), {7}}, Data: make([]byte, 40+ghostpriv.NoteSize+20+32)}
	m := &types.Log{Address: data, Topics: []common.Hash{ghosttree.K(ghostpriv.TagDataRevealReceipt), {9}}, Data: make([]byte, 21)}
	good := &types.Receipt{Status: 1, CumulativeGasUsed: 1, Logs: []*types.Log{c, d}}
	old := &types.Receipt{PostState: common.Hash{4}.Bytes(), CumulativeGasUsed: 9, Logs: []*types.Log{r, m}}
	empty := &types.Receipt{CumulativeGasUsed: 2}
	badLog := &types.Receipt{Status: 1, CumulativeGasUsed: 5, Logs: []*types.Log{{}, r, {Address: data}}}
	badStatus := &types.Receipt{PostState: []byte{2}, CumulativeGasUsed: 6, Logs: []*types.Log{c}}
	tx := types.NewTransaction(0, coin, big.NewInt(1), 230000, big.NewInt(1), nil)
	var observed []string
	for _, sample := range []struct {
		n    int
		rows types.Receipts
	}{
		{-2, types.Receipts{good}}, {-1, types.Receipts{good}}, {0, types.Receipts{badStatus}},
		{1, nil}, {2, types.Receipts{}}, {2, types.Receipts{badLog}}, {1, types.Receipts{badLog, old}},
		{1, types.Receipts{empty}}, {1, types.Receipts{good}}, {1, types.Receipts{old}},
		{3, types.Receipts{good, empty, old}}, {2, types.Receipts{good, badLog}},
		{2, types.Receipts{badLog, badStatus}}, {2, types.Receipts{badStatus, badLog}},
	} {
		db := &treeRecordReads{Database: rawdb.NewMemoryDatabase()}
		head := &types.Header{Number: big.NewInt(7), Difficulty: big.NewInt(1)}
		hash := head.Hash()
		if sample.n == -1 {
			rawdb.WriteBodyRLP(db, hash, 7, []byte{0xc2, 0xc0, 0x80})
		}
		if sample.n >= 0 {
			body := new(types.Body)
			for range sample.n {
				body.Transactions = append(body.Transactions, tx)
			}
			rawdb.WriteBody(db, hash, 7, body)
		}
		if sample.rows != nil {
			rawdb.WriteReceipts(db, hash, 7, sample.rows)
		}
		encoded := callbackSource(t, rawdb.ReadReceiptsRLP(db, hash, 7))
		count := "none"
		body := rawdb.ReadBody(db, hash, 7)
		if body != nil {
			count = fmt.Sprintf("some %d", len(body.Transactions))
		}
		db.views = 0
		out, err := (&BlockChain{db: db}).treeRecords(head)
		observed = append(observed, fmt.Sprintf("  ⟨%s,%s,⟨%s,%d⟩⟩", count, encoded, callbackView(t, out, err), db.views))
		if body != nil && len(body.Transactions) > 0 {
			full := rawdb.ReadRawReceipts(db, hash, 7)
			if len(body.Transactions) == len(full) {
				want, fail := ghostpriv.HistoryRecords(full)
				if !reflect.DeepEqual(out, want) || fmt.Sprint(err) != fmt.Sprint(fail) {
					t.Fatal("ordinary read disagrees")
				}
			}
		}
		db.Close()
	}
	text := "import CallbackTrials\n\nnamespace Ghost.HistoryCallback\n\ndef trials : List Trial := [\n" + strings.Join(observed, ",\n") + "\n]\n\nend Ghost.HistoryCallback\n"
	if err := os.WriteFile(os.Getenv("GHOST_CALLBACK_ROWS"), []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
}
