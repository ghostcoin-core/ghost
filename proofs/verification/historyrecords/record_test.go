// Test-only overlay. Give every source a unique position in the fields
// copied by both the leaf and marker operations, then observe the decoder.
package ghostpriv

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/ghosttree"
	"github.com/ethereum/go-ethereum/core/types"
)

func projectionInput(spec [][]int) types.Receipts {
	rs := make(types.Receipts, len(spec))
	// 0..8 select the accepted shapes from the production regression test.
	for i, row := range spec {
		if row == nil {
			continue
		}
		receipt := new(types.Receipt)
		rs[i] = receipt
		for j, op := range row {
			logs := recordLogs()
			var log *types.Log
			switch op {
			case -1: // Missing log.
			case 9:
				log = &types.Log{} // Unrelated address.
			case 10:
				log = logs[0]
				log.Topics = nil
			case 11:
				log = logs[6]
				log.Data = log.Data[:len(log.Data)-1]
			case 12:
				log = logs[8]
				log.Topics[0] = common.Hash{}
			case 13:
				log = logs[2]
				log.Topics = append(log.Topics, common.Hash{})
			default:
				log = logs[op]
			}
			if log != nil && len(log.Data) >= 8 {
				for k := range log.Data {
					log.Data[k] = byte((i+7*j+k)%251 + 1)
				}
				binary.BigEndian.PutUint32(log.Data[:4], uint32(i+1))
				binary.BigEndian.PutUint32(log.Data[4:8], uint32(j+1))
				if len(log.Topics) == 2 {
					copy(log.Topics[1][:8], log.Data[:8])
				}
			}
			receipt.Logs = append(receipt.Logs, log)
		}
	}
	return rs
}

func projectionList(values []string) string { return "[" + strings.Join(values, ",") + "]" }

func projectionRows(rs types.Receipts) (string, string) {
	var input, counts []string
	coin, data := ghosttree.TreeAccount(ghosttree.Coin), ghosttree.TreeAccount(ghosttree.Data)
	for i, r := range rs {
		var logs []string
		if r == nil {
			input = append(input, "none")
		} else {
			for _, l := range r.Logs {
				if l == nil {
					logs = append(logs, "none")
					continue
				}
				account, topic := "other", "other"
				switch l.Address {
				case coin:
					account = "coin"
				case data:
					account = "data"
				}
				if len(l.Topics) > 0 {
					switch l.Topics[0] {
					case topicCommit:
						topic = "commit"
					case topicReveal:
						topic = "reveal"
					case topicPolicyReveal:
						topic = "policy"
					case topicDataCommit:
						topic = "dataCommit"
					case topicDataReveal:
						topic = "dataReveal"
					}
				}
				logs = append(logs, fmt.Sprintf("some ⟨.%s,.%s,%d,%d⟩", account, topic, len(l.Topics), len(l.Data)))
			}
			input = append(input, "some "+projectionList(logs))
		}
		for j := range max(1, len(logs)) {
			counts = append(counts, fmt.Sprint(historyRecordRun(rs[i:], j, coin, data)))
		}
	}
	return projectionList(input), projectionList(counts)
}

func projectionResult(t *testing.T, rs types.Receipts) string {
	out, err := HistoryRecords(rs)
	if err != nil {
		if !errors.Is(err, ErrReceiptLog) || out != nil {
			t.Fatalf("error or partial output %v %v", err, out)
		}
		var i, j int
		text := strings.TrimPrefix(err.Error(), ErrReceiptLog.Error()+": ")
		if _, e := fmt.Sscanf(text, "receipt %d, log %d", &i, &j); e == nil && text == fmt.Sprintf("receipt %d, log %d", i, j) {
			return fmt.Sprintf(".failed ⟨%d,some %d⟩", i, j)
		}
		if _, e := fmt.Sscanf(text, "receipt %d", &i); e == nil && text == fmt.Sprintf("receipt %d", i) {
			return fmt.Sprintf(".failed ⟨%d,none⟩", i)
		}
		t.Fatal(err)
	}
	var labels []string
	seen := make(map[*[SaltSize]byte]bool)
	for _, r := range out {
		i, j := int(r.TreeIndex)-1, int(r.Position)-1
		kind, ok := map[ghosttree.Kind]string{ghosttree.Coin: "coin", ghosttree.CoinMarkers: "coinMarkers", ghosttree.Data: "data", ghosttree.DataMarkers: "dataMarkers"}[r.Kind]
		if !ok {
			t.Fatal("unexpected kind", r.Kind)
		}
		width := len(bytes.TrimRight(r.Note[:], "\x00"))
		if r.Kind.IsMarkers() {
			i, j = int(binary.BigEndian.Uint32(r.Leaf[:4]))-1, int(binary.BigEndian.Uint32(r.Leaf[4:8]))-1
			if r.Leaf != rs[i].Logs[j].Topics[1] || r.TreeIndex != 0 || r.Position != 0 || width != 0 || r.Salt != nil {
				t.Fatal("marker fields")
			}
		} else {
			l := rs[i].Logs[j]
			start := 40
			if l.Topics[0] == topicCommit {
				start = 72
			}
			if r.Leaf != common.BytesToHash(l.Data[8:40]) || !bytes.Equal(r.Note[:width], l.Data[start:start+width]) {
				t.Fatal("leaf or note")
			}
			if r.Salt != nil {
				if seen[r.Salt] || !bytes.Equal(r.Salt[:], l.Data[start+width:]) {
					t.Fatal("salt copy")
				}
				seen[r.Salt] = true
			}
		}
		labels = append(labels, fmt.Sprintf("⟨%d,%d,.%s,%d,%t⟩", i, j, kind, width, r.Salt != nil))
	}
	return ".ok " + projectionList(labels)
}

func TestHistoryRecordProjection(t *testing.T) {
	var rows []string
	for _, spec := range [][][]int{
		{}, {{}}, {{9, 9}, {9}}, {{0}}, {{0, 1, 2, 3, 4, 5, 6, 7, 8}},
		{{2, 3}, {9, 9, 4}, {5, 7}, {8}}, {{}, {9, 0}, {}, {3, 6, 8}, {}},
		{{0, 9, 9, 6, 7}}, {{3, 9, 9, 8, 9, 9}, {0}}, {{6, 0, 6, 2}, {6, 2, 0, 6}},
		{nil, {0}}, {{0, 3}, {}, nil, {10}}, {{-1, 0}}, {{0}, {9, 3, -1, 10}, nil},
		{{0}, {9, 11}, nil}, {{10, 1}}, {{0, 12}, {-1}}, {{9, 8}, {13, 0}},
	} {
		rs := projectionInput(spec)
		input, counts := projectionRows(rs)
		rows = append(rows, fmt.Sprintf("  ⟨%s,⟨%s,%s⟩⟩", input, projectionResult(t, rs), counts))
	}
	src := "import HistoryRecordTrials\n\nnamespace Ghost.HistoryRecords\n\ndef trials : List Trial := [\n" + strings.Join(rows, ",\n") + "\n]\n\nend Ghost.HistoryRecords\n"
	if err := os.WriteFile(os.Getenv("GHOST_RECEIPT_ROWS"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
}
