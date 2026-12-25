// Compiled only in a test overlay of the pinned node.
package eth

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"os"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/ethereum/go-ethereum/core/ghostpriv"
	"github.com/ethereum/go-ethereum/core/txpool"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/eth/protocols/eth"
	"github.com/ethereum/go-ethereum/eth/protocols/snap"
	"github.com/ethereum/go-ethereum/internal/ethapi"
	"github.com/ethereum/go-ethereum/p2p"
	"github.com/ethereum/go-ethereum/p2p/enode"
	"github.com/ethereum/go-ethereum/p2p/netutil"
	"github.com/ethereum/go-ethereum/p2p/qsconn"
	"github.com/ethereum/go-ethereum/p2p/qsdisc"
	"github.com/ethereum/go-ethereum/params/ghost"
	"github.com/ethereum/go-ethereum/rlp"
)

func runQSHandshakes(ini, resp *qsconn.Conn, iniKey, respKey *qsconn.Identity) (error, error) {
	var wg sync.WaitGroup
	var errI, errR error
	wg.Add(2)
	go func() {
		defer wg.Done()
		_, errI = ini.Handshake(iniKey)
		if errI != nil {
			ini.Close()
		}
	}()
	go func() {
		defer wg.Done()
		_, errR = resp.Handshake(respKey)
		if errR != nil {
			resp.Close()
		}
	}()
	wg.Wait()
	return errI, errR
}

func TestP2PRows(t *testing.T) {
	// 1. Live qsconn runtime size cross-check and protocol behavior observations.
	qsSizes := fmt.Sprintf("  (%d, %d, %d, %d, %d, %d, %d, %d, %d, %d)",
		qsconn.X25519KeySize,
		qsconn.MLKEMEncapsulationKeySize,
		qsconn.MLKEMCiphertextSize,
		qsconn.InitMsgSize,
		qsconn.RespMsgSize,
		qsconn.AuthMsgSize,
		qsconn.PublicKeySize,
		qsconn.SignatureSize,
		qsconn.SchemeMLDSA44,
		qsconn.DefaultMaxMessageSize,
	)

	iniKey, err := qsconn.GenerateIdentity()
	if err != nil {
		t.Fatal(err)
	}
	respKey, err := qsconn.GenerateIdentity()
	if err != nil {
		t.Fatal(err)
	}
	otherKey, err := qsconn.GenerateIdentity()
	if err != nil {
		t.Fatal(err)
	}

	cfg := qsconn.Config{HandshakeTimeout: 3 * time.Second, MaxMessageSize: 1024}
	pPre1, pPre2 := net.Pipe()
	cPre := qsconn.NewConn(pPre1, nil, cfg)
	_, _, _, readPreErr := cPre.Read()
	_, writePreErr := cPre.Write(1, []byte("x"))
	pPre1.Close()
	pPre2.Close()

	p1, p2 := net.Pipe()
	dest := respKey.ID()
	ini := qsconn.NewConn(p1, &dest, cfg)
	resp := qsconn.NewConn(p2, nil, cfg)
	errI, errR := runQSHandshakes(ini, resp, iniKey, respKey)
	hsOK := errI == nil && errR == nil &&
		ini.Remote() != nil && ini.Remote().ID == respKey.ID() && ini.Remote().Scheme == qsconn.SchemeMLDSA44 &&
		resp.Remote() != nil && resp.Remote().ID == iniKey.ID() && resp.Remote().Scheme == qsconn.SchemeMLDSA44
	_, secondHSErr := ini.Handshake(iniKey)

	frameOK := false
	if hsOK {
		wErrCh := make(chan error, 1)
		go func() {
			_, werr := ini.Write(0x10, []byte("ghost"))
			wErrCh <- werr
		}()
		code, data, _, rerr := resp.Read()
		werr := <-wErrCh
		frameOK = werr == nil && rerr == nil && code == 0x10 && bytes.Equal(data, []byte("ghost"))
	}
	_, oversizeWriteErr := ini.Write(1, make([]byte, cfg.MaxMessageSize+1))
	ini.Close()
	resp.Close()

	// ReadLimited rejects a header announcing more than maxData before reading payload.
	pLim1, pLim2 := net.Pipe()
	limDest := respKey.ID()
	limIni := qsconn.NewConn(pLim1, &limDest, cfg)
	limResp := qsconn.NewConn(pLim2, nil, cfg)
	eLI, eLR := runQSHandshakes(limIni, limResp, iniKey, respKey)
	if eLI != nil || eLR != nil {
		t.Fatalf("read-limited pair handshake failed: %v, %v", eLI, eLR)
	}
	go func() {
		var hdr [4]byte
		binary.BigEndian.PutUint32(hdr[:], 8+1024+16)
		pLim1.Write(hdr[:])
		pLim1.Close()
	}()
	_, _, _, readLimErr := limResp.ReadLimited(512)
	limIni.Close()
	limResp.Close()

	// Wrong dialled node ID is refused during handshake.
	pW1, pW2 := net.Pipe()
	wrongDest := otherKey.ID()
	wIni := qsconn.NewConn(pW1, &wrongDest, cfg)
	wResp := qsconn.NewConn(pW2, nil, cfg)
	errWI, _ := runQSHandshakes(wIni, wResp, iniKey, respKey)
	wIni.Close()
	wResp.Close()

	// Node record signature checks enforce SchemeMLDSA44 only.
	unsignedRec := []byte("ghost-node-record-sample")
	recSig, err := iniKey.SignRecord(unsignedRec)
	if err != nil {
		t.Fatal(err)
	}
	recValid := qsconn.VerifyRecord(qsconn.SchemeMLDSA44, iniKey.PublicKey(), unsignedRec, recSig)
	recZeroScheme := qsconn.VerifyRecord(0x0000, iniKey.PublicKey(), unsignedRec, recSig)
	recAltScheme := qsconn.VerifyRecord(0x0002, iniKey.PublicKey(), unsignedRec, recSig)

	qsObs := []string{
		fmt.Sprintf("  (\"readBeforeHandshake\", %t)", readPreErr == nil),
		fmt.Sprintf("  (\"writeBeforeHandshake\", %t)", writePreErr == nil),
		fmt.Sprintf("  (\"hybridHandshakeOK\", %t)", hsOK),
		fmt.Sprintf("  (\"secondHandshake\", %t)", secondHSErr == nil),
		fmt.Sprintf("  (\"frameRoundTrip\", %t)", frameOK),
		fmt.Sprintf("  (\"oversizeWrite\", %t)", oversizeWriteErr == nil),
		fmt.Sprintf("  (\"readLimitedOverCap\", %t)", readLimErr == nil),
		fmt.Sprintf("  (\"wrongDialledNodeID\", %t)", errWI == nil),
		fmt.Sprintf("  (\"verifyRecordMLDSA44\", %t)", recValid),
		fmt.Sprintf("  (\"verifyRecordScheme0\", %t)", recZeroScheme),
		fmt.Sprintf("  (\"verifyRecordScheme2\", %t)", recAltScheme),
	}

	// 2. Live qsdisc runtime constants and packet framing observations.
	discSizes := fmt.Sprintf("  (%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d)",
		qsdisc.MaxPacketSize,
		qsdisc.MaxNeighbors,
		qsdisc.MaxAmplification,
		qsdisc.FindnodeSize,
		qsdisc.NumBuckets,
		qsdisc.BucketSize,
		qsdisc.MaxReplacements,
		qsdisc.MaxPendingPings,
		qsdisc.MaxRemotePings,
		qsdisc.MaxChallengePings,
		qsdisc.MaxVerifyStarts,
		qsdisc.MaxRemoteVerifyStarts,
		qsdisc.MaxSourceVerifyStarts,
		qsdisc.SourceRate,
		qsdisc.SourceBurst,
		qsdisc.CookieReserve,
	)

	_, decEmptyErr := qsdisc.Decode(nil)
	_, decOverErr := qsdisc.Decode(make([]byte, qsdisc.MaxPacketSize+1))
	_, decType0Err := qsdisc.Decode([]byte{0x00, 0xc0})
	_, decType5Err := qsdisc.Decode([]byte{0x05, 0xc0})

	pingBytes, err := qsdisc.Encode(&qsdisc.Ping{Token: [qsdisc.TokenSize]byte{1}})
	if err != nil {
		t.Fatal(err)
	}
	pongBytes, err := qsdisc.Encode(&qsdisc.Pong{Token: [qsdisc.TokenSize]byte{1}})
	if err != nil {
		t.Fatal(err)
	}
	pongNoAmp := len(pongBytes) <= len(pingBytes)

	findBytes, err := qsdisc.Encode(&qsdisc.Findnode{Token: [qsdisc.TokenSize]byte{2}})
	if err != nil {
		t.Fatal(err)
	}
	findPaddedOK := len(findBytes) >= qsdisc.FindnodeSize && len(findBytes) <= qsdisc.MaxPacketSize

	maxNb := &qsdisc.Neighbors{Nodes: make([]qsdisc.Neighbor, qsdisc.MaxNeighbors)}
	for i := range maxNb.Nodes {
		maxNb.Nodes[i] = qsdisc.Neighbor{IP: net.IPv4(203, 0, 113, byte(i+1)).To4(), UDP: 30303}
	}
	maxNbBytes, encMaxNbErr := qsdisc.Encode(maxNb)
	_, decMaxNbErr := qsdisc.Decode(maxNbBytes)

	overNb := &qsdisc.Neighbors{Nodes: make([]qsdisc.Neighbor, qsdisc.MaxNeighbors+1)}
	for i := range overNb.Nodes {
		overNb.Nodes[i] = qsdisc.Neighbor{IP: net.IPv4(203, 0, 113, byte(i+1)).To4(), UDP: 30303}
	}
	_, encOverNbErr := qsdisc.Encode(overNb)
	overBody, err := rlp.EncodeToBytes(overNb)
	if err != nil {
		t.Fatal(err)
	}
	_, decOverNbErr := qsdisc.Decode(append([]byte{qsdisc.NeighborsPacket}, overBody...))

	badIPNb := &qsdisc.Neighbors{Nodes: []qsdisc.Neighbor{{IP: []byte{1, 2, 3, 4, 5}, UDP: 30303}}}
	badIPBody, err := rlp.EncodeToBytes(badIPNb)
	if err != nil {
		t.Fatal(err)
	}
	_, decBadIPErr := qsdisc.Decode(append([]byte{qsdisc.NeighborsPacket}, badIPBody...))

	discObs := []string{
		fmt.Sprintf("  (\"decodeEmpty\", %t)", decEmptyErr == nil),
		fmt.Sprintf("  (\"decodeOversized1281\", %t)", decOverErr == nil),
		fmt.Sprintf("  (\"decodeType0\", %t)", decType0Err == nil),
		fmt.Sprintf("  (\"decodeType5\", %t)", decType5Err == nil),
		fmt.Sprintf("  (\"pongAtMostPing\", %t)", pongNoAmp),
		fmt.Sprintf("  (\"findnodePaddedInBounds\", %t)", findPaddedOK),
		fmt.Sprintf("  (\"neighbors16Accepted\", %t)", encMaxNbErr == nil && decMaxNbErr == nil),
		fmt.Sprintf("  (\"neighbors17Encode\", %t)", encOverNbErr == nil),
		fmt.Sprintf("  (\"neighbors17Decode\", %t)", decOverNbErr == nil),
		fmt.Sprintf("  (\"neighborBadIPLen\", %t)", decBadIPErr == nil),
	}

	// 3. Live peerban tracker observations: strikes, window boundary, backoff, LRU eviction, loopback exemption.
	now := time.Unix(1_700_000_000, 0)
	tr := newPeerBanTracker(16, func() time.Time { return now })

	s1Banned := tr.RecordInvalidSig("peer-a", "ip:203.0.113.7")
	s1Active := tr.IsBanned("peer-a", "ip:203.0.113.7")
	now = now.Add(peerBanWindow) // exact boundary: still within window
	s2Banned := tr.RecordInvalidSig("peer-a", "ip:203.0.113.7")
	s2PeerActive := tr.IsBanned("peer-a")
	s2SubnetActive := tr.IsBanned("peer-sibling", "ip:203.0.113.7")
	s2OtherActive := tr.IsBanned("peer-other", "ip:198.51.100.9")

	now = now.Add(peerBanDuration - time.Second)
	b1BeforeExpiry := tr.IsBanned("peer-a")
	now = now.Add(time.Second)
	b1AtExpiry := tr.IsBanned("peer-a") || tr.IsBanned("ip:203.0.113.7")

	// Stale strike past peerBanWindow resets before counting again.
	tr.RecordInvalidSig("peer-stale")
	now = now.Add(peerBanWindow + time.Second)
	staleSecondBanned := tr.RecordInvalidSig("peer-stale")

	// Exponential backoff: 15m -> 30m -> 60m -> capped at 60m.
	trBackoff := newPeerBanTracker(16, func() time.Time { return now })
	trBackoff.RecordProofDrop("peer-exp")
	now = now.Add(15*time.Minute - time.Second)
	bo1Before := trBackoff.IsBanned("peer-exp")
	now = now.Add(time.Second)
	bo1At := trBackoff.IsBanned("peer-exp")

	trBackoff.RecordProofDrop("peer-exp")
	now = now.Add(30*time.Minute - time.Second)
	bo2Before := trBackoff.IsBanned("peer-exp")
	now = now.Add(time.Second)
	bo2At := trBackoff.IsBanned("peer-exp")

	trBackoff.RecordProofDrop("peer-exp")
	now = now.Add(60*time.Minute - time.Second)
	bo3Before := trBackoff.IsBanned("peer-exp")
	now = now.Add(time.Second)
	bo3At := trBackoff.IsBanned("peer-exp")

	trBackoff.RecordProofDrop("peer-exp")
	now = now.Add(60*time.Minute - time.Second)
	bo4Before := trBackoff.IsBanned("peer-exp")
	now = now.Add(time.Second)
	bo4At := trBackoff.IsBanned("peer-exp")

	// Bounded LRU eviction at cap=3: touch peer-1 so peer-2 is LRU, then insert peer-4.
	trLRU := newPeerBanTracker(3, func() time.Time { return now })
	trLRU.RecordProofDrop("p1")
	trLRU.RecordProofDrop("p2")
	trLRU.RecordProofDrop("p3")
	_ = trLRU.IsBanned("p1") // refreshes p1 to MRU; p2 becomes oldest
	trLRU.RecordProofDrop("p4")
	lruLen := trLRU.entries.Len()
	lruP1 := trLRU.IsBanned("p1")
	lruP2 := trLRU.IsBanned("p2")
	lruP3 := trLRU.IsBanned("p3")
	lruP4 := trLRU.IsBanned("p4")

	// Loopback subnet exemption: loopback addresses map to empty subnet key and never ban sibling peers.
	loopV4 := netutil.AddrAddr(&net.TCPAddr{IP: net.ParseIP("127.0.0.1"), Port: 30303}).Unmap().IsLoopback()
	loopV6 := netutil.AddrAddr(&net.TCPAddr{IP: net.ParseIP("::1"), Port: 30303}).Unmap().IsLoopback()
	loopMapped := netutil.AddrAddr(&net.TCPAddr{IP: net.ParseIP("::ffff:127.0.0.1"), Port: 30303}).Unmap().IsLoopback()
	pubV4Loop := netutil.AddrAddr(&net.TCPAddr{IP: net.ParseIP("203.0.113.7"), Port: 30303}).Unmap().IsLoopback()
	nilSubnetEmpty := peerSubnet(nil) == ""

	trLoop := newPeerBanTracker(16, func() time.Time { return now })
	trLoop.RecordProofDrop("loop-peer-1", "")
	loopSelfBanned := trLoop.IsBanned("loop-peer-1", "")
	loopOtherBanned := trLoop.IsBanned("loop-peer-2", "")

	// ErrProofUnsupported is never charged against peer proof failure counts.
	chargedUnsupported := txpool.ProofCharged(txpool.ErrProofUnsupported)
	chargedBusy := txpool.ProofCharged(txpool.ErrProofBusy)
	chargedFailed := txpool.ProofCharged(txpool.ErrProofFailed)
	chargedRejectedBefore := txpool.ProofCharged(txpool.ErrProofRejectedBefore)
	chargedOversized := txpool.ProofCharged(txpool.ErrProofTxOversized)

	// Handler mixed batch + snap/eth ban refusal without stale snap state.
	stub := new(countingStub)
	defer ghostpriv.SetVerifier(stub)()
	s := newProofcheckHandler(t)
	s.handler.peerBans = newPeerBanTracker(16, func() time.Time { return time.Unix(1_700_000_000, 0) })
	mixedPeer, _ := s.connect(t, 0x73)
	for i := 0; i < int(ghost.ProofFailLimit)-1; i++ {
		bad := s.proofTx(t, handlerProofSeeds[i], 0, handlerProofPolicy, byte(i+1), false, 0)
		s.handler.addTxsFromPeer(mixedPeer.ID(), []*types.Transaction{bad})
	}
	beforeLimitBanned := s.handler.peerBans.IsBanned(mixedPeer.ID())
	lastProof := s.proofTx(t, handlerProofSeeds[int(ghost.ProofFailLimit)-1], 0, handlerProofPolicy, 9, false, 0)
	badSig := s.accountTx(t, 0x44, 0, true)
	s.handler.addTxsFromPeer(mixedPeer.ID(), []*types.Transaction{badSig, lastProof})
	mixedBatchBanned := s.handler.peerBans.IsBanned(mixedPeer.ID())

	// Banned peer refused across eth and snap without leaking snapPend / snapWait.
	sSnap := newSigcheckHandler(t)
	sSnap.handler.peerBans = newPeerBanTracker(16, func() time.Time { return time.Unix(1_700_000_000, 0) })
	id := enode.ID{0x74}
	caps := []p2p.Cap{{Name: eth.ProtocolName, Version: eth.ETH68}, {Name: snap.ProtocolName, Version: snap.SNAP1}}
	sp1, sr1 := p2p.MsgPipe()
	defer sp1.Close()
	defer sr1.Close()
	snapPeer := snap.NewPeer(snap.SNAP1, p2p.NewPeerPipe(id, "", caps, sp1), sp1)
	defer snapPeer.Close()
	if err := sSnap.handler.peers.registerSnapExtension(snapPeer); err != nil {
		t.Fatal(err)
	}
	sSnap.handler.peerBans.RecordProofDrop(snapPeer.ID())
	ep1, er1 := p2p.MsgPipe()
	defer ep1.Close()
	defer er1.Close()
	ethPeer := eth.NewPeer(eth.ETH68, p2p.NewPeerPipe(id, "", caps, ep1), ep1, sSnap.pool)
	defer ethPeer.Close()
	refuseErr := sSnap.handler.runEthPeer(ethPeer, func(*eth.Peer) error { return nil })
	sSnap.handler.peers.lock.RLock()
	_, leakedPend := sSnap.handler.peers.snapPend[ethPeer.ID()]
	_, leakedWait := sSnap.handler.peers.snapWait[ethPeer.ID()]
	sSnap.handler.peers.lock.RUnlock()
	bannedRefusedClean := errors.Is(refuseErr, p2p.DiscUselessPeer) && !leakedPend && !leakedWait

	// 4. Live ethapi.AcquireEthRead check.
	rel, acqErr := ethapi.AcquireEthRead(context.Background(), 4)
	ethAcquireOK := acqErr == nil && rel != nil
	if rel != nil {
		rel()
	}

	peerBanObs := []string{
		fmt.Sprintf("  (\"strike1Banned\", %t)", s1Banned),
		fmt.Sprintf("  (\"strike1Active\", %t)", s1Active),
		fmt.Sprintf("  (\"strike2InWindowBanned\", %t)", s2Banned),
		fmt.Sprintf("  (\"strike2PeerActive\", %t)", s2PeerActive),
		fmt.Sprintf("  (\"strike2SubnetSiblingActive\", %t)", s2SubnetActive),
		fmt.Sprintf("  (\"strike2UnrelatedActive\", %t)", s2OtherActive),
		fmt.Sprintf("  (\"ban1BeforeExpiry\", %t)", b1BeforeExpiry),
		fmt.Sprintf("  (\"ban1AtExpiry\", %t)", b1AtExpiry),
		fmt.Sprintf("  (\"staleStrikeBanned\", %t)", staleSecondBanned),
		fmt.Sprintf("  (\"backoff15mBefore\", %t)", bo1Before),
		fmt.Sprintf("  (\"backoff15mAt\", %t)", bo1At),
		fmt.Sprintf("  (\"backoff30mBefore\", %t)", bo2Before),
		fmt.Sprintf("  (\"backoff30mAt\", %t)", bo2At),
		fmt.Sprintf("  (\"backoff60mBefore\", %t)", bo3Before),
		fmt.Sprintf("  (\"backoff60mAt\", %t)", bo3At),
		fmt.Sprintf("  (\"backoffCap60mBefore\", %t)", bo4Before),
		fmt.Sprintf("  (\"backoffCap60mAt\", %t)", bo4At),
		fmt.Sprintf("  (\"lruCapRespected\", %t)", lruLen == 3),
		fmt.Sprintf("  (\"lruRefreshedKept\", %t)", lruP1),
		fmt.Sprintf("  (\"lruOldestEvicted\", %t)", !lruP2),
		fmt.Sprintf("  (\"lruRecentKept\", %t)", lruP3 && lruP4),
		fmt.Sprintf("  (\"loopbackV4\", %t)", loopV4),
		fmt.Sprintf("  (\"loopbackV6\", %t)", loopV6),
		fmt.Sprintf("  (\"loopbackMappedV4\", %t)", loopMapped),
		fmt.Sprintf("  (\"publicV4IsLoopback\", %t)", pubV4Loop),
		fmt.Sprintf("  (\"nilPeerSubnetEmpty\", %t)", nilSubnetEmpty),
		fmt.Sprintf("  (\"loopbackSelfBanned\", %t)", loopSelfBanned),
		fmt.Sprintf("  (\"loopbackSiblingBanned\", %t)", loopOtherBanned),
		fmt.Sprintf("  (\"chargedUnsupported\", %t)", chargedUnsupported),
		fmt.Sprintf("  (\"chargedBusy\", %t)", chargedBusy),
		fmt.Sprintf("  (\"chargedFailed\", %t)", chargedFailed),
		fmt.Sprintf("  (\"chargedRejectedBefore\", %t)", chargedRejectedBefore),
		fmt.Sprintf("  (\"chargedOversized\", %t)", chargedOversized),
		fmt.Sprintf("  (\"belowProofLimitBanned\", %t)", beforeLimitBanned),
		fmt.Sprintf("  (\"mixedBatchProofDropBanned\", %t)", mixedBatchBanned),
		fmt.Sprintf("  (\"bannedPeerSnapRefusedClean\", %t)", bannedRefusedClean),
		fmt.Sprintf("  (\"ethReadAcquireOK\", %t)", ethAcquireOK),
	}

	out := fmt.Sprintf(`-- Generated from live ghost-node execution by record_test.go.
namespace Ghost.P2P.Rows

def qsconnRuntimeSizes : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
%s

def qsdiscRuntimeSizes : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
%s

def qsconnObservations : List (String × Bool) := [
%s]

def qsdiscObservations : List (String × Bool) := [
%s]

def peerBanAndRpcObservations : List (String × Bool) := [
%s]

end Ghost.P2P.Rows
`,
		qsSizes,
		discSizes,
		strings.Join(qsObs, ",\n"),
		strings.Join(discObs, ",\n"),
		strings.Join(peerBanObs, ",\n"),
	)

	destPath := os.Getenv("GHOST_P2P_ROWS")
	if destPath == "" {
		t.Fatal("GHOST_P2P_ROWS is not set")
	}
	if err := os.WriteFile(destPath, []byte(out), 0600); err != nil {
		t.Fatal(err)
	}
}
