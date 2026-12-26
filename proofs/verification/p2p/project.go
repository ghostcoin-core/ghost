// Project P2P, discovery, peer-ban, and public RPC limit constants and guards
// from the pinned ghost-node commit using only the Go standard library.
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
	"strconv"
	"strings"
)

const revision = "c7aaa9732eb535d1e57ae0bbe276c77b6f178645"

type parsedFile struct {
	file   *ast.File
	consts map[string]ast.Expr
	vars   map[string]ast.Expr
	funcs  map[string][]string
}

func show(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func readFile(dir, name, digest string) *parsedFile {
	b, err := os.ReadFile(filepath.Join(dir, name))
	if err != nil {
		panic(err)
	}
	if fmt.Sprintf("%x", sha256.Sum256(b)) != digest {
		panic("review the P2P projection for changed file: " + name)
	}
	f, err := parser.ParseFile(token.NewFileSet(), name, b, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	pf := &parsedFile{
		file:   f,
		consts: make(map[string]ast.Expr),
		vars:   make(map[string]ast.Expr),
		funcs:  make(map[string][]string),
	}
	for _, decl := range f.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			var lastExprs []ast.Expr
			iotaVal := 0
			for _, spec := range d.Specs {
				vs, ok := spec.(*ast.ValueSpec)
				if !ok {
					continue
				}
				exprs := vs.Values
				if d.Tok == token.CONST {
					if len(exprs) == 0 {
						exprs = lastExprs
					} else {
						lastExprs = exprs
					}
				}
				for i, ident := range vs.Names {
					var expr ast.Expr
					if i < len(exprs) {
						expr = substituteIota(exprs[i], iotaVal)
					}
					if d.Tok == token.CONST {
						pf.consts[ident.Name] = expr
					} else if d.Tok == token.VAR && expr != nil {
						pf.vars[ident.Name] = expr
					}
				}
				if d.Tok == token.CONST {
					iotaVal++
				}
			}
		case *ast.FuncDecl:
			if d.Body != nil {
				key := d.Name.Name
				if d.Recv != nil && len(d.Recv.List) == 1 {
					key = show(d.Recv.List[0].Type) + "." + key
				}
				for _, stmt := range d.Body.List {
					pf.funcs[key] = append(pf.funcs[key], show(stmt))
				}
			}
		}
	}
	return pf
}

func substituteIota(expr ast.Expr, iotaVal int) ast.Expr {
	switch e := expr.(type) {
	case *ast.Ident:
		if e.Name == "iota" {
			return &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(iotaVal)}
		}
		return e
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			X:  substituteIota(e.X, iotaVal),
			Op: e.Op,
			Y:  substituteIota(e.Y, iotaVal),
		}
	case *ast.ParenExpr:
		return &ast.ParenExpr{X: substituteIota(e.X, iotaVal)}
	default:
		return expr
	}
}

func evalInt(expr ast.Expr, env map[string]int64) int64 {
	switch e := expr.(type) {
	case *ast.BasicLit:
		if e.Kind != token.INT {
			panic("expected integer literal, got " + show(e))
		}
		v, err := strconv.ParseInt(strings.ReplaceAll(e.Value, "_", ""), 0, 64)
		if err != nil {
			panic(err)
		}
		return v
	case *ast.Ident:
		v, ok := env[e.Name]
		if !ok {
			panic("unknown identifier in constant expression: " + e.Name)
		}
		return v
	case *ast.SelectorExpr:
		name := show(e)
		v, ok := env[name]
		if !ok {
			panic("unknown selector in constant expression: " + name)
		}
		return v
	case *ast.UnaryExpr:
		v := evalInt(e.X, env)
		switch e.Op {
		case token.SUB:
			return -v
		case token.ADD:
			return v
		default:
			panic("unsupported unary op: " + e.Op.String())
		}
	case *ast.BinaryExpr:
		x := evalInt(e.X, env)
		y := evalInt(e.Y, env)
		switch e.Op {
		case token.ADD:
			return x + y
		case token.SUB:
			return x - y
		case token.MUL:
			return x * y
		case token.QUO:
			return x / y
		case token.SHL:
			return x << uint(y)
		default:
			panic("unsupported binary op: " + e.Op.String())
		}
	case *ast.ParenExpr:
		return evalInt(e.X, env)
	default:
		panic("unsupported constant expr: " + show(expr))
	}
}

func evalString(expr ast.Expr) string {
	lit, ok := expr.(*ast.BasicLit)
	if !ok || lit.Kind != token.STRING {
		panic("expected string literal, got " + show(expr))
	}
	s, err := strconv.Unquote(lit.Value)
	if err != nil {
		panic(err)
	}
	return s
}

func expectExpr(pf *parsedFile, name, want string) {
	expr, ok := pf.consts[name]
	if !ok {
		expr, ok = pf.vars[name]
	}
	if !ok {
		panic("missing declaration: " + name)
	}
	if got := show(expr); got != want {
		panic(fmt.Sprintf("%s = %q, want %q", name, got, want))
	}
}

func expectConstInt(pf *parsedFile, name string, env map[string]int64) int64 {
	expr, ok := pf.consts[name]
	if !ok {
		expr, ok = pf.vars[name]
	}
	if !ok {
		panic("missing constant: " + name)
	}
	v := evalInt(expr, env)
	env[name] = v
	return v
}

func expectConstString(pf *parsedFile, name string) string {
	expr, ok := pf.consts[name]
	if !ok {
		panic("missing string constant: " + name)
	}
	return evalString(expr)
}

func containsStmts(pf *parsedFile, fn string, wants ...string) {
	stmts, ok := pf.funcs[fn]
	if !ok {
		panic("missing function: " + fn)
	}
	i := 0
	for _, want := range wants {
		found := false
		for i < len(stmts) {
			if stmts[i] == want {
				i++
				found = true
				break
			}
			i++
		}
		if !found {
			panic(fmt.Sprintf("function %s missing statement: %s", fn, want))
		}
	}
}

func main() {
	if len(os.Args) != 3 || os.Args[1] != revision {
		panic("usage: go run project.go <revision> <ghost-node-dir>")
	}
	dir := os.Args[2]

	// Read and verify SHA-256 digests of every inspected Go source file.
	qsHandshake := readFile(dir, "p2p/qsconn/handshake.go", "cb5ec6a3a948a447f72fc318d3814da2dd2455735f43fe32628766993aa1f556")
	qsConn := readFile(dir, "p2p/qsconn/conn.go", "75452c9acae6976ba3b1f5a355d2129c107cd7f26c56ddadc1a9156218b257ee")
	qsIdentity := readFile(dir, "p2p/qsconn/identity.go", "25a331a5e7ef3a5b486b818185de4c5d802e3ce0d210292089e76a7710f4c2f9")
	qsRecord := readFile(dir, "p2p/qsconn/record.go", "c181053e932940de19ca3c15eeeb635014a95763347ac59f26fbec93f99ccdbf")

	discLimits := readFile(dir, "p2p/qsdisc/limits.go", "7299c493f98dcbf1658c2960b9388984bec2c39376f53f60ba5bdfd1031a2737")
	discPacket := readFile(dir, "p2p/qsdisc/packet.go", "8c5e795feee2cb698a9b03153ef3523851cfc3457e2f57bb277bc75a44256b07")
	discTable := readFile(dir, "p2p/qsdisc/table.go", "857ce0c3181dcfa0e6e10ee402b562a2f0b0dff1e966bfc0158eac0a26a6affc")
	discUDP := readFile(dir, "p2p/qsdisc/udp.go", "fd3c52f0c20064e40e29d94a8a7d05d84db262d902b6aa2dec65efa4ed7a6573")

	peerBan := readFile(dir, "eth/peerban.go", "c238032bfb482b75aa0966b18e6eedc6e50c331313d17aafaa882163dec65d5e")
	handler := readFile(dir, "eth/handler.go", "d5cff2e5f49f75bc5997dee6d12ebe03763250cdee9ca3979ec8b686b33e90e7")
	handlerEth := readFile(dir, "eth/handler_eth.go", "026e3e65e162493d11673f9b5cf81a34c28d68366b686c80e499a07893ba3453")
	peerSet := readFile(dir, "eth/peerset.go", "a28746a23094c45c9e2ca5337c73905834bc1deca8e6fce3a1f6781ab99f4165")
	proofCheck := readFile(dir, "core/txpool/proofcheck.go", "3c9c39c7866abbaf960aa7520ade6e94ef7ef4665663641ca0402d987071fed1")
	proofAdmit := readFile(dir, "params/ghost/proofadmit.go", "1bd85a899e4d31821ba366d8fd9bd57973ef3f6ef038f2420e5b137bbf8e3d3a")

	ghostLimit := readFile(dir, "internal/ethapi/ghostlimit.go", "da3db142482db9115a7b0563c65af9e91bc26651feb3302bbe30382aa499ae85")
	ethAPI := readFile(dir, "internal/ethapi/api.go", "73ae255e0c00c99d80498c5fea028489e6b01c6f785d27d1e0c9735b64bae9b5")
	filterFile := readFile(dir, "eth/filters/filter.go", "d57bdd848b5426d9661ef39fdaeeac40da0bb73cd5d98c95b9aa5e714361683d")
	filterAPI := readFile(dir, "eth/filters/api.go", "7755d8110bda8dcac6a3926b6cfba47e9a1491f061c683a88efd8589720eb5a1")

	// Known standard FIPS-203 / FIPS-204 / RFC-8439 / time.Duration values;
	// every crypto size is also cross-checked directly in Go by record_test.go.
	env := map[string]int64{
		"mlkem.EncapsulationKeySize768": 1184,
		"mlkem.CiphertextSize768":       1088,
		"mldsa44.PublicKeySize":         1312,
		"mldsa44.SignatureSize":         2420,
		"chacha20poly1305.KeySize":      32,
		"chacha20poly1305.NonceSize":    12,
		"chacha20poly1305.Overhead":     16,
		"time.Second":                   1,
		"time.Minute":                   60,
		"time.Hour":                     3600,
	}

	// 1. qsconn constants and AST guard assertions.
	expectExpr(qsIdentity, "PublicKeySize", "mldsa44.PublicKeySize")
	expectExpr(qsIdentity, "SignatureSize", "mldsa44.SignatureSize")
	schemeMLDSA44 := expectConstInt(qsIdentity, "SchemeMLDSA44", env)
	publicKeySize := expectConstInt(qsIdentity, "PublicKeySize", env)
	signatureSize := expectConstInt(qsIdentity, "SignatureSize", env)
	nodeIDTag := expectConstString(qsIdentity, "NodeIDTag")

	expectExpr(qsHandshake, "MLKEMEncapsulationKeySize", "mlkem.EncapsulationKeySize768")
	expectExpr(qsHandshake, "MLKEMCiphertextSize", "mlkem.CiphertextSize768")
	x25519KeySize := expectConstInt(qsHandshake, "X25519KeySize", env)
	mlkemEKSize := expectConstInt(qsHandshake, "MLKEMEncapsulationKeySize", env)
	mlkemCTSize := expectConstInt(qsHandshake, "MLKEMCiphertextSize", env)
	initMsgSize := expectConstInt(qsHandshake, "InitMsgSize", env)
	respMsgSize := expectConstInt(qsHandshake, "RespMsgSize", env)
	authMsgSize := expectConstInt(qsHandshake, "AuthMsgSize", env)
	transcriptTag := expectConstString(qsHandshake, "TranscriptTag")
	keyExchangeTag := expectConstString(qsHandshake, "KeyExchangeTag")
	handshakeContext := expectConstString(qsHandshake, "HandshakeContext")

	recordTag := expectConstString(qsRecord, "RecordTag")
	recordContext := expectConstString(qsRecord, "RecordContext")

	expectExpr(qsConn, "tagSize", "chacha20poly1305.Overhead")
	expectExpr(qsConn, "keySize", "chacha20poly1305.KeySize")
	expectExpr(qsConn, "nonceSize", "chacha20poly1305.NonceSize")
	handshakeTimeoutSec := expectConstInt(qsConn, "DefaultHandshakeTimeout", env)
	defaultMaxMsgSize := expectConstInt(qsConn, "DefaultMaxMessageSize", env)
	headerSize := expectConstInt(qsConn, "headerSize", env)
	codeSize := expectConstInt(qsConn, "codeSize", env)
	tagSize := expectConstInt(qsConn, "tagSize", env)
	keySize := expectConstInt(qsConn, "keySize", env)
	nonceSize := expectConstInt(qsConn, "nonceSize", env)
	initialReadChunk := expectConstInt(qsConn, "initialReadChunk", env)
	maxReadChunk := expectConstInt(qsConn, "maxReadChunk", env)
	rekeyInterval := expectConstInt(qsConn, "rekeyInterval", env)

	containsStmts(qsHandshake, "transcriptHash",
		"return sha3Tagged(TranscriptTag, initX25519, encapKey, respX25519, ciphertext)")
	containsStmts(qsHandshake, "deriveKeys",
		"k := sha3Tagged(KeyExchangeTag, ssMLKEM, ssX25519, transcript[:])",
		"out := sha3.SumSHAKE256(k[:], 2*keySize)",
		"copy(initToResp[:], out[:keySize])",
		"copy(respToInit[:], out[keySize:])",
		"return initToResp, respToInit",
	)
	containsStmts(qsHandshake, "*Conn.Handshake",
		"if c.hsRun { return nil, errHandshakeRun }",
		"c.hsRun = true",
	)
	containsStmts(qsHandshake, "*Conn.initiate",
		"ssX, err := eph.ECDH(theirPub)",
		"if err != nil { return nil, nil, nil, errBadKey }",
		"ssK, err := dk.Decapsulate(ct)",
		"if err != nil { return nil, nil, nil, errBadKey }",
		"th := transcriptHash(ourX, ek, theirX, ct)",
		"kOut, kIn := deriveKeys(ssK, ssX, th)",
		"if err := c.writeAuth(out, key, th); err != nil { return nil, nil, nil, err }",
		"remote, err := c.readAuth(in, th, c.dialDest)",
		"if err != nil { return nil, nil, nil, err }",
	)
	containsStmts(qsHandshake, "*Conn.respond",
		"ek, err := mlkem.NewEncapsulationKey768(ekBytes)",
		"if err != nil { return nil, nil, nil, errBadKey }",
		"ssX, err := eph.ECDH(theirPub)",
		"if err != nil { return nil, nil, nil, errBadKey }",
		"ssK, ct := ek.Encapsulate()",
		"th := transcriptHash(theirX, ekBytes, ourX, ct)",
		"kIn, kOut := deriveKeys(ssK, ssX, th)",
		"remote, err := c.readAuth(in, th, nil)",
		"if err != nil { return nil, nil, nil, err }",
		"if err := c.writeAuth(out, key, th); err != nil { return nil, nil, nil, err }",
	)
	containsStmts(qsHandshake, "*Conn.readAuth",
		"if len(pt) != AuthMsgSize { return nil, errMsgLength }",
		`if scheme != SchemeMLDSA44 { return nil, fmt.Errorf("%w: %#04x", errScheme, scheme) }`,
		`if want != nil && id != *want { return nil, fmt.Errorf("%w: got %v, dialled %v", errWrongNodeID, id, *want) }`,
		"if !mldsa44.Verify(&pub, th[:], []byte(HandshakeContext), sig) { return nil, errSignature }",
	)
	containsStmts(qsConn, "*cipherState.advance",
		"s.counter++",
		"if s.counter >= rekeyInterval { *s = *newCipherState(nextKey(s.key)) }",
	)
	containsStmts(qsConn, "*cipherState.readRecord",
		`if size < minSize || size > maxSize { return nil, 0, fmt.Errorf("%w: %d not in [%d, %d]", errFrameSize, size, minSize, maxSize) }`,
		"if err != nil { return nil, 0, errFrameAuth }",
		"s.advance()",
	)
	containsStmts(qsRecord, "VerifyRecord",
		"if scheme != SchemeMLDSA44 || len(publicKey) != PublicKeySize || len(sig) != SignatureSize { return false }",
		"return mldsa44.Verify(&pub, h[:], []byte(RecordContext), sig)",
	)

	// 2. qsdisc constants and AST guard assertions.
	maxPacketSize := expectConstInt(discLimits, "MaxPacketSize", env)
	bucketSize := expectConstInt(discLimits, "BucketSize", env)
	maxNeighbors := expectConstInt(discLimits, "MaxNeighbors", env)
	maxAmplification := expectConstInt(discLimits, "MaxAmplification", env)
	findnodeSize := expectConstInt(discLimits, "FindnodeSize", env)
	numBuckets := expectConstInt(discLimits, "NumBuckets", env)
	maxReplacements := expectConstInt(discLimits, "MaxReplacements", env)
	bucketIPLimit := expectConstInt(discLimits, "BucketIPLimit", env)
	bucketSubnet := expectConstInt(discLimits, "BucketSubnet", env)
	tableIPLimit := expectConstInt(discLimits, "TableIPLimit", env)
	tableSubnet := expectConstInt(discLimits, "TableSubnet", env)
	provenTimeSec := expectConstInt(discLimits, "ProvenTime", env)
	pingTimeoutSec := expectConstInt(discLimits, "PingTimeout", env)
	maxPendingPings := expectConstInt(discLimits, "MaxPendingPings", env)
	maxRemotePings := expectConstInt(discLimits, "MaxRemotePings", env)
	maxChallengePings := expectConstInt(discLimits, "MaxChallengePings", env)
	maxVerifications := expectConstInt(discLimits, "MaxVerifications", env)
	maxSourceVerifications := expectConstInt(discLimits, "MaxSourceVerifications", env)
	verifySubnet := expectConstInt(discLimits, "VerifySubnet", env)
	verifySubnet6 := expectConstInt(discLimits, "VerifySubnet6", env)
	verifyIntervalSec := expectConstInt(discLimits, "VerifyInterval", env)
	maxVerifyStarts := expectConstInt(discLimits, "MaxVerifyStarts", env)
	maxSourceVerifyStarts := expectConstInt(discLimits, "MaxSourceVerifyStarts", env)
	maxRemoteVerifyStarts := expectConstInt(discLimits, "MaxRemoteVerifyStarts", env)
	maxVerifyRetries := expectConstInt(discLimits, "MaxVerifyRetries", env)
	maxFailed := expectConstInt(discLimits, "MaxFailed", env)
	failedTimeSec := expectConstInt(discLimits, "FailedTime", env)
	sourceRate := expectConstInt(discLimits, "SourceRate", env)
	sourceBurst := expectConstInt(discLimits, "SourceBurst", env)
	cookieReserve := expectConstInt(discLimits, "CookieReserve", env)
	maxSources := expectConstInt(discLimits, "MaxSources", env)
	lookupAlpha := expectConstInt(discLimits, "LookupAlpha", env)
	lookupResults := expectConstInt(discLimits, "LookupResults", env)
	maxRevalidateFails := expectConstInt(discLimits, "MaxRevalidateFails", env)

	pingPacket := expectConstInt(discPacket, "PingPacket", env)
	pongPacket := expectConstInt(discPacket, "PongPacket", env)
	findnodePacket := expectConstInt(discPacket, "FindnodePacket", env)
	neighborsPacket := expectConstInt(discPacket, "NeighborsPacket", env)
	tokenSize := expectConstInt(discPacket, "TokenSize", env)
	cookieSize := expectConstInt(discPacket, "CookieSize", env)

	hashBits := expectConstInt(discTable, "hashBits", env)
	bucketMinDistance := expectConstInt(discTable, "bucketMinDistance", env)

	containsStmts(discPacket, "encodePacket",
		"if len(b) > MaxPacketSize { return nil, errPacketTooLarge }",
	)
	containsStmts(discPacket, "Decode",
		"if len(b) > MaxPacketSize { return nil, errPacketTooLarge }",
		"if len(b) == 0 { return nil, errPacketEmpty }",
	)
	containsStmts(discTable, "*table.bucket",
		"d := enode.LogDist(t.self, id)",
		"if d <= bucketMinDistance { return t.buckets[0] }",
		"return t.buckets[d-bucketMinDistance-1]",
	)
	containsStmts(discTable, "*table.add",
		"if n.ID == t.self { return false }",
	)
	containsStmts(discTable, "*table.promote",
		"if len(b.replacements) == 0 || len(b.entries) >= BucketSize { return }",
	)
	containsStmts(discTable, "*table.checkFailed",
		"if n.fails < MaxRevalidateFails { return false }",
	)
	containsStmts(discUDP, "*UDP.handlePacket",
		"if len(b) > MaxPacketSize { return }",
	)
	containsStmts(discUDP, "*UDP.handleFindnode",
		"if !proven { return }",
		"nodes := u.tab.closest(enode.ID(p.Target), MaxNeighbors)",
	)
	containsStmts(discUDP, "*UDP.mayStartLocked",
		"if at, ok := u.starts[key]; ok && now.Sub(at) < VerifyInterval { return errTooSoon }",
		"if u.startList.Len() >= MaxVerifyStarts { return errTooManyStarts }",
		"if remote && u.rmtStarts >= MaxRemoteVerifyStarts { return errTooManyStarts }",
		"if u.srcStarts[source] >= MaxSourceVerifyStarts { return errSourceStarts }",
	)
	containsStmts(discUDP, "*UDP.startPing",
		"if len(u.pings) >= MaxPendingPings || (remote && u.remotePings >= MaxRemotePings) || (challenge && u.challengePings >= MaxChallengePings) { u.mu.Unlock() return errTooManyPings }",
	)

	// 3. PeerBan & Handler constants and AST guard assertions.
	peerBanSigStrikes := expectConstInt(peerBan, "peerBanSigStrikes", env)
	peerBanWindowSec := expectConstInt(peerBan, "peerBanWindow", env)
	peerBanDurationSec := expectConstInt(peerBan, "peerBanDuration", env)
	peerBanMaxDurationSec := expectConstInt(peerBan, "peerBanMaxDuration", env)
	sigBudgetPeers := expectConstInt(handler, "sigBudgetPeers", env)
	proofFailLimit := expectConstInt(proofAdmit, "ProofFailLimit", env)
	proofPeerBudget := expectConstInt(proofAdmit, "ProofPeerBudget", env)
	accountTxMaxBytes := expectConstInt(proofAdmit, "AccountTxMaxBytes", env)
	proofTxMaxBytes := expectConstInt(proofAdmit, "ProofTxMaxBytes", env)

	containsStmts(peerBan, "*peerBanTracker.RecordInvalidSig",
		`for _, key := range keys { if key == "" { continue } entry := b.entryLocked(key) if !entry.lastStrike.IsZero() && now.Sub(entry.lastStrike) > peerBanWindow && !now.Before(entry.bannedUntil) { entry.strikes = 0 } entry.strikes++ entry.lastStrike = now if entry.strikes >= peerBanSigStrikes { b.applyBanLocked(entry, now) banned = true } }`,
	)
	containsStmts(peerBan, "*peerBanTracker.RecordProofDrop",
		`for _, key := range keys { if key == "" { continue } entry := b.entryLocked(key) entry.lastStrike = now b.applyBanLocked(entry, now) }`,
	)
	containsStmts(handlerEth, "peerSubnet",
		`if addr.IsLoopback() { return "" }`,
	)
	containsStmts(handler, "*handler.runEthPeer",
		"snap, err := h.peers.waitSnapExtension(peer)",
		`if !peer.Peer.Info().Network.Trusted && h.peerBans.IsBanned(peer.ID(), peerSubnet(peer)) { peer.Log().Debug("Refusing banned Ethereum peer", "peer", peer.ID()) return p2p.DiscUselessPeer }`,
	)
	containsStmts(peerSet, "*peerSet.registerSnapExtension",
		`if !peer.RunningCap(eth.ProtocolName, eth.ProtocolVersions) { return fmt.Errorf("%w: have %v", errSnapWithoutEth, peer.Caps()) }`,
	)
	containsStmts(proofCheck, "ProofCharged",
		"return errors.Is(err, ErrProofFailed) || errors.Is(err, ErrProofTxOversized)",
	)
	containsStmts(proofCheck, "*ProofGate.Check",
		`switch { case err == nil: g.mu.Lock() g.passed.Add(hash, struct{}{}) g.mu.Unlock() return nil case errors.Is(err, ghostpriv.ErrNoVerifier), errors.Is(err, ghostpriv.ErrStatementUnsupported), errors.Is(err, ghostpriv.ErrPreimageDomain), errors.Is(err, ghostpriv.ErrVerifierPanic): return fmt.Errorf("%w: %w", ErrProofUnsupported, err) }`,
	)
	containsStmts(proofCheck, "*ProofPeers.Fail",
		"b.failed++",
		"return b.failed >= ghost.ProofFailLimit",
	)
	// Confirm handler applies drop (RecordProofDrop) with precedence over failed (RecordInvalidSig).
	containsStmts(handler, "*handler.addTxsFromPeer",
		`if failed || drop { var subnet string if ep := h.peers.peer(peer); ep != nil { subnet = peerSubnet(ep.Peer) } if drop { h.peerBans.RecordProofDrop(peer, subnet) log.Debug("Banning peer at the failed proof limit", "peer", peer, "limit", ghost.ProofFailLimit) } else if failed { if h.peerBans.RecordInvalidSig(peer, subnet) { log.Debug("Banning peer for repeated invalid transaction signatures", "peer", peer) } else { log.Debug("Dropping peer for a failed transaction signature", "peer", peer) } } h.sigDropPeer(peer) }`,
	)
	expectExpr(ghostLimit, "ghostReads", "newGhostReadLimiter(ghostReadUnits, ghostReadRate, ghostReadBurst, ghostReadWait, ghostReadSources, nil)")
	expectExpr(ghostLimit, "ghostRestoreReads", "newGhostReadLimiter(ghostRestoreUnits, ghostRestoreRate, ghostRestoreBurst, ghostReadWait, ghostReadSources, nil)")
	containsStmts(filterFile, "*Filter.Logs",
		"if f.maxBlockRange > 0 && f.end >= f.begin && f.end-f.begin >= f.maxBlockRange { return nil, errExceedMaxBlockRange }",
	)

	// 4. RPC Limits constants and AST guard assertions.
	ghostReadUnits := expectConstInt(ghostLimit, "ghostReadUnits", env)
	ghostReadRate := expectConstInt(ghostLimit, "ghostReadRate", env)
	ghostReadBurst := expectConstInt(ghostLimit, "ghostReadBurst", env)
	ghostReadWaitSec := expectConstInt(ghostLimit, "ghostReadWait", env)
	ghostReadSources := expectConstInt(ghostLimit, "ghostReadSources", env)
	ghostRestoreUnits := expectConstInt(ghostLimit, "ghostRestoreUnits", env)
	ghostRestoreRate := expectConstInt(ghostLimit, "ghostRestoreRate", env)
	ghostRestoreBurst := expectConstInt(ghostLimit, "ghostRestoreBurst", env)
	ethReadUnits := expectConstInt(ghostLimit, "ethReadUnits", env)
	ethReadRate := expectConstInt(ghostLimit, "ethReadRate", env)
	ethReadBurst := expectConstInt(ghostLimit, "ethReadBurst", env)

	maxTopics := expectConstInt(filterAPI, "maxTopics", env)
	maxSubTopics := expectConstInt(filterAPI, "maxSubTopics", env)
	maxAddresses := expectConstInt(filterAPI, "maxAddresses", env)
	maxLogBlockRange := expectConstInt(filterAPI, "maxLogBlockRange", env)
	maxLogResults := expectConstInt(filterAPI, "maxLogResults", env)
	maxActiveFilters := expectConstInt(filterAPI, "maxActiveFilters", env)

	containsStmts(ghostLimit, "*limitError.ErrorCode", "return -32005")
	containsStmts(ghostLimit, "AcquireEthRead", "return ethReads.acquire(ctx, cost)")
	containsStmts(ethAPI, "*BlockChainAPI.GetProof", "release, err := ethReads.acquire(ctx, 2)")
	containsStmts(ethAPI, "*BlockChainAPI.GetBlockReceipts", "release, err := ethReads.acquire(ctx, 1)")
	containsStmts(ethAPI, "*BlockChainAPI.Call", "release, err := ethReads.acquire(ctx, 4)")
	containsStmts(ethAPI, "*BlockChainAPI.EstimateGas", "release, err := ethReads.acquire(ctx, 6)")
	containsStmts(ethAPI, "*BlockChainAPI.CreateAccessList", "release, err := ethReads.acquire(ctx, 6)")
	containsStmts(filterAPI, "*FilterAPI.GetLogs", "release, err := ethapi.AcquireEthRead(ctx, 4)")
	containsStmts(filterAPI, "*FilterAPI.GetFilterLogs", "release, err := ethapi.AcquireEthRead(ctx, 4)")
	containsStmts(filterAPI, "*FilterAPI.NewFilter",
		"if len(api.filters) >= maxActiveFilters { api.filtersMu.Unlock() return \"\", errExceedMaxFilters }",
	)
	containsStmts(filterAPI, "*FilterAPI.NewBlockFilter",
		"if len(api.filters) >= maxActiveFilters { api.filtersMu.Unlock() return \"\", errExceedMaxFilters }",
	)
	containsStmts(filterAPI, "*FilterAPI.NewSideBlockFilter",
		"if len(api.filters) >= maxActiveFilters { api.filtersMu.Unlock() return \"\", errExceedMaxFilters }",
	)
	containsStmts(filterAPI, "*FilterAPI.NewPendingTransactionFilter",
		"if len(api.filters) >= maxActiveFilters { api.filtersMu.Unlock() return \"\", errExceedMaxFilters }",
	)
	containsStmts(filterFile, "*Filter.Logs",
		"if f.maxBlockRange > 0 && f.end >= f.begin && f.end-f.begin >= f.maxBlockRange { return nil, errExceedMaxBlockRange }",
	)

	fmt.Printf(`/- Projected by project.go from the pinned ghost-node sources (%s). -/
namespace Ghost.P2P

-- Quantum-safe transport (p2p/qsconn)
def schemeMLDSA44 : Nat := %d
def publicKeySize : Nat := %d
def signatureSize : Nat := %d
def x25519KeySize : Nat := %d
def mlkemEncapsulationKeySize : Nat := %d
def mlkemCiphertextSize : Nat := %d
def initMsgSize : Nat := %d
def respMsgSize : Nat := %d
def authMsgSize : Nat := %d

def transcriptTag : String := %q
def keyExchangeTag : String := %q
def handshakeContext : String := %q
def nodeIDTag : String := %q
def recordTag : String := %q
def recordContext : String := %q

def defaultHandshakeTimeoutSec : Nat := %d
def defaultMaxMessageSize : Nat := %d
def headerSize : Nat := %d
def codeSize : Nat := %d
def tagSize : Nat := %d
def keySize : Nat := %d
def nonceSize : Nat := %d
def initialReadChunk : Nat := %d
def maxReadChunk : Nat := %d
def rekeyInterval : Nat := %d

-- Quantum-safe discovery (p2p/qsdisc)
def maxPacketSize : Nat := %d
def maxNeighbors : Nat := %d
def maxAmplification : Nat := %d
def findnodeSize : Nat := %d
def numBuckets : Nat := %d
def bucketSize : Nat := %d
def maxReplacements : Nat := %d
def bucketIPLimit : Nat := %d
def bucketSubnet : Nat := %d
def tableIPLimit : Nat := %d
def tableSubnet : Nat := %d
def provenTimeSec : Nat := %d
def pingTimeoutSec : Nat := %d
def maxPendingPings : Nat := %d
def maxRemotePings : Nat := %d
def maxChallengePings : Nat := %d
def maxVerifications : Nat := %d
def maxSourceVerifications : Nat := %d
def verifySubnet : Nat := %d
def verifySubnet6 : Nat := %d
def verifyIntervalSec : Nat := %d
def maxVerifyStarts : Nat := %d
def maxSourceVerifyStarts : Nat := %d
def maxRemoteVerifyStarts : Nat := %d
def maxVerifyRetries : Nat := %d
def maxFailed : Nat := %d
def failedTimeSec : Nat := %d
def sourceRate : Nat := %d
def sourceBurst : Nat := %d
def cookieReserve : Nat := %d
def maxSources : Nat := %d
def lookupAlpha : Nat := %d
def lookupResults : Nat := %d
def maxRevalidateFails : Nat := %d

def pingPacket : Nat := %d
def pongPacket : Nat := %d
def findnodePacket : Nat := %d
def neighborsPacket : Nat := %d
def tokenSize : Nat := %d
def cookieSize : Nat := %d
def hashBits : Nat := %d
def bucketMinDistance : Nat := %d

-- Peer ban tracker and handler limits (eth/peerban.go, eth/handler.go, params/ghost/proofadmit.go)
def peerBanSigStrikes : Nat := %d
def peerBanWindowSec : Nat := %d
def peerBanDurationSec : Nat := %d
def peerBanMaxDurationSec : Nat := %d
def sigBudgetPeers : Nat := %d
def proofFailLimit : Nat := %d
def proofPeerBudget : Nat := %d
def accountTxMaxBytes : Nat := %d
def proofTxMaxBytes : Nat := %d

-- Public RPC limits (internal/ethapi/ghostlimit.go, internal/ethapi/api.go, eth/filters/)
def ghostReadUnits : Nat := %d
def ghostReadRate : Nat := %d
def ghostReadBurst : Nat := %d
def ghostReadWaitSec : Nat := %d
def ghostReadSources : Nat := %d
def ghostRestoreUnits : Nat := %d
def ghostRestoreRate : Nat := %d
def ghostRestoreBurst : Nat := %d
def ethReadUnits : Nat := %d
def ethReadRate : Nat := %d
def ethReadBurst : Nat := %d

def ethCostGetBlockReceipts : Nat := 1
def ethCostGetProof : Nat := 2
def ethCostCall : Nat := 4
def ethCostGetLogs : Nat := 4
def ethCostGetFilterLogs : Nat := 4
def ethCostEstimateGas : Nat := 6
def ethCostCreateAccessList : Nat := 6

def maxTopics : Nat := %d
def maxSubTopics : Nat := %d
def maxAddresses : Nat := %d
def maxLogBlockRange : Nat := %d
def maxLogResults : Nat := %d
def maxActiveFilters : Nat := %d

end Ghost.P2P
`,
		revision[:8],
		schemeMLDSA44, publicKeySize, signatureSize,
		x25519KeySize, mlkemEKSize, mlkemCTSize,
		initMsgSize, respMsgSize, authMsgSize,
		transcriptTag, keyExchangeTag, handshakeContext, nodeIDTag, recordTag, recordContext,
		handshakeTimeoutSec, defaultMaxMsgSize, headerSize, codeSize, tagSize, keySize, nonceSize,
		initialReadChunk, maxReadChunk, rekeyInterval,
		maxPacketSize, maxNeighbors, maxAmplification, findnodeSize,
		numBuckets, bucketSize, maxReplacements,
		bucketIPLimit, bucketSubnet, tableIPLimit, tableSubnet,
		provenTimeSec, pingTimeoutSec, maxPendingPings, maxRemotePings, maxChallengePings,
		maxVerifications, maxSourceVerifications, verifySubnet, verifySubnet6,
		verifyIntervalSec, maxVerifyStarts, maxSourceVerifyStarts, maxRemoteVerifyStarts,
		maxVerifyRetries, maxFailed, failedTimeSec,
		sourceRate, sourceBurst, cookieReserve, maxSources,
		lookupAlpha, lookupResults, maxRevalidateFails,
		pingPacket, pongPacket, findnodePacket, neighborsPacket, tokenSize, cookieSize,
		hashBits, bucketMinDistance,
		peerBanSigStrikes, peerBanWindowSec, peerBanDurationSec, peerBanMaxDurationSec,
		sigBudgetPeers, proofFailLimit, proofPeerBudget, accountTxMaxBytes, proofTxMaxBytes,
		ghostReadUnits, ghostReadRate, ghostReadBurst, ghostReadWaitSec, ghostReadSources,
		ghostRestoreUnits, ghostRestoreRate, ghostRestoreBurst,
		ethReadUnits, ethReadRate, ethReadBurst,
		maxTopics, maxSubTopics, maxAddresses, maxLogBlockRange, maxLogResults, maxActiveFilters,
	)
}
