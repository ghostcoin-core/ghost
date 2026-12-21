// Only the fixed synthetic node fixtures are read here. Never export a
// witness from a wallet, a live network or an arbitrary prover input.
use crate::schedule::{Assignment, execute};
use crate::{
    ChainParams, CoinRevealV2Request, DataRevealRequest, NOTE_V3_BYTES, REMAINDER_TAG_BYTES,
    SaltedCoinOpening, SaltedCoinRemainder, SaltedDataOpening, amount_value, amount_word,
};

fn path(tree: Tree, sibling: Option<[u8; 32]>) -> [[u8; 32]; TREE_DEPTH] {
    let mut p = [[0; 32]; TREE_DEPTH];
    let mut empty = empty_leaf();
    for (i, s) in p.iter_mut().enumerate() {
        *s = empty;
        empty = tree_node(tree, i as u8, &empty, &empty);
    }
    if let Some(s) = sibling {
        p[0] = s;
    }
    p
}

fn coin(seed: u8, value: u128) -> SaltedCoinRemainder {
    SaltedCoinRemainder {
        s: [seed; 32],
        r: [seed + 1; 32],
        b: [seed + 2; 32],
        salt: [seed + 3; SALT_BYTES],
        v: amount_word(value),
    }
}

fn payment(params: &ChainParams, case: usize, root: [u8; 32], fee: [u8; 32]) -> Assignment {
    const VALUE: u128 = 1_000_000_000_000_000_000;
    let charge = amount_value(&fee).unwrap();
    let i = case % 3;
    let seed = [0x31, 0x41, 0x51][i];
    let out = [0, VALUE / 2, VALUE - charge][i];
    let left = VALUE - charge - out;
    let mut source = coin(0x21, VALUE);
    let mut sibling = None;
    let (amount, nonce, balance) = if case < 3 {
        (out, seed, left)
    } else {
        let f = coin_fingerprint_v2(&source.s, &source.r, &source.b, &source.salt, &EMPTY_RULE);
        sibling = Some(coin_commitment_v2(&f, &source.v));
        source = coin(seed, left);
        (left - charge, seed + 4, 0)
    };
    let opening = SaltedCoinOpening {
        s: source.s,
        r: source.r,
        b: source.b,
        salt: source.salt,
        v: source.v,
        position: u32::from(sibling.is_some()),
        path: path(Tree::Coin, sibling),
    };
    let query = CoinRevealV2Request {
        root,
        recipient: if amount == 0 { [0; 20] } else { [0x11; 20] },
        out: amount_word(amount),
        fee,
        remainder_note: [nonce; NOTE_V3_BYTES],
        remainder_tag: [nonce; REMAINDER_TAG_BYTES],
    };
    crate::reveal_v2::observed_trace(params, &opening, &coin(nonce, balance), &query)
}

fn item(seed: u8, content: &[u8]) -> SaltedDataOpening {
    SaltedDataOpening {
        s: [seed; 32],
        r: [seed + 1; 32],
        b: [seed + 2; 32],
        salt: [seed + 3; SALT_BYTES],
        cf: tagged(
            "ghost/test-data-lifecycle/content-fingerprint/v1",
            &[&(content.len() as u64).to_be_bytes(), content],
        ),
        position: 0,
        path: path(Tree::Data, None),
    }
}

fn discharge(params: &ChainParams, release: bool, root: [u8; 32], fee: [u8; 32]) -> Assignment {
    let a = item(0x31, b"synthetic data lifecycle content A, example only");
    let f = data_fingerprint_v2(&a.s, &a.r, &a.b, &a.salt, &a.cf, &EMPTY_RULE);
    let b = SaltedDataOpening {
        position: 1,
        path: path(Tree::Data, Some(data_commitment_v2(&f))),
        ..item(0x41, b"synthetic data lifecycle content B, example only")
    };
    let mut party = [0; 32];
    if release {
        party[12..].fill(0x9d);
    }
    let query = DataRevealRequest {
        root,
        party,
        fee,
        rule: EMPTY_RULE,
        purpose: if release {
            DataPurpose::Reveal
        } else {
            DataPurpose::Revoke
        },
    };
    crate::data::observed_trace(params, &b, &query)
}

fn parse(s: &str, n: usize) -> Vec<u8> {
    assert_eq!(s.len(), 2 * n);
    (0..n)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

// A sequence of bytes packed into a Lean Nat. Byte zero is the low
// octet. The Lean definitions still read amounts in big-endian order.
fn emit(text: &mut String, name: &str, bytes: &[u8]) {
    assert!(!bytes.is_empty());
    write!(text, "  {name} := 0x").unwrap();
    for b in bytes.iter().rev() {
        write!(text, "{b:02x}").unwrap();
    }
    text.push('\n');
}

// A single transaction at index zero goes under the RLP key 0x80.
// Its compact leaf path is [0x20, 0x80]. Build that leaf independently
// and require agreement with the synthetic header's receipts root.
// The kernel separately checks the receipt body and both length fields.
fn receipt(text: &mut String, id: &str, name: &str, coin: bool, line: &str) {
    let cols: Vec<_> = line.split_whitespace().collect();
    assert_eq!(cols.len(), 3);
    assert_eq!(cols[0], id);
    let root = parse(cols[1], 32);
    let raw = parse(cols[2], if coin { 839 } else { 384 });
    let n = u16::try_from(raw.len()).unwrap();
    let mut leaf = vec![0xf9];
    leaf.extend_from_slice(&(n + 6).to_be_bytes());
    leaf.extend_from_slice(&[0x82, 0x20, 0x80, 0xb9]);
    leaf.extend_from_slice(&n.to_be_bytes());
    leaf.extend_from_slice(&raw);
    assert_eq!(keccak256(&leaf), root.as_slice());
    let tag = if coin {
        "ghost/reveal-receipt/v1"
    } else {
        "ghost/data-reveal-receipt/v1"
    };
    let topic = keccak256(&tag_bytes(tag));
    writeln!(text, "\ndef {name}Receipt : ReceiptBytes where").unwrap();
    emit(text, "raw", &raw);
    emit(text, "bloom", &raw[13..269]);
    emit(text, "topic", &topic);
    emit(text, "input", &leaf);
    emit(text, "root", &root);
}

// Each row records a node hash and the exact serialized node fetched
// at that hash. The Lean check verifies the links, key and terminal value.
// The flat public captures contain the full deposit data and log. The
// log includes the recorded location, leaf, note, salt and coin amount.
fn deposits(text: &mut String) {
    let mut rows = include_str!("node-deposits.txt").lines();
    for (id, name) in [
        ("coin", "coinOrigin"),
        ("data0", "dataPrior"),
        ("data1", "dataOrigin"),
    ] {
        let fields: Vec<_> = rows.next().unwrap().split_whitespace().collect();
        assert_eq!(fields.len(), 8);
        assert_eq!(fields[0], id);
        let coin = id == "coin";
        let data = parse(fields[1], 446);
        let value = parse(fields[2], 32);
        let emitter = parse(fields[3], 20);
        let topic = parse(fields[4], 32);
        let log = parse(fields[5], if coin { 468 } else { 436 });
        let root = parse(fields[6], 32);
        let entry = parse(fields[7], 20);
        let f = data[2..34].try_into().unwrap();
        let (leaf, tag) = if coin {
            (
                coin_commitment_v2(&f, value.as_slice().try_into().unwrap()),
                "ghost/commit-receipt/v1",
            )
        } else {
            (data_commitment_v2(&f), "ghost/data-commit-receipt/v1")
        };
        assert_eq!(leaf, &log[8..40]);
        assert_eq!(keccak256(&tag_bytes(tag)), topic.as_slice());
        writeln!(text, "\ndef {name} : DepositBytes where").unwrap();
        emit(text, "payload", &data);
        emit(text, "amountWord", &value);
        emit(text, "emitter", &emitter);
        emit(text, "topic", &topic);
        emit(text, "logData", &log);
        emit(text, "root", &root);
        emit(text, "entry", &entry);
    }
    assert!(rows.next().is_none());
}

fn mixed_path(text: &mut String) {
    let mut lines = include_str!("node-path.txt").lines();
    for (i, width) in [115, 115, 391].into_iter().enumerate() {
        let cols: Vec<_> = lines.next().unwrap().split_whitespace().collect();
        assert_eq!(cols.len(), 2);
        let hash = parse(cols[0], 32);
        let raw = parse(cols[1], width);
        assert_eq!(keccak256(&raw), hash.as_slice());
        for (field, value) in [("Hash", hash), ("Bytes", raw)] {
            write!(text, "\ndef path{i}{field} : Nat := 0x").unwrap();
            for b in value.iter().rev() {
                write!(text, "{b:02x}").unwrap();
            }
            text.push('\n');
        }
    }
    assert!(lines.next().is_none());
}

pub(super) fn write(path: &std::path::Path, columns: &KeccakCols<usize>) {
    let mut text = String::from("import Sample\n\nnamespace Ghost.Opening.Samples\n");
    let mut lines = include_str!("node-cases.txt").lines();
    let mut logs = include_str!("node-receipts.txt").lines();
    for (i, (id, name)) in [
        ("claim", "claimCase"),
        ("partial", "partCase"),
        ("full", "fullCase"),
        ("claim-change", "claimChange"),
        ("partial-change", "partChange"),
        ("release", "releaseCase"),
        ("revoke", "revokeCase"),
    ]
    .into_iter()
    .enumerate()
    {
        let coin = i < 5;
        let parts: Vec<_> = lines.next().unwrap().split_whitespace().collect();
        assert_eq!(parts.len(), 4);
        assert_eq!(parts[0], id);
        let network = parse(parts[1], 40);
        let header = parse(parts[2], 191);
        let trailer = parse(parts[3], if coin { 396 } else { 156 });
        let params = ChainParams {
            chain_id: network[..8].try_into().unwrap(),
            version: header[1..3].try_into().unwrap(),
            domain: network[8..].try_into().unwrap(),
        };
        let root = header[43..75].try_into().unwrap();
        let fee = header[159..191].try_into().unwrap();
        let (air, a, f, m) = if coin {
            (
                Statement::CoinRevealV2.air(),
                payment(&params, i, root, fee),
                72,
                912,
            )
        } else {
            (
                Statement::SaltedDataReveal.air(),
                discharge(&params, i == 5, root, fee),
                0,
                840,
            )
        };
        let ex = execute(&air.schedule, &a);
        let matrix = air.generate_trace(&ex, &a);
        let public: Vec<F> = a.public.iter().copied().map(F::from_u8).collect();
        p3_air::check_constraints(&air, &matrix, &public);

        let cell = |r: usize, c: usize| matrix.values[r * air.width() + c].as_canonical_u32();
        let block = |r| {
            (0..RATE_BYTES)
                .map(|j| {
                    (0..8).fold(0u8, |v, k| {
                        let b = cell(r, BITS + 8 * j + k);
                        assert!(b < 2);
                        v | ((b as u8) << k)
                    })
                })
                .collect::<Vec<_>>()
        };
        // All rows of the projected carried columns have the same value.
        let mut carried = Vec::new();
        for c in CARRY..CARRY + if coin { 102 } else { 80 } {
            let v = cell(0, c);
            assert!((1..air.height()).all(|r| cell(r, c) == v));
            carried.extend_from_slice(&u16::try_from(v).unwrap().to_le_bytes());
        }
        // Save the first block, last digest and direction of each
        // permutation observed by the opening and membership equations.
        let mut blocks = vec![0; f / NUM_ROUNDS * RATE_BYTES];
        let mut digests = vec![0; f / NUM_ROUNDS * 32];
        let mut directions = 0u64;
        let stop = (air.perms.len() - 1) * NUM_ROUNDS;
        for r in (f..=stop).step_by(NUM_ROUNDS) {
            let dir = cell(r, DIR);
            assert!(dir < 2);
            directions |= u64::from(dir) << (r / NUM_ROUNDS);
            blocks.extend(block(r));
            for j in 0..16 {
                let v = cell(r + NUM_ROUNDS - 1, out(columns, j));
                digests.extend_from_slice(&u16::try_from(v).unwrap().to_le_bytes());
            }
        }
        let dig = |r: usize| &digests[32 * (r / NUM_ROUNDS)..][..32];
        let hash = |r: usize, n: usize| keccak256(&blocks[RATE_BYTES * (r / NUM_ROUNDS)..][..n]);
        for first in [f, 936].into_iter().take(if coin { 2 } else { 1 }) {
            assert_eq!(hash(first, 204), dig(first + NUM_ROUNDS));
            assert_eq!(
                hash(first + 2 * NUM_ROUNDS, 91),
                dig(first + 2 * NUM_ROUNDS)
            );
        }
        for r in ((f + 3 * NUM_ROUNDS)..m).step_by(NUM_ROUNDS) {
            assert_eq!(hash(r, 89), dig(r));
        }
        let bound = if coin {
            Binding::CoinRevealV2
        } else {
            Binding::DataReveal
        };
        let start = if coin { 1008 } else { 864 };
        let output = bound.fields_len();
        let mut msg = tag_bytes(bound.tag());
        msg.extend_from_slice(&a.public[..output]);
        assert_eq!(
            msg,
            &blocks[RATE_BYTES * (start / NUM_ROUNDS)..][..msg.len()]
        );
        assert_eq!(keccak256(&msg), dig(stop));
        assert_eq!(dig(stop), &a.public[output..]);
        let observed = dig(m);
        let mut preimage = tag_bytes(if coin {
            TAG_COIN_MARKER_V2
        } else {
            TAG_DATA_MARKER_V2
        });
        preimage.extend(a.carried[..80].iter().map(|&v| u8::try_from(v).unwrap()));
        let result = keccak256(&preimage);
        assert_eq!(observed, result);
        assert_eq!(result, header[11..43]);
        assert_eq!(result, a.public[79..111]);
        writeln!(text, "\ndef {name} : Sample where").unwrap();
        emit(&mut text, "network", &network);
        emit(&mut text, "header", &header);
        emit(&mut text, "trailer", &trailer);
        emit(&mut text, "values", &a.public);
        emit(&mut text, "blocks", &blocks);
        emit(&mut text, "digests", &digests);
        emit(&mut text, "directions", &directions.to_le_bytes());
        emit(&mut text, "carried", &carried);
        emit(&mut text, "message", &preimage);
        emit(&mut text, "result", &result);
        receipt(&mut text, id, name, coin, logs.next().unwrap());
    }
    assert!(lines.next().is_none());
    assert!(logs.next().is_none());
    deposits(&mut text);
    mixed_path(&mut text);
    text.push_str("\nend Ghost.Opening.Samples\n");
    std::fs::write(path, text).unwrap();
}
