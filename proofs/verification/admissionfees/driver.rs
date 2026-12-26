//! Offline synthetic tails only. The fixture supplies checked metadata,
//! never a network, block producer, key or actual hash.
include!("header.rs");
include!("native.rs");
include!("fixture.rs");

fn keccak256(_: &[u8]) -> [u8; 32] {
    [42; 32]
}

#[derive(Debug, PartialEq, Eq)]
pub enum DataError {
    Fee,
    FeeHeader,
    FeeRange,
    FeeWindow,
    FeeCover,
}

#[derive(Debug, PartialEq, Eq)]
pub enum CoinSpendError {
    FeeHeader,
    FeeRange,
    FeeWindow,
    FeeCover,
}

struct CheckedTail {
    tip_height: u64,
    leaf_count: u64,
    headers: Vec<Vec<u8>>,
}

pub struct ProvenChain {
    tail: CheckedTail,
}

fn uint(n: u128) -> Vec<u8> {
    n.to_be_bytes()
        .into_iter()
        .skip_while(|b| *b == 0)
        .collect()
}

fn chain(tip: u64, prices: &[u128], limit: u64, used: u64, wide: Option<usize>) -> ProvenChain {
    let count = tip.checked_add(1).unwrap_or(0);
    let start = count - prices.len() as u64;
    let mut headers = Vec::new();
    for (i, price) in prices.iter().enumerate() {
        let mut vs = fields();
        vs[8] = uint(u128::from(start + i as u64));
        vs[9] = uint(u128::from(limit));
        vs[10] = uint(u128::from(used));
        let wide = wide == Some(i);
        vs[15] = if wide { vec![1; 17] } else { uint(*price) };
        let raw = packet(&vs);
        assert!(execution_roots(&raw).is_ok());
        let parsed = ParsedHeader::parse(&raw).unwrap();
        assert_eq!(parsed.bytes, raw);
        assert_eq!(parsed.fields().number, start + i as u64);
        assert_eq!(fee_fields(&raw), (!wide).then_some((limit, used, *price)));
        headers.push(raw);
    }
    ProvenChain {
        tail: CheckedTail {
            tip_height: tip,
            leaf_count: count,
            headers,
        },
    }
}

fn answer(value: Result<Amount, FeeError>) -> String {
    match value {
        Ok(n) => format!(".fee {}", n.wei()),
        Err(e) => format!(".failed .{}", format!("{e:?}").to_lowercase()),
    }
}

fn coin_error(e: FeeError) -> CoinSpendError {
    match e {
        FeeError::Amount | FeeError::Range => CoinSpendError::FeeRange,
        FeeError::Cover => CoinSpendError::FeeCover,
        FeeError::Header => CoinSpendError::FeeHeader,
        FeeError::Window => CoinSpendError::FeeWindow,
    }
}

fn data_error(e: FeeError) -> DataError {
    match e {
        FeeError::Amount => DataError::Fee,
        FeeError::Range => DataError::FeeRange,
        FeeError::Cover => DataError::FeeCover,
        FeeError::Header => DataError::FeeHeader,
        FeeError::Window => DataError::FeeWindow,
    }
}

fn responses(c: &ProvenChain, k: FeeClass, paid: Amount) -> String {
    let offer = k.quote(c, None);
    let result = k.quote(c, Some(paid.wei()));
    match k {
        FeeClass::Coin => {
            assert_eq!(c.coin_reveal_fee(), offer.map_err(coin_error));
            assert_eq!(
                c.check_coin_reveal_fee(paid),
                result.map(|_| ()).map_err(coin_error)
            );
        }
        FeeClass::Data => {
            assert_eq!(c.data_reveal_fee(), offer.map_err(data_error));
            assert_eq!(c.data_fee(Some(paid.wei())), result.map_err(data_error));
            assert_eq!(
                c.check_data_reveal_fee(paid),
                result.map(|_| ()).map_err(data_error)
            );
        }
    }
    format!("⟨{},{},{}⟩", answer(offer), paid.wei(), answer(result))
}

#[derive(Clone, Copy)]
enum Source {
    Before(usize),
    Fixed(u128),
}

fn main() {
    use Source::*;
    for e in [
        FeeError::Amount,
        FeeError::Header,
        FeeError::Range,
        FeeError::Window,
        FeeError::Cover,
    ] {
        assert_eq!(CoinSpendError::from(e), coin_error(e));
        assert_eq!(DataError::from(e), data_error(e));
    }
    let sample = std::env::args().nth(1).unwrap() == "sample";
    let r = 1_000_000_000;
    let flat = |tip, prices: &[u128]| chain(tip, prices, 30_000_000, 15_000_000, None);
    let mut cases = vec![
        // Current, adjacent, expired, and returning references.
        (flat(0, &[r]), Fixed(0)),
        (flat(1, &[r, r]), Before(0)),
        (flat(3, &[r, r, r, r + 100]), Before(0)),
        (flat(6, &[r, r, r, r, r + 100, r + 102, r + 202]), Before(0)),
        (flat(7, &[r + 100, r, r, r + 200]), Before(0)),
        (flat(11, &[r + 50, r, r, r]), Before(0)),
        // Divergence at the same height, changed cover and missing refs.
        (flat(1, &[r + 1, r]), Before(0)),
        (flat(3, &[r, r, r, 1_237_555_001]), Before(0)),
        (flat(3, &[r, r, r, 1_237_555_002]), Before(0)),
        (flat(6, &[r, r, r]), Before(0)),
        (flat(6, &[r + 1, r, r]), Before(0)),
        (flat(6, &[r, r]), Before(0)),
        (flat(1, &[]), Fixed(1)),
        (flat(u64::MAX, &[]), Fixed(1)),
        // Current matching and previous mismatch at a nonzero offset.
        (flat(7, &[r, r, r, r + 12]), Before(0)),
        (flat(7, &[r, r, r, r + 12]), Fixed(1)),
        (flat(8, &[r, r, r, r + 12, r + 12]), Before(0)),
        // Rounding, child bounds and arithmetic errors.
        (chain(3, &[0], 30_000_001, 30_000_001, None), Fixed(1)),
        (chain(3, &[r], 30_000_001, 30_000_001, None), Before(0)),
        (chain(3, &[r], 30_000_000, 0, None), Before(0)),
        (chain(3, &[r], 1, 0, None), Fixed(0)),
        (chain(3, &[r], 8, 9, None), Fixed(1)),
        (chain(3, &[u128::MAX], 8, 8, None), Fixed(0)),
        (chain(3, &[u128::MAX], 2, 2, None), Fixed(1)),
        (flat(0, &[u128::MAX]), Fixed(1)),
        (flat(0, &[u128::MAX / 30_000_000]), Fixed(1)),
        (flat(3, &[u128::MAX, r, r, r + 12]), Before(0)),
        (flat(3, &[r, r, r, 8_000_000_000]), Before(0)),
        (
            flat(3, &[r, r, r, 8_000_000_000]),
            Fixed(DATA_RESERVE_WEI + 1),
        ),
        (flat(0, &[1 << 80]), Fixed(V_MAX)),
        (flat(0, &[0]), Fixed(1)),
        (flat(0, &[19_999]), Fixed(DATA_RESERVE_WEI)),
        (flat(0, &[20_000]), Fixed(1)),
        // A valid 17-byte header integer is outside the fee reader.
        (chain(0, &[r], 8, 4, Some(0)), Before(0)),
        (chain(1, &[r, r], 8, 4, Some(0)), Before(0)),
        (chain(3, &[r, r, r, r + 1], 8, 4, Some(0)), Before(0)),
        (chain(3, &[r, r, r, r], 8, 4, Some(0)), Before(0)),
    ];
    cases.push((flat(3, &[r, r, r, r]), Before(2)));
    // An old payment may survive a lower replacement tip if a price recurs.
    cases.push((flat(2, &[r, r, r]), Before(5)));
    cases.push((flat(7, &[r, r, r, 1_237_555_001]), Before(9)));
    cases.push((flat(7, &[r, r, r, 1_237_555_002]), Before(9)));
    println!("import FeeCases\n\nnamespace Ghost.AdmissionFees\n");
    // Share the identical RLP fields in the generated Lean examples.
    // The list prefix, number, gas, timestamp and base fee remain per header.
    let head = body(&fields()[..8]);
    let last = body(&fields()[16..]);
    if !sample {
        println!("def commonHead : HeaderParse.Bytes := {}", bytes(&head));
        println!("def commonTail : HeaderParse.Bytes := {}", bytes(&last));
    }
    let mut rows = Vec::new();
    for (i, (c, source)) in cases.iter().enumerate() {
        let (coin, data) = match *source {
            Before(n) => {
                assert!(n < i);
                let before = &cases[n].0;
                (
                    before.coin_reveal_fee().unwrap(),
                    before.data_reveal_fee().unwrap(),
                )
            }
            Fixed(n) => (Amount::new(n).unwrap(), Amount::new(n).unwrap()),
        };
        let a = responses(c, FeeClass::Coin, coin);
        let b = responses(c, FeeClass::Data, data);
        if sample {
            println!("{i} {a} {b}");
            continue;
        }
        let tail = &c.tail;
        let mut raw = Vec::new();
        let mut fields = Vec::new();
        for h in &tail.headers {
            let (before, rest) = h.split_at(3);
            let middle = rest
                .strip_prefix(head.as_slice())
                .unwrap()
                .strip_suffix(last.as_slice())
                .unwrap();
            raw.push(format!(
                "({} ++ commonHead ++ {} ++ commonTail)",
                bytes(before),
                bytes(middle)
            ));
            fields.push(match fee_fields(h) {
                None => "none".to_owned(),
                Some((limit, used, base)) => format!("some ⟨{limit},{used},{base}⟩"),
            });
        }
        println!(
            "def row{i} : Row := ⟨⟨{},{},[{}]⟩,[{}],{a},{b}⟩",
            tail.tip_height,
            tail.leaf_count,
            raw.join(","),
            fields.join(",")
        );
        rows.push(format!("row{i}"));
        let mut checks = vec![format!("agrees (compact row{i}) row{i} = true")];
        if let Before(n) = *source {
            checks.push(format!("reused row{n} row{i} = true"));
        }
        if matches!(i, 0 | 2 | 10 | 33) {
            checks.push(format!("rawAgrees row{i} = true"));
        }
        println!("set_option maxHeartbeats 3500000 in");
        println!(
            "theorem native{i} : {} := by decide +kernel",
            checks.join(" ∧ ")
        );
        println!("#print axioms native{i}\n");
    }
    if !sample {
        println!("#guard [{}].all rawAgrees", rows.join(","));
    }
    println!("end Ghost.AdmissionFees");
}
