//! Standalone comparisons over synthetic public field bytes. No cryptographic dependency.
use std::cell::RefCell;

include!("header.rs");

thread_local! {
    static INPUTS: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

fn keccak256(bytes: &[u8]) -> [u8; 32] {
    INPUTS.with_borrow_mut(|seen| seen.push(bytes.to_vec()));
    [42; 32]
}

fn encode(bytes: &[u8], list: bool) -> Vec<u8> {
    if !list && bytes.len() == 1 && bytes[0] < 128 {
        return bytes.to_vec();
    }
    let base = if list { 192 } else { 128 };
    let mut result = match bytes.len() {
        n @ 0..=55 => vec![base + n as u8],
        n @ 56..=255 => vec![base + 56, n as u8],
        n @ 256..=65535 => vec![base + 57, (n >> 8) as u8, n as u8],
        _ => unreachable!("small fixtures"),
    };
    result.extend_from_slice(bytes);
    result
}

fn fields() -> Vec<Vec<u8>> {
    let mut vs: Vec<_> = [
        32, 32, 20, 32, 32, 32, 256, 1, 1, 1, 1, 1, 0, 32, 8, 1, 32, 32, 32, 32, 32, 32, 32,
    ]
    .into_iter()
    .enumerate()
    .map(|(i, n)| vec![(i + 1) as u8; n])
    .collect();
    vs[7] = vec![0x80, 1];
    vs[8] = vec![1, 2, 3];
    vs[9] = vec![9, 8, 7, 6];
    vs[10] = vec![0x7f];
    vs[11] = vec![0x80];
    vs[15] = vec![5, 0, 0, 1];
    vs
}

fn body(vs: &[Vec<u8>]) -> Vec<u8> {
    vs.iter().flat_map(|v| encode(v, false)).collect()
}

fn packet(vs: &[Vec<u8>]) -> Vec<u8> {
    encode(&body(vs), true)
}

fn sample_headers() -> Vec<Vec<u8>> {
    let vs = fields();
    let normal = packet(&vs);
    let mut all = vec![normal.clone()];
    let mut empty = vs.clone();
    let mut max = vs.clone();
    for (idx, width) in [(7, 32), (8, 8), (9, 8), (10, 8), (11, 8), (15, 32)] {
        empty[idx].clear();
        max[idx] = vec![255; width];
        for value in [vec![0], vec![0; width + 1], vec![1; width + 1]] {
            let mut test = vs.clone();
            test[idx] = value;
            all.push(packet(&test));
        }
    }
    all.push(packet(&empty));
    max[12] = vec![127; 32];
    all.push(packet(&max));
    for n in [1, 15, 16, 17, 31, 32] {
        max[15] = vec![255; n];
        all.push(packet(&max));
    }
    for (idx, value) in vs.iter().enumerate() {
        if !matches!(idx, 7..=12 | 15) {
            for n in [value.len() - 1, value.len() + 1] {
                let mut test = vs.clone();
                test[idx] = vec![11; n];
                all.push(packet(&test));
            }
        }
    }
    for n in [1, 31, 32, 33, 55, 56, 255, 256] {
        let mut test = vs.clone();
        test[12] = vec![255; n];
        all.push(packet(&test));
    }
    for n in [0, 1, 19, 22, 24, 32] {
        let mut test = vs.clone();
        test.resize(n, vec![]);
        all.push(packet(&test));
    }
    // Several failures in one list exercise the actual validation order.
    let mut mixed = vs.clone();
    mixed[7] = vec![1; 33];
    mixed[8] = vec![0];
    all.push(packet(&mixed));
    mixed[22].clear();
    all.push(packet(&mixed));
    let mut nested = vec![0xc1, 0x81];
    nested.extend(body(&vs[1..]));
    all.push(encode(&nested, true));
    for tail in [vec![1, 0x81], vec![1, 0x81, 0x7f], vec![0xc0, 0xb8, 55], vec![0x82, 1]] {
        let mut more = body(&vs);
        more.extend(tail);
        all.push(encode(&more, true));
    }
    all.push([normal.as_slice(), &[0]].concat());
    all.push(normal[..normal.len() - 1].to_vec());
    all.extend([
        vec![],
        vec![1],
        vec![0x80],
        vec![0xc0],
        vec![0xc0, 1],
        vec![0xc1, 0xc0, 0],
        vec![0xc1, 0x81, 0x80],
        vec![0xc1, 0x81, 0x7f],
        vec![0xc2, 0x81, 0x7f],
        vec![0xc3, 0xb8, 56, 5],
        vec![0xc2, 0x82, 5, 6],
        vec![0xf8, 1, 0x80],
        vec![0xf9, 0, 56],
        vec![0xfa, 1, 0],
        vec![0xfb, 255, 255, 255, 255],
    ]);
    all
}

fn runs(bytes: &[u8]) -> Vec<(u8, usize)> {
    bytes.chunk_by(|a, b| a == b).map(|s| (s[0], s.len())).collect()
}

fn lean_error(e: HeaderError) -> &'static str {
    match e {
        HeaderError::NonCanonicalRlp => ".rlp",
        HeaderError::TrailingBytes => ".trailing",
        HeaderError::ItemCount => ".itemCount",
        HeaderError::FieldSize => ".fieldSize",
        HeaderError::NonCanonicalInteger => ".nonCanonicalInteger",
        HeaderError::IntegerRange => ".integerRange",
    }
}

fn report(raw: &[u8]) -> String {
    INPUTS.with_borrow_mut(Vec::clear);
    let expectation = match ParsedHeader::parse(raw) {
        Err(e) => {
            assert_eq!(decode(raw).err(), Some(e));
            assert_eq!(execution_roots(raw), Err(e));
            assert_eq!(receipt_header(raw), Err(e));
            assert_eq!(fee_fields(raw), None);
            INPUTS.with_borrow(|inputs| assert!(inputs.is_empty()));
            format!(".error {}", lean_error(e))
        }
        Ok(parsed) => {
            assert!(std::ptr::eq(parsed.bytes, raw));
            let f = parsed.fields();
            assert_eq!(f.hash, [42; 32]);
            let (tx, receipt) = execution_roots(raw).unwrap();
            assert_eq!(receipt_header(raw).unwrap(), (f.clone(), receipt));
            INPUTS.with_borrow(|inputs| assert_eq!(inputs.as_slice(), [raw, raw]));
            let fee = match fee_fields(raw) {
                Some((limit, used, base)) => format!("some ({limit},{used},{base})"),
                None => "none".into(),
            };
            let spans = decode(raw).unwrap().fields;
            format!(
                ".ok ⟨{:?},{:?},{},{},{tx:?},{receipt:?},{fee},{spans:?}⟩",
                f.parent_hash, f.difficulty, f.number, f.timestamp
            )
        }
    };
    format!("({:?},{expectation})", runs(raw))
}

fn main() {
    println!("import HeaderReplay\n\nnamespace Ghost.HeaderParse\n");
    println!("def rawCases : List HeaderCase := [");
    for sample in sample_headers() {
        println!("  {},", report(&sample));
    }
    println!("]\n\ndef prefixes : List PrefixCase := [");
    let mut examples = vec![
        vec![],
        vec![0],
        vec![1, 2],
        vec![127],
        vec![128],
        vec![129],
        vec![129, 127],
        vec![129, 128],
        vec![130, 0, 0, 0],
        vec![183],
        vec![184, 55],
        vec![184, 56],
        vec![185, 0, 56],
        vec![185, 1],
        vec![186, 1, 0, 1],
        vec![187, 255, 255, 255, 255],
        vec![188, 1, 1, 1, 1, 1],
        vec![192],
        vec![193, 0],
        vec![248, 1, 0],
        vec![249, 0, 56],
        vec![255, 1, 2, 3, 4, 5, 6, 7, 8],
    ];
    for list in [false, true] {
        for len in [55, 56, 255, 256] {
            let mut sample = encode(&vec![1; len], list);
            sample.push(99);
            examples.push(sample);
        }
    }
    for bytes in examples {
        let parsed = prefix(&bytes, 0).ok().and_then(|(list, hdr, len)| {
            item_span(0, hdr, len, bytes.len()).map(|(_, end)| (list, hdr, len, bytes.len() - end))
        });
        let result = match parsed {
            Some(tuple) => format!("some {tuple:?}"),
            None => "none".into(),
        };
        println!("  ({:?},{result}),", runs(&bytes));
    }
    println!("]\n\nend Ghost.HeaderParse");
}
