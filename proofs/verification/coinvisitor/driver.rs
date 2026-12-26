// Exercise the actual receipt reader, checked sequence and coin recovery
// together. Local labels replace roots, digests and note opening outputs.
use std::fmt::Write;

include!("scan.rs");
include!("writer.rs");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Salt([u8; 16]);

impl Salt {
    fn from_bytes(bytes: [u8; 16]) -> Self {
        Self(bytes)
    }
}

impl Commitment {
    fn from_bytes(bytes: Hash) -> Self {
        Self(bytes)
    }
}

fn label<const N: usize>(number: u8) -> [u8; N] {
    let mut bytes = [0; N];
    bytes[N - 1] = number;
    bytes
}

fn k(tag: &str, inputs: &[&[u8]]) -> Hash {
    assert!(inputs.is_empty());
    word(match tag {
        "ghost/commit-receipt/v1" => 11,
        "ghost/reveal-receipt/v1" => 12,
        "ghost/policy-reveal-receipt/v1" => 13,
        _ => unreachable!(),
    })
}

thread_local! {
    static RECEIPTS: RefCell<BTreeMap<Vec<Vec<u8>>, Hash>> = const { RefCell::new(BTreeMap::new()) };
}

fn receipts_root<R: AsRef<[u8]>>(receipts: &[R]) -> Hash {
    RECEIPTS.with_borrow_mut(|map| {
        let raw = receipts.iter().map(|item| item.as_ref().to_vec()).collect();
        let index = u8::try_from(map.len()).unwrap();
        *map.entry(raw).or_insert_with(|| word(index))
    })
}

fn event(logs: &mut Vec<u8>, account: [u8; 20], tags: &[Hash], data: &[u8]) {
    let mut topics = vec![];
    for topic in tags {
        writer::bytes(&mut topics, topic);
    }
    let mut body = vec![];
    writer::bytes(&mut body, &account);
    writer::list(&mut body, &topics);
    writer::bytes(&mut body, data);
    writer::list(logs, &body);
}

fn coin_log(logs: &mut Vec<u8>, code: u8, position: u8, issue: u8) {
    let [how, id, amount, rule, leaf, salt, value, marker, offset] = FACTS[code as usize];
    let mut data = vec![0; 4];
    data.extend(u32::from(position + offset).to_be_bytes());
    data.extend(word(leaf));
    let mut note = [0; NOTE_BYTES];
    note[..4].copy_from_slice(&[how, id, amount, rule]);
    if how == 6 {
        note[REVEAL_NOTE_BYTES] = 1;
    }
    let mut topics = if salt != 0 {
        data.extend(word(value));
        data.extend(note);
        data.extend(label::<16>(salt));
        if issue == 24 {
            data[40] = 1;
        }
        if issue == 25 {
            data[452] = 1;
        }
        vec![word(11)]
    } else {
        if code == 13 {
            data.extend(&note[..REVEAL_NOTE_BYTES]);
        } else {
            data.extend(note);
        }
        data.extend(label::<20>(41));
        data.extend(word(8));
        if code == 23 {
            data.extend(word(42));
            vec![word(13), word(marker)]
        } else {
            vec![word(12), word(marker)]
        }
    };
    assert!(coin_record(&topics, &data).is_ok());
    if issue == 23 {
        topics[0] = word(66);
    }
    if issue == 26 {
        data.pop();
    }
    event(logs, COIN_TREE_ACCOUNT, &topics, &data);
}

fn frame(codes: &[u8], base: u8, height: usize, issue: u8) -> Vec<Vec<u8>> {
    // Two coin logs per receipt, interspersed with unrelated logs.
    let mut out = vec![];
    for (index, pair) in codes.chunks(2).enumerate() {
        let mut logs = vec![];
        for (i, code) in pair.iter().enumerate() {
            event(&mut logs, DATA_TREE_ACCOUNT, &[], &[31]);
            coin_log(&mut logs, *code, base + (2 * index + i) as u8, issue);
        }
        if issue == 22 {
            writer::bytes(&mut logs, &[4]);
        }
        let mut fields = vec![];
        writer::uint(&mut fields, u64::from(issue != 21));
        writer::uint(&mut fields, 45_000);
        writer::bytes(&mut fields, &[0; 256]);
        writer::list(&mut fields, &logs);
        let mut raw = vec![];
        if (height + index) % 2 == 1 {
            raw.push(2);
        }
        writer::list(&mut raw, &fields);
        if issue == 27 {
            raw.push(0);
        }
        out.push(raw);
    }
    if issue == 28 {
        out.reverse();
    }
    out
}

fn raw_rows(blocks: &[Block]) -> String {
    let rows = blocks
        .iter()
        .map(|(_, raw)| {
            let batch: Vec<_> = raw.iter().map(|item| bytes(item)).collect();
            format!("[{}]", batch.join(","))
        })
        .collect::<Vec<_>>();
    format!("[{}]", rows.join(","))
}

// The same paired histories are used for the translated-source controls.
// These comparisons compare decisions without assuming the edited scan succeeds.
fn sample() {
    for (tree, position) in [(0, 7), (1, 2), (255, u32::MAX), (256, 0)] {
        println!("{:?}", global_position(tree, position));
    }
    for groups in [
        &[&[1, 4][..], &[13, 17], &[23], &[]][..],
        &[&[11, 9, 7][..], &[6], &[]],
        &[&[16, 1][..], &[5], &[], &[]],
    ] {
        let (chain, blocks) = chain(groups, None, 0, 0);
        let history = chain.restore_coins_from_receipts(&PhantomKey, CHAIN_ID, blocks);
        println!("{:?}", report(history, &chain, 0));
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("sample") {
        sample();
        return;
    }
    let mut trials = vec![];
    let (_, first) = chain(START, None, 0, 0);
    trials.push(format!(
        "firstScan {} = CoinRecovery.Fixtures.prior",
        raw_rows(&first)
    ));
    let mut scan = |groups: &[&[u8]], at: usize, fault: u8| {
        let (_, blocks) = chain(groups, None, at, fault);
        let outcome = full(groups, at, fault);
        trials.push(format!(
            "scan {at} {fault} {} = {outcome:?}",
            raw_rows(&blocks)
        ));
    };
    scan(&[], 0, 0);
    scan(START, 0, 0);
    scan(&[&[16, 1, 22], &[23], &[], &[]], 0, 0);
    scan(&[&[13, 14], &[15, 17], &[], &[]], 0, 0);
    scan(&[&[0, 7, 8], &[10, 11, 12]], 0, 0);
    scan(&[&[1, 2], &[3]], 0, 0);
    scan(&[&[1, 4], &[21]], 0, 0);
    for code in [18, 19, 20] {
        scan(&[&[code]], 0, 0);
    }
    for issue in [1, 2, 3, 4, 5, 21, 22, 23, 24, 25, 26, 27] {
        scan(&[&[1]], 1, issue);
    }
    scan(&[&[1, 16, 4]], 1, 28);
    let mut update = |tail: &[&[u8]], at: usize, fault: u8| {
        let groups = [&START[..2], tail].concat();
        let (_, blocks) = chain(&groups, Some(2), at, fault);
        let (outcome, saved) = refresh(tail, at, fault);
        trials.push(format!(
            "update {at} {fault} {} = ({outcome:?},{saved:?})",
            raw_rows(&blocks[2..])
        ));
    };
    update(&[&[], &[]], 0, 0);
    update(&[&[5], &[23], &[], &[]], 0, 0);
    update(&[&[5], &[4]], 0, 0);
    for issue in [3, 5, 21, 22] {
        update(&[&[5], &[23]], 4, issue);
    }
    // Independent kernel elaborations bound peak live reduction memory.
    // Interleave the larger scan and refresh cases across the batches.
    const BATCHES: usize = 8;
    for batch in 0..BATCHES {
        let mut file =
            String::from("import WireCases\n\nnamespace Ghost.CoinVisitor\nopen Fixture\n\n");
        let ids = (batch..trials.len()).step_by(BATCHES);
        for i in ids.clone() {
            let assertion = &trials[i];
            writeln!(
                file,
                "theorem native{i} :\n  {assertion} := by decide +kernel\n"
            )
            .unwrap();
        }
        for i in ids {
            writeln!(file, "#print axioms native{i}").unwrap();
        }
        file.push_str("\nend Ghost.CoinVisitor\n");
        std::fs::write(format!("ObservedWire{batch}.lean"), file).unwrap();
    }
}
