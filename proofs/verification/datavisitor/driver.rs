// Compiled alongside datarecovery's native harness. Keep the precise
// callback order, original wire bytes and complete temporary session result.
use std::fmt::Write;

fn encoded(xs: &[Vec<u8>]) -> String {
    format!(
        "[{}]",
        xs.iter().map(|b| bytes(b)).collect::<Vec<_>>().join(",")
    )
}

fn emit(module: &str, observations: &[String]) {
    let mut body =
        String::from("import VisitCases\n\nnamespace Ghost.DataVisitor\nopen HeaderParse\n\n");
    for (i, observation) in observations.iter().enumerate() {
        writeln!(
            body,
            "theorem {module}{i} :\n  {observation} := by decide\n"
        )
        .unwrap();
    }
    for i in 0..observations.len() {
        writeln!(body, "#print axioms {module}{i}").unwrap();
    }
    body.push_str("\nend Ghost.DataVisitor\n");
    std::fs::write(format!("Observed{module}.lean"), body).unwrap();
}

fn custom(extra_bad: bool, code: u8) -> Vec<u8> {
    let mut logs = vec![];
    log(code, &mut vec![], &mut vec![], &mut logs);
    if extra_bad {
        rlp::bytes(&mut logs, &[4]);
    }
    let mut fields = vec![1];
    rlp::uint(&mut fields, 1);
    rlp::bytes(&mut fields, &[0; 256]);
    rlp::list(&mut fields, &logs);
    let mut raw = vec![];
    rlp::list(&mut raw, &fields);
    raw
}

fn calls() {
    let mut observations = Vec::new();
    let mut sample = |raw: Vec<Vec<u8>>, matched: bool, stop: bool| {
        let root = if matched {
            receipts_root(&raw)
        } else {
            word(0)
        };
        let trace = RefCell::new(Vec::new());
        let result = read_data_block(
            &raw,
            &root,
            |row| {
                trace.borrow_mut().push(format!(".append {}", append(&row)));
                if stop {
                    Err(ReceiptError::LeafMismatch {
                        position: row.position,
                    })
                } else {
                    Ok(())
                }
            },
            |m, p| {
                trace
                    .borrow_mut()
                    .push(format!(".spend {} {}", bytes(&m), purpose(p)));
            },
        );
        let code = match result {
            Ok(()) => 0,
            Err(ReceiptError::RootMismatch) => 1,
            Err(ReceiptError::Receipt { .. } | ReceiptError::DataLog { .. }) => 2,
            Err(ReceiptError::LeafMismatch { .. }) => 4,
            Err(e) => panic!("observer {e:?}"),
        };
        observations.push(format!(
            "observe {matched} {stop} {} = ({code},[{}])",
            encoded(&raw),
            trace.into_inner().join(",")
        ));
    };
    sample(vec![], true, false);
    sample(vec![], false, false);
    for list in [
        &[1][..],
        &[21],
        &[42],
        &[31],
        &[32],
        &[33],
        &[34],
        &[30, 21, 41],
        &[21, 1, 2, 42],
    ] {
        sample(
            vec![receipt(list, 1, &mut vec![], &mut vec![])],
            true,
            false,
        );
    }
    let append = custom(false, 2);
    let reveal = custom(false, 21);
    sample(
        vec![reveal.clone(), append.clone(), reveal.clone()],
        true,
        true,
    );
    sample(vec![reveal.clone(), append.clone()], false, false);
    sample(vec![custom(true, 21)], true, false);
    sample(vec![custom(true, 2)], true, true);
    sample(vec![reveal, vec![0]], true, false);
    sample(vec![append, custom(false, 41)], true, false);
    emit("Call", &observations);
}

fn histories() {
    let mut observations = Vec::new();
    let mut sample = |seed: bool, at: u64, fault: u8, groups: &[&[u8]]| {
        let out = execute(seed, at, fault, groups);
        let history = if seed {
            [&[BASE][..], groups].concat()
        } else {
            groups.to_vec()
        };
        let (_, built) = build(&history, seed, fault);
        let (first, blocks) = if seed {
            (format!("(some {})", encoded(&built[0].1)), &built[1..])
        } else {
            ("none".into(), &built[..])
        };
        let wires = blocks
            .iter()
            .map(|(_, raw)| encoded(raw))
            .collect::<Vec<_>>()
            .join(",\n    ");
        observations.push(format!(
            "observeRecovery {first} {at} {fault} [{wires}] =\n    {out:?}"
        ));
    };
    sample(false, 1, 0, &[&[1], &[21], &[]]);
    sample(false, 1, 0, &[&[2, 10], &[30], &[42]]);
    sample(false, 1, 0, &[&[1, 1, 30, 2], &[42, 21], &[]]);
    sample(false, 1, 0, &[&[11], &[], &[]]);
    sample(false, 1, 0, &[&[1, 24, 16], &[], &[]]);
    sample(false, 1, 0, &[&[1], &[22, 22, 31], &[]]);
    sample(false, 1, 0, &[&[1], &[22, 22], &[]]);
    sample(false, 1, 1, &[&[1], &[], &[21]]);
    sample(true, 1, 0, &[&[21, 42], &[]]);
    sample(true, 1, 0, &[&[42, 21], &[23]]);
    sample(true, 1, 0, &[&[], &[]]);
    sample(true, 2, 0, &[&[5, 41], &[25], &[22]]);
    sample(true, 1, 0, &[&[24, 22], &[27]]);
    emit("History", &observations);
}

fn main() {
    calls();
    if std::env::args().nth(1).as_deref() != Some("calls") {
        histories();
    }
}
