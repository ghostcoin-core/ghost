// These modules use the sibling projections of the payment/release gates
// and encoding methods. Each also includes helpers for other scenarios.
#[allow(dead_code)]
mod coin;
#[allow(dead_code)]
mod release;

mod header_sample {
    pub type Network = u8;
}

fn copy_tail(chain: &ProvenChain) -> ProvenChain {
    ProvenChain {
        tail: CheckedTail {
            tip_height: chain.tip_height(),
            leaf_count: chain.tail.leaf_count,
            headers: chain.tail.headers.clone(),
        },
    }
}

fn linked(cases: &[(ProvenChain, Source)], mode: &str) {
    let prefix = if mode == "coin" { "Coin" } else { "Data" };
    println!("import Fee{prefix}Cases\n\nnamespace Ghost.AdmissionFees\n");
    // A fee offered at tip 6. Reuse at rollover, matching and divergent
    // replacements, insufficient history, recurrence and a shorter branch.
    let pairs = [
        (9, 9, 0),
        (9, 10, 0),
        (9, 11, 0),
        (9, 14, 0),
        (9, 16, 0),
        (9, 4, 0),
        (9, 5, 0),
        (5, 9, 0),
        (9, 39, 0),
        (9, 40, 0),
        // At a valid price, change the root, spend or replace the record,
        // leave it at the old tip, or stop before the prover.
        (9, 14, 1),
        (9, 14, 2),
        (9, 14, 3),
        (9, 14, 4),
        (9, 14, 5),
        (9, 14, 6),
        // A changed record has priority over the changed window.
        (9, 4, 3),
        (9, 4, 6),
    ];
    let mut i = 0;
    for (a, b, branch) in pairs {
        let before = &cases[a].0;
        let now = &cases[b].0;
        let terms = format!("row{a} row{b} {branch}");
        if mode == "coin" {
            let observed = coin::invoke(before, now, branch);
            println!("theorem builtCoin{i} : coinCase {terms} = {observed} := by decide +kernel");
            println!("#print axioms builtCoin{i}");
            i += 1;
        } else {
            let amount = before.data_reveal_fee().unwrap().wei().to_be_bytes();
            for revoke in [false, true] {
                let observed = release::invoke(before, now, branch, revoke);
                let purpose = if revoke { ".revoke" } else { ".reveal" };
                println!(
                    "theorem builtData{i} : dataCase {terms} {purpose} ⟨{amount:?},rfl⟩ = some {observed} := by decide +kernel"
                );
                println!("#print axioms builtData{i}");
                i += 1;
            }
        }
    }
    println!("\nend Ghost.AdmissionFees");
}
