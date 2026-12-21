// Inputs are the explicit public buffers from the browser. Only decode the
// fields needed here. The zero and oversized cases are unit tests of the
// amount type, not requests to create or sign a transaction.
fn main() -> Result<(), String> {
    let data = include_bytes!("inputs.bin");
    let mut input = Input { bytes: data, at: 0 };
    let cases = include_str!("cases.txt");
    assert_eq!(cases.lines().count(), 371);
    assert_eq!(V_MAX, (1u128 << 96) - 1);
    for (i, text) in cases.lines().enumerate() {
        let n: u128 = text.parse().expect("amount");
        let client = Amount::new(n).expect("in range");
        let expected = client.to_bytes();
        assert_eq!(input.array::<32>()?, expected);
        assert_eq!(amount(expected)?, client);
        assert_eq!(client.wei(), n);
        assert_eq!(word_of(n), expected);

        // ghost_commit receives the commit version and amount.
        assert_eq!(input.u8()?, 2);
        assert_eq!(input.u64()?, 91);
        assert_eq!(amount(input.array()?)?, client);
        assert_eq!(input.array::<32>()?, [0; 32]);
        assert_eq!(input.text()?, "");

        // ghost_prove receives separate words for the output, fee and input.
        assert_eq!(input.u64()?, 91);
        assert_eq!(input.array::<32>()?, [8; 32]);
        assert_eq!(input.u8()?, 0);
        assert_eq!(input.array::<32>()?, [2; 32]);
        assert_eq!(input.array::<20>()?, [3; 20]);
        assert_eq!(amount(input.array()?)?, client);
        assert_eq!(amount(input.array()?)?.wei(), 17);
        assert_eq!(input.u64()?, 0);
        assert_eq!(amount(input.array()?)?.wei(), V_MAX);
        assert_eq!(input.u32()?, 0);
        assert_eq!(input.u8()?, 1);
        assert_eq!(input.array::<16>()?, [0; 16]);
        assert_eq!(input.records::<32>()?, vec![[0; 32]]);
        assert_eq!(input.array::<64>()?, [0; 64]);
        assert_eq!(input.text()?, "");

        // Same account_fields as ghost_verify_commit_payment.
        let (genesis, tx) = account_fields(&mut input)?;
        assert_eq!(genesis, [4; 32]);
        assert_eq!(tx.chain_id, 91);
        assert_eq!(tx.nonce, i as u64);
        assert_eq!(tx.max_priority_fee_per_gas, 7);
        assert_eq!(tx.max_fee_per_gas, 17);
        assert_eq!(tx.gas_limit, 123456);
        assert_eq!(tx.to, Some([5; 20]));
        assert_eq!(tx.value, n);
        assert_eq!(tx.data.len(), 446);
        assert_eq!(tx.data[..2], [0, 3]);
        assert!(tx.data[2..].iter().all(|b| *b == 9));
        assert!(tx.access_list.is_empty());
        assert_eq!(input.array::<20>()?, [6; 20]);
        assert_eq!(input.u8()?, 42);
    }
    assert!(Amount::new(V_MAX + 1).is_err());
    assert!(amount(input.array()?).is_err());
    for _ in 0..3 {
        let word = input.array()?;
        assert!(amount(word).is_err());
        assert!(wide(word).is_err());
    }
    assert!(input.rest().is_empty());
    println!("All browser amounts and field boundaries matched the Rust readers.");
    Ok(())
}
