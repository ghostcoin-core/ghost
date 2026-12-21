// Match the projected version and length at the browser boundary.
const SALTED_COMMIT_FORMAT_VERSION: [u8; 2] = [0, 3];
const SALTED_COMMIT_DATA_BYTES: usize = 446;

fn compare(expected: &AccountTx, sender: [u8; 20], checked: VerifiedAccountTx) -> Result<Vec<u8>, String> {
    let expected = expected.clone();
    // FIELD CHECKS
}

fn main() {
    let sender = [2; 20];
    let mut data = vec![4; 446];
    data[..2].copy_from_slice(&[0, 3]);
    let intent = AccountTx {
        chain_id: 91,
        nonce: 4,
        max_priority_fee_per_gas: 2_000_000_000,
        max_fee_per_gas: 20_000_000_000,
        gas_limit: 500_000,
        to: Some([3; 20]),
        value: 10u128.pow(18),
        data,
        access_list: vec![],
    };
    let fixture = |tx: AccountTx| VerifiedAccountTx {
        tx,
        scheme: 1,
        sender,
        hash: [5; 32],
    };
    assert_eq!(compare(&intent, sender, fixture(intent.clone())).unwrap(), vec![5; 32]);
    let mut wrong = fixture(intent.clone());
    wrong.sender = [9; 20];
    assert!(compare(&intent, sender, wrong).is_err());
    for field in 0..9 {
        let mut tx = intent.clone();
        match field {
            0 => tx.chain_id += 1,
            1 => tx.nonce += 1,
            2 => tx.max_priority_fee_per_gas -= 1,
            3 => tx.max_fee_per_gas -= 1,
            4 => tx.gas_limit -= 1,
            5 => tx.to = Some([9; 20]),
            6 => tx.value += 1,
            7 => tx.data[445] += 1,
            8 => tx.access_list.push(AccessListEntry { address: [0; 20], storage_keys: vec![] }),
            _ => unreachable!(),
        }
        assert!(compare(&intent, sender, fixture(tx)).is_err());
    }
    for field in 0..5 {
        let mut tx = intent.clone();
        match field {
            0 => tx.to = None,
            1 => tx.value = 0,
            2 => tx.value = V_MAX + 1,
            3 => tx.data.truncate(445),
            4 => tx.data[1] = 2,
            _ => unreachable!(),
        }
        assert!(compare(&tx, sender, fixture(tx.clone())).is_err());
    }
    println!("Matched the expected fields and refused 15 inconsistent or invalid payment comparisons.");
}
