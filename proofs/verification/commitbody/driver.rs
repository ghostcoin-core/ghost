//! Synthetic public bytes only. The leaf call records an argument list and
//! returns a placeholder. No key material, signatures or network activity.
include!("native.rs");

mod hash {
    use std::cell::RefCell;

    thread_local! {
        pub static INPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    }

    pub fn k(tag: &str, parts: &[&[u8]]) -> [u8; 32] {
        let mut input = vec![u8::try_from(tag.len()).unwrap()];
        input.extend_from_slice(tag.as_bytes());
        for p in parts {
            input.extend_from_slice(p);
        }
        INPUT.set(input);
        [0; 32]
    }
}

fn hex(data: &[u8]) -> String {
    data.iter().map(|n| format!("{n:02x}")).collect()
}

fn sample<const N: usize>(seed: u8, label: u8) -> [u8; N] {
    match (seed, label) {
        (3 | 5, 11) | (4 | 5, 47) | (6, 23 | 37) => [0; N],
        (1, _) => [255; N],
        (2, _) => std::array::from_fn(|i| u8::from(i == N - 1)),
        (7, _) => std::array::from_fn(|i| label.wrapping_add(i as u8)),
        _ => [label; N],
    }
}

fn main() {
    for seed in 0..8 {
        let fp = Fingerprint::from_bytes(sample(seed, 11));
        let salt = Salt::from_bytes(sample(seed, 23));
        let note = sample(seed, 37);
        let tag = sample(seed, 47);
        let wire = salted_commit_data(&fp, &salt, &note, &tag);
        let read = salted_commit_note(&wire);
        assert_eq!(*read, note);
        let _ = salted_data_commitment(&fp);
        let data = hash::INPUT.take();
        println!(
            "body {seed} {} {} {} {} {} {} {}",
            hex(fp.as_bytes()),
            hex(salt.as_bytes()),
            hex(&note),
            hex(&tag),
            hex(&wire),
            hex(read),
            hex(&data)
        );
        for v in [
            0,
            1,
            DATA_RESERVE_WEI - 1,
            DATA_RESERVE_WEI,
            DATA_RESERVE_WEI + 1,
            (1u128 << 64) + 3,
            V_MAX - 1,
            V_MAX,
            V_MAX + 1,
            u128::MAX,
        ] {
            let fee = check_data_commit_value(v).is_ok();
            let (word, coin) = if let Ok(amount) = Amount::new(v) {
                assert_eq!(amount.wei(), v);
                let _ = salted_coin_commitment(&fp, amount);
                (hex(&amount.to_bytes()), hex(&hash::INPUT.take()))
            } else {
                ("-".into(), "-".into())
            };
            println!("value {seed} {v} {fee} {word} {coin}");
        }
    }
}
