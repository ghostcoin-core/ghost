// Compiled after the unchanged arithmetic section of header_chain.rs.
fn main() {
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let row: Vec<_> = line.split_whitespace().collect();
        if row[0] == "coefficients" {
            continue;
        }
        let p = match row[1] {
            "0" => ChainParams::THIRTY_SECONDS,
            "1" => ChainParams::SIXTY_SECONDS,
            _ => panic!("unknown profile"),
        };
        let number = |i: usize| row[i].parse::<u64>().unwrap();
        match row[0] {
            "profile" => assert_eq!(
                [
                    p.block_time,
                    p.half_life,
                    p.start_difficulty,
                    p.min_difficulty,
                    p.future_drift
                ],
                [number(2), number(3), number(4), number(5), number(6)],
            ),
            "row" => {
                let (g, h, t) = (number(2), number(3), number(4));
                if h == 0 {
                    // HeaderChain::from_genesis is covered in tests/header_chain.rs.
                    assert_eq!(g, t);
                    continue;
                }
                let d = required_difficulty(&p, g, h, t);
                assert_eq!(d.to_string(), row[9], "{line}");
                assert!(U256::MAX.checked_add(d).is_none());
                assert_eq!(U256::ZERO.checked_add(d), Some(d));
            }
            "time" => {
                let (parent, t, now) = (number(2), number(3), number(4));
                let pass =
                    parent < t && t < TIMESTAMP_LIMIT && t <= now.saturating_add(p.future_drift);
                assert_eq!(pass, row[5] == "accept", "{line}");
            }
            _ => panic!("unknown comparison"),
        }
    }
}
