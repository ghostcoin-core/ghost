// The real fee code reads decoded, selected headers. These fixtures supply
// exactly the three decoded tuples used by the quote function.
type Fields = (u64, u64, u128);

struct ProvenChain {
    height: u64,
    tip: Fields,
    current: Fields,
    previous: Fields,
}

impl ProvenChain {
    fn tip_height(&self) -> u64 {
        self.height - 1
    }

    fn header_at(&self, n: u64) -> Option<&Fields> {
        assert!(n < self.height && self.height - n <= 7);
        let start = self.height - self.height % 4;
        if n == self.tip_height() {
            Some(&self.tip)
        } else if n == start {
            Some(&self.current)
        } else if Some(n) == start.checked_sub(4) {
            Some(&self.previous)
        } else {
            None
        }
    }
}

fn fee_fields(header: &Fields) -> Option<Fields> {
    Some(*header)
}

fn main() {
    let mut checked = 0;
    let mut accepted = 0;
    for row in include_str!("prices").lines() {
        let mut columns = row.split_whitespace();
        let [height, limit, used, base, child, current, previous, gas, quote, paid]: [u128; 10] =
            std::array::from_fn(|_| columns.next().unwrap().parse().unwrap());
        let success: bool = columns.next().unwrap().parse().unwrap();
        let height = u64::try_from(height).unwrap();
        let limit = u64::try_from(limit).unwrap();
        let used = u64::try_from(used).unwrap();
        let class = match u64::try_from(gas).unwrap() {
            COIN_REVEAL_GAS => FeeClass::Coin,
            DATA_REVEAL_GAS => FeeClass::Data,
            _ => panic!("unexpected class"),
        };
        let chain = ProvenChain {
            height,
            tip: (limit, used, base),
            current: (limit, used, current),
            previous: (limit, used, previous),
        };
        assert_eq!(child_base_fee(limit, used, base), Ok(child));
        assert_eq!(class.window_fee(current), Ok(quote));
        let decision = class.quote(&chain, Some(paid));
        assert_eq!(decision.is_ok(), success, "{row}");
        if let Ok(value) = decision {
            assert_eq!(value.wei(), paid);
            accepted += 1;
        }
        if paid == quote {
            assert_eq!(class.quote(&chain, None), decision);
        }
        checked += 1;
    }
    assert_eq!(checked, 4914);
    assert!(accepted > 0 && accepted < checked);
    assert_eq!(child_base_fee(1, 0, 1), Err(FeeError::Header));
    assert_eq!(child_base_fee(5000, 5001, 1), Err(FeeError::Header));
    assert_eq!(child_base_fee(5000, 5000, u128::MAX), Err(FeeError::Range));
    println!("Matched {checked} Rust decisions against the node, including {accepted} approvals.");
}
