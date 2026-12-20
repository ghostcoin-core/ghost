//! Fees for the next inclusion block. Only the gas and value limit
//! depend on the reveal class. A quote uses the current window. A
//! completed proof may also use the previous one if still covered.

use crate::seal::fee_fields;
use crate::{Amount, COIN_REVEAL_GAS, DATA_RESERVE_WEI, DATA_REVEAL_GAS, ProvenChain, V_MAX};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FeeError {
    Amount,
    Header,
    Range,
    Window,
    Cover,
}

#[derive(Clone, Copy)]
pub(crate) enum FeeClass {
    Coin,
    Data,
}

const WINDOW: u64 = 4;

// Ghost uses EIP-1559 from genesis. Round down at each division. A rise
// is at least one wei, while a fall can round to zero.
fn child_base_fee(limit: u64, used: u64, base: u128) -> Result<u128, FeeError> {
    let target = limit / 2;
    if target == 0 || used > limit {
        return Err(FeeError::Header);
    }
    let change = base
        .checked_mul(u128::from(used.abs_diff(target)))
        .ok_or(FeeError::Range)?
        / u128::from(target)
        / 8;
    if used > target {
        base.checked_add(change.max(1)).ok_or(FeeError::Range)
    } else {
        base.checked_sub(change).ok_or(FeeError::Range)
    }
}

impl FeeClass {
    fn gas(self) -> u128 {
        u128::from(match self {
            Self::Coin => COIN_REVEAL_GAS,
            Self::Data => DATA_REVEAL_GAS,
        })
    }

    fn maximum(self) -> u128 {
        match self {
            Self::Coin => V_MAX,
            Self::Data => DATA_RESERVE_WEI,
        }
    }

    // One growth step for the window price. The nominal tip rounds up.
    fn window_fee(self, reference: u128) -> Result<u128, FeeError> {
        let step = reference / 8 + reference / 20_000 + 1;
        let price = reference.checked_add(step).ok_or(FeeError::Range)?;
        let base = price.checked_mul(self.gas()).ok_or(FeeError::Range)?;
        base.checked_add(base.div_ceil(10)).ok_or(FeeError::Range)
    }

    fn covered(self, total: u128, next_base: u128) -> Result<Amount, FeeError> {
        if !(1..=self.maximum()).contains(&total) {
            return Err(FeeError::Amount);
        }
        if next_base > total / self.gas() {
            return Err(FeeError::Cover);
        }
        Amount::new(total).map_err(|_| FeeError::Range)
    }

    pub(crate) fn quote(self, chain: &ProvenChain, requested: Option<u128>) -> Result<Amount, FeeError> {
        let fields = |height| {
            let header = chain.header_at(height).ok_or(FeeError::Header)?;
            fee_fields(header).ok_or(FeeError::Header)
        };
        let tip = chain.tip_height();
        let next = tip.checked_add(1).ok_or(FeeError::Range)?;
        let (limit, used, base) = fields(tip)?;
        let next_base = child_base_fee(limit, used, base)?;
        let start = next - next % WINDOW;
        let reference = if start == next {
            next_base
        } else {
            fields(start)?.2
        };
        let mut total = self.window_fee(reference)?;
        if let Some(paid) = requested {
            if !(1..=self.maximum()).contains(&paid) {
                return Err(FeeError::Amount);
            }
            if paid != total {
                let previous = start.checked_sub(WINDOW).ok_or(FeeError::Window)?;
                total = self.window_fee(fields(previous)?.2)?;
                if paid != total {
                    return Err(FeeError::Window);
                }
            }
        }
        self.covered(total, next_base)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use FeeClass::Data;

    #[test]
    fn next_block_rounds_as_the_node_does_in_both_directions() {
        for (limit, used, base, expected) in [
            (30_000_000, 0, 1_000_000_000, 875_000_000),
            (30_000_000, 15_000_000, 1_000_000_000, 1_000_000_000),
            (30_000_000, 30_000_000, 1_000_000_000, 1_125_000_000),
            (30_000_000, 14_999_999, 1, 1),
            (30_000_000, 15_000_001, 0, 1),
            (30_000_001, 30_000_001, 1_000_000_000, 1_125_000_008),
        ] {
            assert_eq!(child_base_fee(limit, used, base), Ok(expected));
        }
        assert_eq!(child_base_fee(1, 0, 1), Err(FeeError::Header));
        assert_eq!(child_base_fee(8, 9, 1), Err(FeeError::Header));
        assert_eq!(child_base_fee(8, 8, u128::MAX), Err(FeeError::Range));
    }

    #[test]
    fn data_class_uses_one_growth_step_and_rounds_the_tip_up() {
        assert_eq!(DATA_REVEAL_GAS, 26_333_252);
        assert_eq!(Data.window_fee(0), Ok(28_966_578));
        assert_eq!(Data.window_fee(7), Ok(231_732_618));
        assert_eq!(Data.window_fee(8), Ok(289_665_772));
        assert_eq!(Data.window_fee(19_999), Ok(651_719_020_423));
        assert_eq!(Data.window_fee(20_000), Ok(651_805_920_155));
        assert_eq!(Data.window_fee(1_000_000_000), Ok(32_588_847_707_826_578));
        for base in [u128::MAX, u128::MAX / 2, u128::MAX / 30_000_000] {
            assert_eq!(Data.window_fee(base), Err(FeeError::Range));
        }
    }

    #[test]
    fn ordinary_reveals_use_coin_gas_and_the_amount_limit() {
        let coin = FeeClass::Coin;
        assert_eq!(coin.gas(), 26_614_792);
        assert_eq!(coin.window_fee(0), Ok(29_276_272));
        assert_eq!(coin.window_fee(7), Ok(234_210_170));
        assert_eq!(coin.window_fee(8), Ok(292_762_712));
        assert_eq!(coin.window_fee(19_999), Ok(658_686_825_729));
        assert_eq!(coin.window_fee(20_000), Ok(658_774_654_543));
        let total = coin.window_fee(1_000_000_000).unwrap();
        assert_eq!(total, 32_937_268_942_836_272);
        assert_eq!(coin.covered(total, 1_237_555_001).unwrap().wei(), total);
        assert_eq!(coin.covered(total, 1_237_555_002), Err(FeeError::Cover));
        assert_eq!(coin.covered(V_MAX, 1).unwrap().wei(), V_MAX);
        assert_eq!(coin.covered(V_MAX + 1, 1), Err(FeeError::Amount));
        assert_eq!(coin.covered(0, 1), Err(FeeError::Amount));
        assert_eq!(coin.window_fee(u128::MAX), Err(FeeError::Range));
    }

    #[test]
    fn cover_and_reserve_are_independent_inclusive_bounds() {
        let total = Data.window_fee(1_000_000_000).unwrap();
        assert_eq!(Data.covered(total, 1_237_555_001).unwrap().wei(), total);
        assert_eq!(Data.covered(total, 1_237_555_002), Err(FeeError::Cover));
        assert_eq!(Data.covered(total, u128::MAX), Err(FeeError::Cover));
        assert_eq!(Data.covered(0, 0), Err(FeeError::Amount));
        assert_eq!(Data.covered(DATA_RESERVE_WEI, 1).unwrap().wei(), DATA_RESERVE_WEI);
        assert_eq!(Data.covered(DATA_RESERVE_WEI + 1, 1), Err(FeeError::Amount));
        assert_eq!(
            Data.covered(Data.window_fee(8_000_000_000).unwrap(), 8_000_000_000),
            Err(FeeError::Amount)
        );
    }
}
