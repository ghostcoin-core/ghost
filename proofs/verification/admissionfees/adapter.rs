// Replace the sibling fixture's supplied answer with the concrete native
// quote. The outer and inner Rust types come from separate source slices.
impl FeeClass {
    fn quote(self, current: &ProvenChain, requested: Option<u128>) -> Result<Amount, FeeError> {
        assert_eq!(current.tip_height(), current.prices.tip_height());
        let kind = match self {
            Self::Coin => super::FeeClass::Coin,
            Self::Data => super::FeeClass::Data,
        };
        kind.quote(&current.prices, requested)
            .map(|amount| Amount(amount.wei()))
            .map_err(|e| match e {
                super::FeeError::Range => FeeError::Range,
                super::FeeError::Amount => FeeError::Amount,
                super::FeeError::Cover => FeeError::Cover,
                super::FeeError::Window => FeeError::Window,
                super::FeeError::Header => FeeError::Header,
            })
    }
}
