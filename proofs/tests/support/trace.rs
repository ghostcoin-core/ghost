use ghost_proofs::{SecurityEstimate, ShippedConfiguration, Statement};

pub(super) fn estimate(config: &ShippedConfiguration, statement: Statement) -> SecurityEstimate {
    config
        .statements
        .iter()
        .find(|(s, _)| *s == statement)
        .unwrap_or_else(|| panic!("{statement:?} is not in the report"))
        .1
}
