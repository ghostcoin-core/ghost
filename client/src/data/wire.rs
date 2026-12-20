//! The deployed data layout and class fee. Match the pinned node's
//! `GhostDataRevealTx` and `ghostpriv.DataReveal` (webapp/test/e2e/NODE_COMMIT).
//! The earlier draft sizes in specs 07 and 10 predate this proof field.

use ghost_proofs::PROOF_FIELD_BYTES;

use super::{Amount, BuiltDataReveal, DATA_RESERVE_WEI, DataError, DataPurpose, FoundData, ProvenChain};
use crate::seal::fee_fields;

/// The data reveal and revocation transaction type, with version 1.
pub const DATA_REVEAL_TX_TYPE: u8 = 0x51;
// Type, version, chain, marker, root, purpose, address, zero output and fee.
const PROOF_START: usize = 1 + 2 + 8 + 3 * 32 + 20 + 2 * 32;
const NOTE_START: usize = PROOF_START + PROOF_FIELD_BYTES;
/// Envelope size including the type byte and a 156-byte fingerprint slot.
pub const DATA_REVEAL_BYTES: usize = NOTE_START + 156;
/// Gas charged for a data reveal or revocation, independent of proof length.
pub const DATA_REVEAL_GAS: u64 = 16 * DATA_REVEAL_BYTES as u64 + 21_000 + 92_300;
const _: () = assert!(DATA_REVEAL_BYTES == 1_638_747 && DATA_REVEAL_GAS == 26_333_252);
const WINDOW: u64 = 4;

// Ghost uses EIP-1559 from genesis. Round down at each division. A rise
// is at least one wei, while a fall can round to zero.
fn child_base_fee(limit: u64, used: u64, base: u128) -> Result<u128, DataError> {
    let target = limit / 2;
    if target == 0 || used > limit {
        return Err(DataError::FeeHeader);
    }
    let change = base.checked_mul(u128::from(used.abs_diff(target))).ok_or(DataError::FeeRange)?
        / u128::from(target)
        / 8;
    if used > target {
        base.checked_add(change.max(1)).ok_or(DataError::FeeRange)
    } else {
        base.checked_sub(change).ok_or(DataError::FeeRange)
    }
}

// One growth step for the window price. The nominal tip rounds up.
fn window_fee(reference: u128) -> Result<u128, DataError> {
    let step = reference / 8 + reference / 20_000 + 1;
    let price = reference.checked_add(step).ok_or(DataError::FeeRange)?;
    let base = price.checked_mul(u128::from(DATA_REVEAL_GAS)).ok_or(DataError::FeeRange)?;
    base.checked_add(base.div_ceil(10)).ok_or(DataError::FeeRange)
}

fn covered(total: u128, next_base: u128) -> Result<Amount, DataError> {
    if !(1..=DATA_RESERVE_WEI).contains(&total) {
        return Err(DataError::Fee);
    }
    if next_base > total / u128::from(DATA_REVEAL_GAS) {
        return Err(DataError::FeeCover);
    }
    Amount::new(total).map_err(|_| DataError::FeeRange)
}

impl ProvenChain {
    /// Quote the current data window for the block immediately after the
    /// checked tip. Use this for a new reveal or revocation. A high base
    /// fee can make the window unaffordable even with the entire reserve.
    pub fn data_reveal_fee(&self) -> Result<Amount, DataError> {
        self.data_fee(None)
    }

    /// Check a previously quoted fee for the next block. The previous
    /// window is eligible only if the fee still covers that block. A
    /// missing reference in the checked tail fails closed.
    pub fn check_data_reveal_fee(&self, fee: Amount) -> Result<(), DataError> {
        self.data_fee(Some(fee.wei())).map(|_| ())
    }

    fn data_fee(&self, requested: Option<u128>) -> Result<Amount, DataError> {
        let fields = |height| {
            let header = self.header_at(height).ok_or(DataError::FeeHeader)?;
            fee_fields(header).ok_or(DataError::FeeHeader)
        };
        let tip = self.tip_height();
        let next = tip.checked_add(1).ok_or(DataError::FeeRange)?;
        let (limit, used, base) = fields(tip)?;
        let next_base = child_base_fee(limit, used, base)?;
        let start = next - next % WINDOW;
        let reference = if start == next { next_base } else { fields(start)?.2 };
        let mut total = window_fee(reference)?;
        if let Some(paid) = requested {
            if !(1..=DATA_RESERVE_WEI).contains(&paid) {
                return Err(DataError::Fee);
            }
            if paid != total {
                let previous = start.checked_sub(WINDOW).ok_or(DataError::FeeWindow)?;
                total = window_fee(fields(previous)?.2)?;
                if paid != total {
                    return Err(DataError::FeeWindow);
                }
            }
        }
        covered(total, next_base)
    }
}

impl BuiltDataReveal {
    /// Encode for the block after `current`. Supply the checked unspent
    /// record from that tip. If the tip changed during proving, recover at
    /// the same settled tree root first. A proof can be reused while that
    /// root, commitment, network, unspent status and fee are still valid.
    ///
    /// These bytes authorize the action. Share only when ready to publish
    /// the fingerprint. Inclusion still depends on the chain at that time.
    pub fn encode_for(&self, current: &ProvenChain, record: &FoundData) -> Result<Vec<u8>, DataError> {
        record.require_unspent(current)?;
        if self.network != current.network() {
            return Err(DataError::WrongTip);
        }
        let tx = &self.statement;
        if self.params.chain_id != record.chain_id().to_be_bytes()
            || tx.root != record.root()
            || &tx.marker != record.commit().marker.as_bytes()
            || &tx.cf != record.commit().content_fingerprint.as_bytes()
        {
            return Err(DataError::RecordMismatch);
        }
        // The public inputs and proof are immutable and can only be built
        // together by prove_data_reveal. Compare the whole fee word.
        let amount = u128::from_be_bytes(tx.fee[16..].try_into().expect("half a word"));
        if current.data_fee(Some(amount))?.to_bytes() != tx.fee {
            return Err(DataError::Fee);
        }
        let proof = self.proof.as_bytes();
        if proof.len() > PROOF_FIELD_BYTES {
            return Err(DataError::ProofSize);
        }
        // The node maps the envelope purpose to the proof statement's
        // different code. Only the low byte of the purpose word is set.
        let mut purpose = [0; 32];
        purpose[31] = match tx.purpose {
            DataPurpose::Reveal => 1,
            DataPurpose::Revoke => 2,
        };
        let mut out = Vec::with_capacity(DATA_REVEAL_BYTES);
        out.push(DATA_REVEAL_TX_TYPE);
        out.extend_from_slice(&self.params.version);
        out.extend_from_slice(&self.params.chain_id);
        out.extend_from_slice(&tx.marker);
        out.extend_from_slice(&tx.root);
        out.extend_from_slice(&purpose);
        out.extend_from_slice(&tx.party[12..]);
        out.extend_from_slice(&[0; 32]);
        out.extend_from_slice(&tx.fee);
        debug_assert_eq!(out.len(), PROOF_START);
        out.extend_from_slice(proof);
        out.resize(NOTE_START, 0);
        out.extend_from_slice(&tx.cf);
        out.resize(DATA_REVEAL_BYTES, 0);
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        assert_eq!(child_base_fee(1, 0, 1), Err(DataError::FeeHeader));
        assert_eq!(child_base_fee(8, 9, 1), Err(DataError::FeeHeader));
        assert_eq!(child_base_fee(8, 8, u128::MAX), Err(DataError::FeeRange));
    }

    #[test]
    fn data_class_uses_one_growth_step_and_rounds_the_tip_up() {
        assert_eq!(DATA_REVEAL_GAS, 26_333_252);
        assert_eq!(window_fee(0), Ok(28_966_578));
        assert_eq!(window_fee(7), Ok(231_732_618));
        assert_eq!(window_fee(8), Ok(289_665_772));
        assert_eq!(window_fee(19_999), Ok(651_719_020_423));
        assert_eq!(window_fee(20_000), Ok(651_805_920_155));
        assert_eq!(window_fee(1_000_000_000), Ok(32_588_847_707_826_578));
        for base in [u128::MAX, u128::MAX / 2, u128::MAX / 30_000_000] {
            assert_eq!(window_fee(base), Err(DataError::FeeRange));
        }
    }

    #[test]
    fn cover_and_reserve_are_independent_inclusive_bounds() {
        let total = window_fee(1_000_000_000).unwrap();
        assert_eq!(covered(total, 1_237_555_001).unwrap().wei(), total);
        assert_eq!(covered(total, 1_237_555_002), Err(DataError::FeeCover));
        assert_eq!(covered(total, u128::MAX), Err(DataError::FeeCover));
        assert_eq!(covered(0, 0), Err(DataError::Fee));
        assert_eq!(covered(DATA_RESERVE_WEI, 1).unwrap().wei(), DATA_RESERVE_WEI);
        assert_eq!(covered(DATA_RESERVE_WEI + 1, 1), Err(DataError::Fee));
        assert_eq!(covered(window_fee(8_000_000_000).unwrap(), 8_000_000_000), Err(DataError::Fee));
    }
}
