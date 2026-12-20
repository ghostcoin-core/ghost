//! Pay for a prepared data commitment from a separate account.
//! Payment confers no right to reveal the data, revoke the commitment or
//! answer a holding challenge.

use super::PreparedDataCommit;
pub use crate::funding::{
    CommitFunding as DataFunding, CommitFundingError as DataFundingError,
    CommitFundingTerms as DataFundingTerms,
};

/// Top-level data commit entry of the node pinned in webapp/test/e2e/NODE_COMMIT.
pub const DATA_COMMIT_ENTRY: [u8; 20] = [
    0x67, 0x68, 0x6f, 0x73, 0x74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7,
];

impl PreparedDataCommit {
    /// Prepare the exact account transaction for this commitment, using
    /// the pinned node's intrinsic gas pricing and an empty access list.
    /// For the holder's backup checks before payment, use [`Self::checked_funding`].
    /// This is a local check. The payer still needs a current nonce, funds,
    /// a scheme accepted at inclusion and a fee cap that covers the base fee.
    /// A signing service can submit the transaction as soon as it signs.
    /// Always review the fields before giving approval to sign.
    ///
    /// ```
    /// use ghost_client::{AccountKey, DataFundingError, DataFundingTerms, PreparedDataCommit};
    /// use rand_core::CryptoRng;
    ///
    /// fn sign_payment(
    ///     commitment: &PreparedDataCommit, terms: DataFundingTerms,
    ///     payer: &AccountKey, rng: &mut impl CryptoRng,
    /// ) -> Result<(Vec<u8>, [u8; 32]), DataFundingError> {
    ///     let request = commitment.funding(terms)?;
    ///     let signed = payer.sign(request.transaction(), request.genesis_hash(), rng);
    ///     let hash = request.verify(&signed.envelope)?;
    ///     Ok((signed.envelope, hash))
    /// }
    /// ```
    pub fn funding(&self, terms: DataFundingTerms) -> Result<DataFunding, DataFundingError> {
        DataFunding::new(
            self.chain_id(),
            DATA_COMMIT_ENTRY,
            self.value(),
            self.payload(),
            terms,
        )
    }
}
