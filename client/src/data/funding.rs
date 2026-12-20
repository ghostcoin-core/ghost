//! Pay for a prepared data commitment from a separate account.
//! The signature authorizes this public debit. It confers no right to
//! reveal the data, revoke the commitment or answer a holding challenge.

use core::fmt;

use super::PreparedDataCommit;
use crate::SALTED_COMMIT_DATA_BYTES;
use crate::account::{
    ACCOUNT_EXTRA_GAS, AccountTx, AccountTxError, RESCUE_PUBLIC_KEY_BYTES, SCHEME_ML_DSA_44, SCHEME_RESCUE,
    SCHEME_RESCUE_KEY, SIG_BYTE_GAS, SIGNATURE_BYTES, SLH_DSA_SIGNATURE_BYTES, VERIFY_GAS_ML_DSA_44,
    verify_envelope,
};

/// Top-level data commit entry of the node pinned in webapp/test/e2e/NODE_COMMIT.
pub const DATA_COMMIT_ENTRY: [u8; 20] = [
    0x67, 0x68, 0x6f, 0x73, 0x74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7,
];

// The pinned node's params/ghost/privaccounts.go and accounttx.go.
const COMMIT_EXECUTION_GAS: u64 = 200_000;
const VERIFY_GAS_SLH_DSA: u64 = 12_000;

// In addition to the key, signature and fixed-width payload, the
// address, scheme, six integers (at most 72 bytes), empty access list and
// all type and RLP prefixes together fit in 256 bytes. Bound the untrusted
// return before the general decoder builds any vectors.
const MAX_ENVELOPE: usize =
    RESCUE_PUBLIC_KEY_BYTES + SLH_DSA_SIGNATURE_BYTES + SALTED_COMMIT_DATA_BYTES + 256;

/// Choices made by the payer before handing the request to a signer.
/// Use the payer's own network settings and debit limit. All prices and
/// totals are in wei. The account and the bearer key are independent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DataFundingTerms {
    /// Chain identifier expected by the payer.
    pub chain_id: u64,
    /// Trusted genesis hash, for example from a checked chain.
    pub genesis_hash: [u8; 32],
    /// Public address of the intended funding account.
    pub sender: [u8; 20],
    /// The intended signing scheme, including the choice of normal or
    /// rescue signature when the same account can use either. Use
    /// [`SCHEME_ML_DSA_44`], [`SCHEME_RESCUE_KEY`] or [`SCHEME_RESCUE`].
    pub scheme: u16,
    pub nonce: u64,
    pub max_priority_fee_per_gas: u128,
    pub max_fee_per_gas: u128,
    /// Upper bound on the reserve plus the full gas limit at the fee cap.
    pub debit_limit: u128,
}

/// A payment request retained by the payer through signature verification.
pub struct DataFunding {
    tx: AccountTx,
    terms: DataFundingTerms,
    max_debit: u128,
}

/// Why a commitment could not be funded or a signed response was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DataFundingError {
    /// Wrong chain for the encrypted note or missing signing domain.
    Network,
    /// This account signature scheme is unsupported.
    Scheme,
    /// The account nonce cannot be incremented.
    Nonce,
    /// The priority cap exceeds the fee cap.
    Fee,
    /// The maximum debit exceeds the limit or does not fit in a u128.
    DebitLimit,
    /// The returned envelope failed decoding or signature verification.
    Envelope(AccountTxError),
    /// A valid signature for a different sender, scheme or transaction.
    Mismatch,
}

impl fmt::Display for DataFundingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Network => "the data commitment needs the matching chain and a genesis hash",
            Self::Scheme => "unsupported data funding scheme",
            Self::Nonce => "the account nonce cannot be incremented",
            Self::Fee => "the priority fee exceeds the fee cap",
            Self::DebitLimit => "the reserve and maximum fee exceed the debit limit",
            Self::Envelope(e) => return e.fmt(f),
            Self::Mismatch => "the signed payment differs from the data funding request",
        })
    }
}

impl std::error::Error for DataFundingError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Envelope(e) => Some(e),
            _ => None,
        }
    }
}

impl PreparedDataCommit {
    /// Prepare the exact account transaction for this commitment, using
    /// the pinned node's intrinsic gas pricing and an empty access list.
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
        if terms.chain_id != self.chain_id() || terms.genesis_hash == [0; 32] {
            return Err(DataFundingError::Network);
        }
        if terms.nonce == u64::MAX {
            return Err(DataFundingError::Nonce);
        }
        if terms.max_priority_fee_per_gas > terms.max_fee_per_gas {
            return Err(DataFundingError::Fee);
        }
        let extra = match terms.scheme {
            SCHEME_ML_DSA_44 => ACCOUNT_EXTRA_GAS,
            SCHEME_RESCUE_KEY => {
                SIG_BYTE_GAS * (2 + RESCUE_PUBLIC_KEY_BYTES + SIGNATURE_BYTES) as u64 + VERIFY_GAS_ML_DSA_44
            }
            SCHEME_RESCUE => {
                SIG_BYTE_GAS * (2 + RESCUE_PUBLIC_KEY_BYTES + SLH_DSA_SIGNATURE_BYTES) as u64
                    + VERIFY_GAS_SLH_DSA
            }
            _ => return Err(DataFundingError::Scheme),
        };
        let bytes: u64 = self.payload().iter().map(|&b| if b == 0 { 4 } else { 16 }).sum();
        let gas_limit = 21_000 + bytes + extra + COMMIT_EXECUTION_GAS;
        let value = self.value().wei();
        let max_debit = terms
            .max_fee_per_gas
            .checked_mul(u128::from(gas_limit))
            .and_then(|cost| value.checked_add(cost))
            .filter(|&debit| debit <= terms.debit_limit)
            .ok_or(DataFundingError::DebitLimit)?;
        let tx = AccountTx {
            chain_id: self.chain_id(),
            nonce: terms.nonce,
            max_priority_fee_per_gas: terms.max_priority_fee_per_gas,
            max_fee_per_gas: terms.max_fee_per_gas,
            gas_limit,
            to: Some(DATA_COMMIT_ENTRY),
            value,
            data: self.payload().to_vec(),
            access_list: Vec::new(),
        };
        Ok(DataFunding { tx, terms, max_debit })
    }
}

impl DataFunding {
    /// The exact unsigned fields for the account signer.
    pub fn transaction(&self) -> &AccountTx {
        &self.tx
    }

    /// Signing domain for this payment.
    pub fn genesis_hash(&self) -> &[u8; 32] {
        &self.terms.genesis_hash
    }

    /// Reserve plus gas limit times fee cap, in wei.
    pub fn max_debit(&self) -> u128 {
        self.max_debit
    }

    /// Check the actual signed bytes against the retained request and
    /// return their transaction hash. Only submit those same bytes. Ignore
    /// any sender, decoded fields or hash supplied alongside them.
    /// Success does not imply submission, inclusion or settlement.
    pub fn verify(&self, envelope: &[u8]) -> Result<[u8; 32], DataFundingError> {
        if envelope.len() > MAX_ENVELOPE {
            return Err(DataFundingError::Envelope(AccountTxError::Length));
        }
        let signed = verify_envelope(envelope, self.tx.chain_id, self.genesis_hash())
            .map_err(DataFundingError::Envelope)?;
        if signed.sender != self.terms.sender || signed.scheme != self.terms.scheme || signed.tx != self.tx {
            return Err(DataFundingError::Mismatch);
        }
        Ok(signed.hash)
    }
}
