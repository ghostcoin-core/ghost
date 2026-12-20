//! A payment for the public commitment carries no bearer authority.

use ghost_client::account::{
    AccessListEntry, AccountTxError, SCHEME_ML_DSA_44, SCHEME_RESCUE, SCHEME_RESCUE_KEY, verify_envelope,
};
use ghost_client::hash::keccak256;
use ghost_client::{
    Content, DATA_COMMIT_ENTRY, DATA_RESERVE_WEI, DataFundingError as Error, DataFundingTerms,
    PreparedDataCommit, WalletSeed, prepare_data_commit,
};
use rand::{SeedableRng, rngs::StdRng};

fn prepare(rng: &mut StdRng) -> PreparedDataCommit {
    let content = Content::new((0..=255).collect());
    let (_, request) = prepare_data_commit(1234, &content, rng).unwrap();
    request
}

fn terms(sender: [u8; 20], scheme: u16) -> DataFundingTerms {
    DataFundingTerms {
        chain_id: 1234,
        genesis_hash: [0x5c; 32],
        sender,
        scheme,
        nonce: 8,
        max_priority_fee_per_gas: 200_000_000,
        max_fee_per_gas: 3_000_000_000,
        debit_limit: DATA_RESERVE_WEI + 2_000_000_000_000_000,
    }
}

#[test]
fn the_payer_checks_the_actual_signed_bytes_for_each_scheme() {
    let mut rng = StdRng::seed_from_u64(52);
    let prepared = prepare(&mut rng);
    let seed = WalletSeed::generate(&mut rng);
    let ordinary = seed.account(1);
    let dual = seed.rescue_account(1);
    let byte_cost = prepared
        .payload()
        .iter()
        .map(|&b| if b == 0 { 4u64 } else { 16 })
        .sum::<u64>();
    assert_eq!(
        DATA_COMMIT_ENTRY
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>(),
        "67686f7374000000000000000000000000000007",
    );
    for (sender, scheme, extra) in [
        (*ordinary.address(), SCHEME_ML_DSA_44, 62_744),
        (*dual.address(), SCHEME_RESCUE_KEY, 63_256),
        (*dual.address(), SCHEME_RESCUE, 159_232),
    ] {
        let chosen = terms(sender, scheme);
        let payment = prepared.funding(chosen).unwrap();
        let tx = payment.transaction();
        assert_eq!(tx.chain_id, 1234);
        assert_eq!(tx.nonce, chosen.nonce);
        assert_eq!(tx.to, Some(DATA_COMMIT_ENTRY));
        assert_eq!(tx.value, DATA_RESERVE_WEI);
        assert_eq!(tx.data, prepared.payload());
        assert!(tx.access_list.is_empty());
        assert_eq!(tx.max_fee_per_gas, chosen.max_fee_per_gas);
        assert_eq!(tx.max_priority_fee_per_gas, chosen.max_priority_fee_per_gas);
        assert_eq!(tx.gas_limit, 21_000 + 200_000 + byte_cost + extra);
        assert_eq!(
            payment.max_debit(),
            DATA_RESERVE_WEI + u128::from(tx.gas_limit) * chosen.max_fee_per_gas
        );
        assert_eq!(*payment.genesis_hash(), chosen.genesis_hash);
        let signed = match scheme {
            SCHEME_ML_DSA_44 => ordinary.sign(tx, payment.genesis_hash(), &mut rng),
            SCHEME_RESCUE_KEY => dual.sign(tx, payment.genesis_hash(), &mut rng),
            _ => dual.sign_rescue(tx, payment.genesis_hash(), &mut rng),
        };
        assert_eq!(
            payment.verify(&signed.envelope).unwrap(),
            keccak256(&signed.envelope)
        );
        assert_eq!(payment.verify(&signed.envelope), Ok(signed.hash));
        if scheme == SCHEME_RESCUE {
            // One address, two possible signatures. Even a valid signature
            // over the exact requested fields must use the intended scheme.
            let other = dual.sign(tx, payment.genesis_hash(), &mut rng);
            assert_eq!(signed.sender, other.sender);
            assert_eq!(payment.verify(&other.envelope), Err(Error::Mismatch));
        }
    }
}

#[test]
fn no_request_with_a_different_network_or_excessive_debit() {
    let mut rng = StdRng::seed_from_u64(6102);
    let prepared = prepare(&mut rng);
    let t = terms([1; 20], SCHEME_ML_DSA_44);
    let check = |terms| prepared.funding(terms).err();
    assert_eq!(check(DataFundingTerms { chain_id: 5, ..t }), Some(Error::Network));
    assert_eq!(
        check(DataFundingTerms {
            genesis_hash: [0; 32],
            ..t
        }),
        Some(Error::Network)
    );
    assert_eq!(
        check(DataFundingTerms { nonce: u64::MAX, ..t }),
        Some(Error::Nonce)
    );
    assert_eq!(check(DataFundingTerms { scheme: 2, ..t }), Some(Error::Scheme));
    assert_eq!(
        check(DataFundingTerms {
            max_fee_per_gas: 1,
            ..t
        }),
        Some(Error::Fee)
    );
    let payment = prepared.funding(t).unwrap();
    assert_eq!(
        check(DataFundingTerms {
            debit_limit: payment.max_debit(),
            ..t
        }),
        None
    );
    assert_eq!(
        check(DataFundingTerms {
            debit_limit: payment.max_debit() - 1,
            ..t
        }),
        Some(Error::DebitLimit)
    );
    let gas = u128::from(payment.transaction().gas_limit);
    for cap in [u128::MAX, u128::MAX / gas] {
        let high = DataFundingTerms {
            max_fee_per_gas: cap,
            debit_limit: u128::MAX,
            ..t
        };
        assert_eq!(check(high), Some(Error::DebitLimit));
    }
}

#[test]
fn even_a_valid_signature_does_not_allow_a_different_payment() {
    let mut rng = StdRng::seed_from_u64(604);
    let prepared = prepare(&mut rng);
    let other = prepare(&mut rng);
    let seed = WalletSeed::generate(&mut rng);
    let payer = seed.account(0);
    let t = terms(*payer.address(), SCHEME_ML_DSA_44);
    let request = prepared.funding(t).unwrap();
    let tx = request.transaction();
    let other_sender = seed.account(1).sign(tx, &t.genesis_hash, &mut rng);
    assert_eq!(request.verify(&other_sender.envelope), Err(Error::Mismatch));
    for change in 0..10 {
        let mut changed = tx.clone();
        match change {
            0 => changed.to = None,
            1 => changed.to.as_mut().unwrap()[19] -= 1,
            2 => changed.nonce += 1,
            3 => changed.value -= 1,
            4 => changed.gas_limit += 1,
            5 => changed.max_priority_fee_per_gas += 1,
            6 => changed.max_fee_per_gas += 1,
            7 => changed.data = other.payload().to_vec(),
            8 => changed.data.push(0),
            _ => changed.access_list.push(AccessListEntry {
                address: [1; 20],
                storage_keys: vec![],
            }),
        }
        let signed = payer.sign(&changed, &t.genesis_hash, &mut rng);
        assert!(verify_envelope(&signed.envelope, t.chain_id, &t.genesis_hash).is_ok());
        assert_eq!(request.verify(&signed.envelope), Err(Error::Mismatch));
    }
    let mut wrong_chain = tx.clone();
    wrong_chain.chain_id += 1;
    let signed = payer.sign(&wrong_chain, &t.genesis_hash, &mut rng);
    assert_eq!(
        request.verify(&signed.envelope),
        Err(Error::Envelope(AccountTxError::ChainId))
    );
    let wrong_genesis = payer.sign(tx, &[4; 32], &mut rng);
    assert_eq!(
        request.verify(&wrong_genesis.envelope),
        Err(Error::Envelope(AccountTxError::Signature))
    );
}

#[test]
fn refuse_invalid_envelopes_before_submission() {
    let mut rng = StdRng::seed_from_u64(3761);
    let prepared = prepare(&mut rng);
    let payer = WalletSeed::generate(&mut rng).account(0);
    let t = terms(*payer.address(), SCHEME_ML_DSA_44);
    let payment = prepared.funding(t).unwrap();
    let mut bytes = payer
        .sign(payment.transaction(), payment.genesis_hash(), &mut rng)
        .envelope;
    assert!(payment.verify(&bytes).is_ok());
    assert!(payment.verify(&bytes[..bytes.len() - 1]).is_err());
    bytes.push(0);
    assert!(payment.verify(&bytes).is_err());
    bytes.pop();
    *bytes.last_mut().unwrap() ^= 1;
    assert_eq!(
        payment.verify(&bytes),
        Err(Error::Envelope(AccountTxError::Signature))
    );
    bytes[0] = 0x51;
    assert_eq!(payment.verify(&bytes), Err(Error::Envelope(AccountTxError::Type)));
    bytes.resize(12_000, 0);
    assert_eq!(
        payment.verify(&bytes),
        Err(Error::Envelope(AccountTxError::Length))
    );
}

#[test]
fn backup_check_authorizes_only_the_original_request() {
    use ghost_client::{DataBackupError as Check, DataCopyError, prepare_data_with_copy};

    let mut rng = StdRng::seed_from_u64(672);
    let payer = WalletSeed::generate(&mut rng).account(8);
    let chosen = terms(*payer.address(), SCHEME_ML_DSA_44);
    for size in [0, 1, 65_537] {
        let original = || Content::new((0..=255).cycle().take(size).collect());
        let file = original();
        let (key, prepared, sealed) =
            prepare_data_with_copy(chosen.chain_id, &file, &mut rng).unwrap();
        let digits = key.format_groups();
        let words = key.format_words().unwrap();
        let (other, second, different) =
            prepare_data_with_copy(chosen.chain_id, &file, &mut rng).unwrap();
        drop((key, file));
        let file = original();
        let mut saved = sealed.into_bytes();
        let authorize =
            |copy: &[u8]| prepared.checked_funding(digits.as_str(), &file, Some(copy), chosen);
        let ordinary = prepared.funding(chosen).unwrap();
        let expected = ordinary.transaction();
        for text in [digits.as_str(), words.as_str()] {
            for copy in [None, Some(saved.as_slice())] {
                let checked = prepared.checked_funding(text, &file, copy, chosen).unwrap();
                assert_eq!(checked.transaction(), expected);
                assert_eq!(checked.max_debit(), ordinary.max_debit());
                assert_eq!(checked.genesis_hash(), ordinary.genesis_hash());
            }
        }
        let invalid = Some(Check::Copy(DataCopyError::InvalidCopy));
        assert_eq!(authorize(different.as_bytes()).err(), invalid);
        for length in [0, 23, 24, 39, saved.len() - 1] {
            assert_eq!(authorize(&saved[..length]).err(), invalid);
        }
        saved.push(0);
        assert_eq!(authorize(&saved).err(), invalid);
        saved.pop();
        for index in [
            0,
            23,
            24,
            saved.len() / 2,
            saved.len() - 17,
            saved.len() - 1,
        ] {
            saved[index] ^= 1;
            assert_eq!(authorize(&saved).err(), invalid);
            saved[index] ^= 1;
        }
        for text in ["", other.format_groups().as_str()] {
            assert_eq!(
                prepared.checked_funding(text, &file, None, chosen).err(),
                Some(Check::Backup)
            );
        }
        assert_eq!(
            second
                .checked_funding(digits.as_str(), &file, Some(&saved), chosen)
                .err(),
            Some(Check::Backup)
        );
        for len in [size + 1, size] {
            if len == 0 {
                continue;
            }
            let different = Content::new(vec![99; len]);
            assert_eq!(
                prepared
                    .checked_funding(digits.as_str(), &different, None, chosen)
                    .err(),
                Some(Check::Content)
            );
        }
        for (bad, reason) in [
            (
                DataFundingTerms {
                    chain_id: chosen.chain_id + 1,
                    ..chosen
                },
                Error::Network,
            ),
            (
                DataFundingTerms {
                    genesis_hash: [0; 32],
                    ..chosen
                },
                Error::Network,
            ),
            (
                DataFundingTerms {
                    debit_limit: ordinary.max_debit() - 1,
                    ..chosen
                },
                Error::DebitLimit,
            ),
        ] {
            assert_eq!(
                prepared
                    .checked_funding(digits.as_str(), &file, Some(&saved), bad)
                    .err(),
                Some(Check::Funding(reason))
            );
        }
        let payment = authorize(&saved).unwrap();
        let signed = payer.sign(payment.transaction(), payment.genesis_hash(), &mut rng);
        assert_eq!(payment.verify(&signed.envelope), Ok(signed.hash));
        assert_eq!(ordinary.verify(&signed.envelope), Ok(signed.hash));
    }
}

#[test]
fn original_bytes_are_checked_even_without_an_encrypted_copy() {
    let mut rng = StdRng::seed_from_u64(9812);
    let file = Content::new(vec![7, 0, 5]);
    let (key, prepared) = prepare_data_commit(1234, &file, &mut rng).unwrap();
    let words = key.format_words().unwrap();
    let chosen = terms([5; 20], SCHEME_RESCUE_KEY);
    let request = prepared
        .checked_funding(words.as_str(), &file, None, chosen)
        .unwrap();
    assert_eq!(request.transaction().data, prepared.payload());
    for wrong in [vec![7, 5], vec![7, 0, 4], vec![7, 0, 5, 0]] {
        let contents = Content::new(wrong);
        assert_eq!(
            prepared
                .checked_funding(words.as_str(), &contents, None, chosen)
                .err(),
            Some(ghost_client::DataBackupError::Content)
        );
    }
}
