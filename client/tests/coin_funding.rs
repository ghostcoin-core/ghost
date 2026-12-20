//! A saved key is needed for the holder's check, never by the payer.

use ghost_client::account::{AccessListEntry, SCHEME_ML_DSA_44, SCHEME_RESCUE, SCHEME_RESCUE_KEY};
use ghost_client::commit::salted_coin_commitment;
use ghost_client::{
    Amount, COIN_COMMIT_ENTRY, Capsule, CoinCommitError, CommitFundingError as Error, CommitFundingTerms,
    Content, Current, DATA_COMMIT_ENTRY, DATA_RESERVE_WEI, Fingerprint, PhantomKey, Rule, Salt, TreeLeaf,
    V_MAX, WalletSeed, key_lookup_tag, prepare_coin_commit, prepare_data_commit, restore_coins,
};
use rand::{SeedableRng, rngs::StdRng};

const CHAIN: u64 = 7777001;

fn terms(sender: [u8; 20], scheme: u16) -> CommitFundingTerms {
    CommitFundingTerms {
        chain_id: CHAIN,
        genesis_hash: [17; 32],
        sender,
        scheme,
        nonce: 17,
        max_priority_fee_per_gas: 100_000_000,
        max_fee_per_gas: 2_000_000_000,
        debit_limit: u128::MAX,
    }
}

#[test]
fn both_backup_views_recover_the_coin_in_the_actual_payload() {
    let mut rng = StdRng::seed_from_u64(8312);
    assert!(Amount::new(V_MAX + 1).is_err());
    let zero = Amount::new(0).unwrap();
    assert_eq!(
        prepare_coin_commit(CHAIN, zero, &mut rng).err(),
        Some(CoinCommitError::Empty)
    );
    for value in [1, DATA_RESERVE_WEI, V_MAX] {
        let amount = Amount::new(value).unwrap();
        let (key, draft) = prepare_coin_commit(CHAIN, amount, &mut rng).unwrap();
        let words = key.format_words().unwrap();
        let digits = key.format_groups();
        drop(key);
        let wrong = PhantomKey::generate_default(&mut rng).format_groups();
        for bad in [wrong.as_str(), "", "invalid backup"] {
            assert_eq!(
                draft.check_backup(bad, CHAIN, amount).err(),
                Some(CoinCommitError::Backup)
            );
        }
        assert_eq!(
            draft.check_backup(words.as_str(), CHAIN + 1, amount).err(),
            Some(CoinCommitError::Intent)
        );
        assert_eq!(
            draft.check_backup(digits.as_str(), CHAIN, zero).err(),
            Some(CoinCommitError::Intent)
        );
        let prepared = draft.check_backup(words.as_str(), CHAIN, amount).unwrap();
        let restored = draft.check_backup(digits.as_str(), CHAIN, amount).unwrap();
        assert_eq!(prepared.payload(), restored.payload());
        assert_eq!(restored.value(), amount);
        assert_eq!(restored.chain_id(), CHAIN);

        let backup = PhantomKey::parse(digits.as_str()).unwrap();
        let payload = restored.payload();
        assert_eq!(&payload[..2], &[0, 3]);
        let fingerprint = Fingerprint::from_bytes(payload[2..34].try_into().unwrap());
        let salt = Salt::from_bytes(payload[34..50].try_into().unwrap());
        let commitment = salted_coin_commitment(&fingerprint, amount);
        assert_eq!(commitment, prepared.leaf());
        assert_eq!(&payload[430..], &key_lookup_tag(&backup, 0));
        let leaf = TreeLeaf {
            commitment,
            note: payload[50..430].try_into().unwrap(),
            salt: Some(salt),
        };
        let history = restore_coins(&backup, CHAIN, 0, &[leaf], &[]).unwrap();
        let Current::One(found) = history.current else {
            panic!("expected one recovered coin");
        };
        assert_eq!(found.amount, amount);
        assert_eq!(found.number, 0);
        assert_eq!(found.salt, salt);
        assert_eq!(found.commitment, prepared.leaf());
        assert!(found.rule == Rule::EMPTY && found.capsule == Capsule::empty());
    }
}

#[test]
fn approve_the_exact_coin_and_maximum_debit_in_each_account_mode() {
    let mut rng = StdRng::seed_from_u64(5934);
    let amount = Amount::new(V_MAX).unwrap();
    let (key, draft) = prepare_coin_commit(CHAIN, amount, &mut rng).unwrap();
    let coin = draft
        .check_backup(key.format_groups().as_str(), CHAIN, amount)
        .unwrap();
    drop(key);
    let payer = WalletSeed::generate(&mut rng);
    let plain = payer.account(2);
    let dual = payer.rescue_account(2);
    let mut expected_entry = [0; 20];
    expected_entry[..5].copy_from_slice(b"ghost");
    expected_entry[19] = 5;
    assert_eq!(COIN_COMMIT_ENTRY, expected_entry);
    assert_ne!(COIN_COMMIT_ENTRY, DATA_COMMIT_ENTRY);
    for (sender, scheme, surcharge) in [
        (*plain.address(), SCHEME_ML_DSA_44, 62_744),
        (*dual.address(), SCHEME_RESCUE_KEY, 63_256),
        (*dual.address(), SCHEME_RESCUE, 159_232),
    ] {
        let mut chosen = terms(sender, scheme);
        let byte_cost = coin
            .payload()
            .iter()
            .map(|&b| if b == 0 { 4u64 } else { 16 })
            .sum::<u64>();
        let gas = 21_000 + 200_000 + byte_cost + surcharge;
        let limit = V_MAX + u128::from(gas) * chosen.max_fee_per_gas;
        chosen.debit_limit = limit - 1;
        assert_eq!(coin.funding(chosen).err(), Some(Error::DebitLimit));
        chosen.debit_limit = limit;
        let request = coin.funding(chosen).unwrap();
        assert_eq!(request.max_debit(), limit);
        assert_eq!(request.genesis_hash(), &chosen.genesis_hash);
        let tx = request.transaction();
        assert_eq!(tx.to, Some(COIN_COMMIT_ENTRY));
        assert_eq!(tx.chain_id, CHAIN);
        assert_eq!(tx.gas_limit, gas);
        assert_eq!(tx.max_fee_per_gas, chosen.max_fee_per_gas);
        assert_eq!(tx.max_priority_fee_per_gas, chosen.max_priority_fee_per_gas);
        assert_eq!(tx.nonce, chosen.nonce);
        assert_eq!(tx.value, V_MAX);
        assert_eq!(tx.data, coin.payload());
        assert!(tx.access_list.is_empty());
        let signed = match scheme {
            SCHEME_ML_DSA_44 => plain.sign(tx, request.genesis_hash(), &mut rng),
            SCHEME_RESCUE_KEY => dual.sign(tx, request.genesis_hash(), &mut rng),
            _ => dual.sign_rescue(tx, request.genesis_hash(), &mut rng),
        };
        assert_eq!(request.verify(&signed.envelope), Ok(signed.hash));
        assert!(
            request
                .verify(&signed.envelope[..signed.envelope.len() - 1])
                .is_err()
        );
        if scheme == SCHEME_RESCUE {
            let wrong = dual.sign(tx, request.genesis_hash(), &mut rng);
            assert_eq!(request.verify(&wrong.envelope), Err(Error::Mismatch));
        }
    }
}

#[test]
fn the_payer_rejects_a_substituted_payment_even_with_the_same_amount_and_signer() {
    let mut rng = StdRng::seed_from_u64(4981);
    let amount = Amount::new(DATA_RESERVE_WEI).unwrap();
    let (key, draft) = prepare_coin_commit(CHAIN, amount, &mut rng).unwrap();
    let coin = draft
        .check_backup(key.format_groups().as_str(), CHAIN, amount)
        .unwrap();
    let sender = WalletSeed::generate(&mut rng).account(7);
    let settings = terms(*sender.address(), SCHEME_ML_DSA_44);
    let payment = coin.funding(settings).unwrap();
    let tx = payment.transaction();
    let mut signature_rng = StdRng::seed_from_u64(88);
    let mut sign =
        |fields: &ghost_client::AccountTx| sender.sign(fields, payment.genesis_hash(), &mut signature_rng);
    let signed = sign(tx);
    assert_eq!(payment.verify(&signed.envelope), Ok(signed.hash));
    let (_, data) = prepare_data_commit(CHAIN, &Content::new(vec![7]), &mut rng).unwrap();
    let other = data.funding(settings).unwrap();
    assert_eq!(tx.value, other.transaction().value);
    assert_eq!(
        payment.verify(&sign(other.transaction()).envelope),
        Err(Error::Mismatch)
    );
    assert_eq!(other.verify(&signed.envelope), Err(Error::Mismatch));

    let (second, next) = prepare_coin_commit(CHAIN, amount, &mut rng).unwrap();
    let next = next
        .check_backup(second.format_groups().as_str(), CHAIN, amount)
        .unwrap();
    assert_ne!(coin.leaf(), next.leaf());
    let other = next.funding(settings).unwrap();
    assert_eq!(other.verify(&signed.envelope), Err(Error::Mismatch));
    for field in 0..6 {
        let mut changed = tx.clone();
        match field {
            0 => changed.value += 1,
            1 => changed.to = Some(DATA_COMMIT_ENTRY),
            2 => changed.nonce += 1,
            3 => changed.data[445] ^= 1,
            4 => changed.max_fee_per_gas += 1,
            _ => changed.access_list.push(AccessListEntry {
                address: [9; 20],
                storage_keys: vec![],
            }),
        }
        assert_eq!(payment.verify(&sign(&changed).envelope), Err(Error::Mismatch));
    }
    let invalid = |edit: fn(&mut CommitFundingTerms)| {
        let mut chosen = settings;
        edit(&mut chosen);
        coin.funding(chosen).err()
    };
    assert_eq!(invalid(|t| t.chain_id += 1), Some(Error::Network));
    assert_eq!(invalid(|t| t.genesis_hash.fill(0)), Some(Error::Network));
    assert_eq!(invalid(|t| t.scheme = 0), Some(Error::Scheme));
    assert_eq!(invalid(|t| t.nonce = u64::MAX), Some(Error::Nonce));
    assert_eq!(
        invalid(|t| t.max_fee_per_gas = u128::MAX),
        Some(Error::DebitLimit)
    );
    assert_eq!(
        invalid(|t| t.max_priority_fee_per_gas = t.max_fee_per_gas + 1),
        Some(Error::Fee)
    );
}
