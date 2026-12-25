//! From an ordinary account's public payload to an authorized data spend.
use super::*;
use ghost_client::{
    DATA_RESERVE_WEI, DataError, DataRevealTerms, PreparedDataCommit, check_data_commit_value, decrypt_note,
    key_lookup_tag, prepare_data_commit,
};
use ghost_proofs::{EMPTY_RULE, PROTOCOL_VERSION_1, verify_salted_data_reveal};

#[path = "data_copy.rs"]
mod copy;

fn decode(prepared: &PreparedDataCommit) -> TreeLeaf {
    let payload = prepared.payload();
    assert_eq!(payload.len(), 446);
    assert_eq!(payload[..2], ghost_client::SALTED_COMMIT_FORMAT_VERSION);
    TreeLeaf {
        commitment: prepared.leaf(),
        salt: Some(Salt::from_bytes(payload[34..50].try_into().unwrap())),
        note: payload[50..430].try_into().unwrap(),
    }
}

#[test]
fn each_payload_has_its_own_key_and_an_authenticated_salted_note() {
    let mut rng = StdRng::seed_from_u64(123);
    for bytes in [vec![], vec![0], (0..=255).cycle().take(65537).collect()] {
        let content = Content::new(bytes);
        let (key, prepared) = prepare_data_commit(CHAIN_ID, &content, &mut rng).unwrap();
        let (other, again) = prepare_data_commit(CHAIN_ID, &content, &mut rng).unwrap();
        assert_eq!(prepared.chain_id(), CHAIN_ID);
        assert_eq!(prepared.value().wei(), DATA_RESERVE_WEI);
        assert_eq!(check_data_commit_value(prepared.value().wei()), Ok(()));
        assert_ne!(prepared.leaf(), again.leaf());
        let leaf = decode(&prepared);
        let salt = leaf.salt.unwrap();
        assert_ne!(leaf.salt, decode(&again).salt);
        let expected = key.data_commit_with_salt(&content, Rule::EMPTY, salt).unwrap();
        let payload = prepared.payload();
        assert_eq!(leaf.commitment, expected.commitment);
        assert_eq!(&payload[2..34], expected.fingerprint.as_bytes());
        assert_eq!(&payload[430..], &key_lookup_tag(&key, 0));
        assert_ne!(&payload[430..], &again.payload()[430..]);
        let recovered = PhantomKey::parse(key.format_groups().as_str()).unwrap();
        let note_key = recovered.note_key();
        let note = decrypt_note(&note_key, CHAIN_ID, &leaf.commitment, &leaf.note).unwrap();
        assert_eq!(note.type_tag, DATA_V2);
        assert_eq!(note.number, 0);
        assert_eq!(note.amount.wei(), 0);
        assert_eq!(note.rule, Rule::EMPTY);
        assert_eq!(note.salt, salt);
        assert_eq!(note.content_length, content.len() as u64);
        assert!(note.content_fingerprint == content.fingerprint());
        assert!(decrypt_note(&other.note_key(), CHAIN_ID, &leaf.commitment, &leaf.note).is_err());
        assert!(decrypt_note(&note_key, CHAIN_ID + 1, &leaf.commitment, &leaf.note).is_err());
        assert!(decrypt_note(&note_key, CHAIN_ID, &again.leaf(), &leaf.note).is_err());
    }
}

#[test]
fn compare_a_new_reader_with_a_record_recovered_from_checked_receipts() {
    use std::io::{self, Read};

    struct Failed;
    impl Read for Failed {
        fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
            Err(io::ErrorKind::UnexpectedEof.into())
        }
    }

    let mut sampler = sampler();
    let mut rng = StdRng::seed_from_u64(813);
    let bytes = (0..=255).cycle().take(8193).collect::<Vec<u8>>();
    let (key, prepared) = ghost_client::prepare_data_commit_from_reader(
        CHAIN_ID, bytes.len() as u64, bytes.as_slice(), &mut rng,
    ).unwrap();
    let leaf = decode(&prepared);
    let root = data_root(std::slice::from_ref(&leaf));
    let block = receipt(1, &[commit(0, &leaf)]);
    let entries = vec![(vec![block], root), (vec![], root), (vec![], root)];
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    let (chain, blocks) = history(&mut sampler, entries, empty);
    let records = chain.restore_data_from_receipts(&key, CHAIN_ID, 1, blocks).unwrap();
    let record = &records[0];
    assert_eq!(record.matches_reader(bytes.as_slice()), Ok(true));
    assert_eq!(record.matches_reader(&bytes[1..]), Ok(false));
    assert_eq!(record.matches_reader(bytes.as_slice().chain(io::repeat(0))), Ok(false));
    assert_eq!(record.matches_reader(bytes.as_slice().chain(Failed)), Err(DataError::Read));
    let mut changed = bytes;
    changed[8192] ^= 1;
    assert_eq!(record.matches_reader(changed.as_slice()), Ok(false));
}

#[test]
fn recovered_digits_authorize_either_purpose_without_a_file_or_raw_opening() {
    let mut sampler = sampler();
    let mut rng = StdRng::seed_from_u64(165);
    let (original, prepared, copy) =
        ghost_client::prepare_data_with_copy(CHAIN_ID, &Content::new(vec![0x80, 0, 0xff]), &mut rng).unwrap();
    drop(copy);
    let digits = original.format_groups();
    drop(original);
    let key = PhantomKey::parse(digits.as_str()).unwrap();
    let a = example(EXAMPLE, &mut rng);
    let b = decode(&prepared);
    let root = data_root(&[a.clone(), b.clone()]);
    let commits = receipt(1, &[commit(0, &a), commit(1, &b)]);
    let mut entries = vec![(vec![commits], root), (vec![], root), (vec![], root)];
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    let (before, blocks) = history(&mut sampler, entries.clone(), empty);
    let other_record = restore(&before, &blocks, 1).unwrap();
    let records = before.restore_data_from_receipts(&key, CHAIN_ID, 1, blocks).unwrap();
    assert_eq!(records.len(), 1);
    let found = &records[0];
    assert_eq!(found.position(), 1);
    assert_eq!(found.chain_id(), CHAIN_ID);
    assert_eq!(found.commit().commitment, prepared.leaf());
    // An unrelated funding account signs only the public commit.
    let mut pay_rng = StdRng::seed_from_u64(402);
    let payer = ghost_client::WalletSeed::generate(&mut pay_rng).account(1);
    let funding = prepared
        .funding(ghost_client::DataFundingTerms {
            chain_id: CHAIN_ID,
            genesis_hash: before.expected_genesis_hash(),
            sender: *payer.address(),
            scheme: ghost_client::account::SCHEME_ML_DSA_44,
            nonce: 0,
            max_priority_fee_per_gas: 1,
            max_fee_per_gas: 2_000_000_000,
            debit_limit: DATA_RESERVE_WEI + 1_000_000_000_000_000,
        })
        .unwrap();
    let signed = payer.sign(funding.transaction(), funding.genesis_hash(), &mut pay_rng);
    drop(payer);
    assert_eq!(funding.verify(&signed.envelope), Ok(signed.hash));
    let c = found.commit();
    for raw in [&signed.envelope, &entries[0].0[0]] {
        fields::no_key(raw, &key);
        assert!(!fields::contains(raw, c.content_fingerprint.as_bytes()));
        assert!(!fields::contains(raw, c.marker.as_bytes()));
        assert!(fields::contains(raw, &b.note));
    }
    // The next block starts a window. The empty parent predicts a base fee
    // of 875,000,000. The earlier window began at 1,000,000,000.
    let current = before.data_reveal_fee().unwrap();
    assert_eq!(current.wei(), 28_515_241_747_969_078);
    let previous = Amount::new(32_588_847_707_826_578).unwrap();
    assert_eq!(before.check_data_reveal_fee(previous), Ok(()));
    // Model a change of tip during proving. The fixture's fourth header
    // has the original base fee, so only the second quote still matches.
    entries.push((vec![], root));
    let (later, blocks) = history(&mut sampler, entries, empty);
    let fresh = later.restore_data_from_receipts(&key, CHAIN_ID, 1, blocks).unwrap();
    assert_eq!(later.data_reveal_fee(), Ok(previous));
    let mut outcomes = Vec::new();
    for (purpose, party, fee, code) in
        [(DataPurpose::Reveal, [0x35; 20], current, 1), (DataPurpose::Revoke, [0; 20], previous, 2)]
    {
        let terms = DataRevealTerms { purpose, party, fee };
        let built = found.prove_data_reveal(&before, &key, terms, &mut rng).unwrap();
        let params = built.params();
        assert_eq!(params.domain, before.expected_genesis_hash());
        assert_eq!(params.chain_id, CHAIN_ID.to_be_bytes());
        assert_eq!(params.version, PROTOCOL_VERSION_1);
        let tx = built.statement();
        assert_eq!(tx.purpose, purpose);
        assert_eq!(&tx.party[..12], &[0; 12]);
        assert_eq!(&tx.party[12..], &party);
        assert_eq!(tx.fee, terms.fee.to_bytes());
        assert_eq!(tx.rule, EMPTY_RULE);
        assert_eq!(tx.root, root);
        assert_eq!(&tx.marker, found.commit().marker.as_bytes());
        assert_eq!(&tx.cf, found.commit().content_fingerprint.as_bytes());
        verify_salted_data_reveal(params, tx, built.proof()).unwrap();

        let bytes = built.encode_for(&before, found).unwrap();
        let (submitted, pending) = built.encode_tracked(&before, found).unwrap();
        assert!(submitted == bytes);
        let mut payload = vec![code];
        payload.extend(party);
        outcomes.push(crate::confirmation::reveal(&mut sampler, pending, &bytes, tx.marker, &payload, &[0, 1, 20]));
        fields::no_key(&bytes, &key);
        assert!(!fields::links_commit(&bytes, &key, c));
        assert!(!fields::contains(&bytes, &signed.sender));
        assert!(!fields::contains(&bytes, &signed.hash));
        // A deliberately linked output carrying the original leaf must fail.
        let linked = [&bytes[..43], c.commitment.as_bytes()].concat();
        assert!(fields::links_commit(&linked, &key, c));
        assert_eq!(bytes.len(), 1_638_747);
        assert_eq!(&bytes[..3], &[0x51, 0, 1]);
        assert_eq!(bytes[3..11], CHAIN_ID.to_be_bytes());
        assert_eq!(bytes[11..43], tx.marker);
        assert_eq!(bytes[43..75], tx.root);
        assert_eq!(bytes[75..106], [0; 31]);
        assert_eq!(bytes[106], code);
        assert_eq!(bytes[107..127], party);
        assert_eq!(bytes[127..159], [0; 32]);
        assert_eq!(bytes[159..191], tx.fee);
        let proof_slot = &bytes[191..1_638_591];
        let (proof, padding) = proof_slot.split_at(built.proof().as_bytes().len());
        assert!(proof == built.proof().as_bytes());
        assert!(padding.iter().all(|&byte| byte == 0));
        ghost_proofs::verify_salted_data_reveal_framed(params, tx, proof_slot).unwrap();
        assert_eq!(bytes[1_638_591..1_638_623], tx.cf);
        assert_eq!(bytes[1_638_623..], [0; 124]);
        assert_eq!(built.encode_for(&before, &other_record[0]).err(), Some(DataError::RecordMismatch));
        assert_eq!(built.encode_for(&later, found).err(), Some(DataError::WrongTip));
        if fee == current {
            assert_eq!(built.encode_for(&later, &fresh[0]).err(), Some(DataError::FeeWindow));
            assert_eq!(built.encode_tracked(&later, &fresh[0]).err(), Some(DataError::FeeWindow));
        } else {
            assert!(built.encode_for(&later, &fresh[0]).unwrap() == bytes);
        }
        let mut changed = tx.clone();
        changed.purpose =
            if purpose == DataPurpose::Reveal { DataPurpose::Revoke } else { DataPurpose::Reveal };
        assert!(verify_salted_data_reveal(params, &changed, built.proof()).is_err());
        let mut changed = tx.clone();
        changed.party[31] ^= 1;
        assert!(verify_salted_data_reveal(params, &changed, built.proof()).is_err());
        let other = ghost_proofs::ChainParams { domain: [5; 32], ..*params };
        assert!(verify_salted_data_reveal(&other, tx, built.proof()).is_err());
    }
    let [(released, payment), (revoked, revocation)] = outcomes.as_slice() else { panic!() };
    assert!(payment.settled_at(revoked).is_err());
    assert!(revocation.settled_at(released).is_err());
}

#[test]
fn proof_requires_the_holder_a_valid_reserve_and_a_current_unspent_record() {
    let mut sampler = sampler();
    let mut rng = StdRng::seed_from_u64(166);
    let a = example(EXAMPLE, &mut rng);
    let root = data_root(std::slice::from_ref(&a));
    let mut entries = vec![(vec![receipt(1, &[commit(0, &a)])], root), (vec![], root), (vec![], root)];
    let (before, blocks) =
        history(&mut sampler, entries.clone(), hex(field(TREES, "marker-set-empty", "root")));
    let records = restore(&before, &blocks, 1).unwrap();
    let found = &records[0];
    let terms = DataRevealTerms { purpose: DataPurpose::Revoke, party: [0; 20], fee: Amount::new(1).unwrap() };
    assert_eq!(found.prove_data_reveal(&before, &key(), terms, &mut rng).err(), Some(DataError::WrongKey));
    assert_eq!(found.prove_data_reveal(&before, &holder(), terms, &mut rng).err(), Some(DataError::FeeWindow));
    for wei in [0, DATA_RESERVE_WEI + 1] {
        let invalid = DataRevealTerms { fee: Amount::new(wei).unwrap(), ..terms };
        assert_eq!(found.prove_data_reveal(&before, &holder(), invalid, &mut rng).err(), Some(DataError::Fee));
    }
    let valid = DataRevealTerms { fee: before.data_reveal_fee().unwrap(), ..terms };
    let built = found.prove_data_reveal(&before, &holder(), valid, &mut rng).unwrap();
    entries[2].0.push(spend(1));
    let (other, blocks) = history(&mut sampler, entries, hex(field(TREES, "marker-set-one-marker", "root")));
    assert_eq!(found.prove_data_reveal(&other, &holder(), terms, &mut rng).err(), Some(DataError::WrongTip));
    let spent = restore(&other, &blocks, 1).unwrap();
    assert_eq!(spent[0].prove_data_reveal(&other, &holder(), terms, &mut rng).err(), Some(DataError::Spent));
    assert_eq!(built.encode_for(&other, &spent[0]).err(), Some(DataError::Spent));
    assert_eq!(built.encode_for(&other, found).err(), Some(DataError::WrongTip));
}

#[test]
fn the_checked_tail_must_contain_each_fee_reference_used() {
    let mut sampler = sampler();
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    let (early, _) = history(&mut sampler, vec![(vec![], data_root(&[])); 2], empty);
    let wrong = Amount::new(17).unwrap();
    assert_eq!(early.check_data_reveal_fee(wrong), Err(DataError::FeeWindow));
    let (later, _) = history(&mut sampler, vec![(vec![], data_root(&[])); 6], empty);
    assert_eq!(later.first_height(), 1);
    // Block 7 uses header 4. A nonmatching quote also requires header 0,
    // which is already outside the checked tail.
    assert_eq!(later.data_reveal_fee(), early.data_reveal_fee());
    assert_eq!(later.check_data_reveal_fee(later.data_reveal_fee().unwrap()), Ok(()));
    assert_eq!(later.check_data_reveal_fee(wrong), Err(DataError::FeeHeader));
}
