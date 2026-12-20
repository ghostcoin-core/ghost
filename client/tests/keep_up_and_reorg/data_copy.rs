//! File availability and the authority over a commitment are independent.
use super::*;
use ghost_client::{DataCopyError, prepare_data_with_copy};

#[test]
fn digits_and_checked_receipts_open_an_untrusted_off_chain_copy() {
    let mut rng = StdRng::seed_from_u64(413);
    let mut sampler = sampler();
    let empty = hex(field(TREES, "marker-set-empty", "root"));
    for size in [0, 1, 65_537] {
        let original = || (0..=255).cycle().take(size).collect::<Vec<u8>>();
        let content = Content::new(original());
        let (key, prepared, sealed) = prepare_data_with_copy(CHAIN_ID, &content, &mut rng).unwrap();
        let (other, again, different) = prepare_data_with_copy(CHAIN_ID, &content, &mut rng).unwrap();
        assert!(key.data_key().as_bytes() != other.data_key().as_bytes());
        assert_ne!(prepared.leaf(), again.leaf());
        assert_ne!(&sealed.as_bytes()[..24], &different.as_bytes()[..24]);
        assert_eq!(sealed.as_bytes().len(), size + 40);
        let digits = key.format_groups();
        let leaf = decode(&prepared);
        let root = data_root(std::slice::from_ref(&leaf));
        let entries = vec![(vec![receipt(1, &[commit(0, &leaf)])], root), (vec![], root), (vec![], root)];
        drop((content, prepared, key, leaf));

        let (chain, blocks) = history(&mut sampler, entries, empty);
        let recovered = PhantomKey::parse(digits.as_str()).unwrap();
        let matches = chain.restore_data_from_receipts(&recovered, CHAIN_ID, 1, blocks).unwrap();
        let [found] = &matches[..] else { panic!() };
        let mut copy = sealed.into_bytes();
        let open = |bytes: &[u8]| found.open_data_copy(&recovered, bytes);
        let invalid = |bytes: &[u8]| assert_eq!(open(bytes).err(), Some(DataCopyError::InvalidCopy));
        assert!(open(&copy).unwrap().as_bytes() == original());
        assert_eq!(found.open_data_copy(&other, &copy).err(), Some(DataCopyError::WrongKey));
        invalid(different.as_bytes());
        for length in [0, 23, 24, 39, copy.len() - 1] {
            invalid(&copy[..length]);
        }
        copy.push(0);
        invalid(&copy);
        copy.pop();
        for i in [0, 23, 24, copy.len() / 2, copy.len() - 17, copy.len() - 1] {
            copy[i] ^= 1;
            invalid(&copy);
            copy[i] ^= 1;
        }
        assert!(open(&copy).unwrap().as_bytes() == original());
    }
}

#[test]
fn only_the_committed_file_in_its_original_domain_can_be_returned() {
    // Independent libsodium XChaCha20-Poly1305 examples for the public
    // derivation-words-data vector. The first 24 bytes are the nonce.
    let correct = hex::<58>(concat!(
        "000102030405060708090a0b0c0d0e0f1011121314151617",
        "749d9bc02c38200c1cda1217dcb2a38a3fb4e7261fce039c5a27abaa70fd7915132b",
    ));
    let others = [
        // A valid encryption of a different file of the same length.
        hex::<58>(concat!(
            "0102030405060708090a0b0c0d0e0f101112131415161718",
            "3519c2a5224d72e78bf6776e8d591f917983932baa6c7008a171daa86c7018d1f09d",
        )),
        // The right file on chain 1235, at version 2, or for a coin.
        hex::<58>(concat!(
            "02030405060708090a0b0c0d0e0f10111213141516171819",
            "5f36defbf293c8833ed588f2575da724e98d0e7601cf95378abf01b1916d55f244ed",
        )),
        hex::<58>(concat!(
            "030405060708090a0b0c0d0e0f101112131415161718191a",
            "70f2512c0fd92a39557279e03e255650ab8d3dc4e05adacaa9692be946e6289db954",
        )),
        hex::<58>(concat!(
            "0405060708090a0b0c0d0e0f101112131415161718191a1b",
            "2a7987b9d65c4898842a9816cb2803a965121937318af60e2ee559ec9dbacf077ab0",
        )),
    ];
    let leaf = example(EXAMPLE, &mut StdRng::seed_from_u64(159));
    let root = data_root(std::slice::from_ref(&leaf));
    let marker_root = hex(field(TREES, "marker-set-one-marker", "root"));
    let mut sampler = sampler();
    for purpose in [1, 2] {
        let entries =
            vec![(vec![receipt(1, &[commit(0, &leaf)])], root), (vec![], root), (vec![spend(purpose)], root)];
        let (chain, blocks) = history(&mut sampler, entries, marker_root);
        let records = restore(&chain, &blocks, 1).unwrap();
        let record = &records[0];
        assert!(matches!(record.status_at(&chain), Ok(DataMarkerStatus::Spent { .. })));
        // Even revocation cannot take back an existing copy.
        let file = record.open_data_copy(&holder(), &correct).unwrap();
        assert!(file.as_bytes() == field(COMMITS, EXAMPLE, "content-ascii").as_bytes());
        for copy in &others {
            assert_eq!(record.open_data_copy(&holder(), copy).err(), Some(DataCopyError::InvalidCopy));
        }
    }
}
