//! Restore the published salted examples against a checked header chain.
use super::*;
use ghost_client::{
    Content, ContentFingerprint, DATA_V2, DataMarkerError, DataMarkerStatus, DataRestoreError as Error, Salt,
};
use ghost_proofs::merkle_root;

#[path = "data_history.rs"]
mod history;

const EXAMPLE: &str = "data-commit-salted";
const SECOND: &str = "data-commit-salted-other";
const COMMITS: &str = include_str!("../../../docs/spec/01-commitments-and-keys.md");
const TREES: &str = include_str!("../../../docs/spec/05-trees-and-headers.md");

fn field(spec: &'static str, name: &str, key: &str) -> &'static str {
    let (_, body) = spec.split_once(&format!("\n[{name}]\n")).unwrap();
    body.lines()
        .take_while(|line| !line.is_empty())
        .find_map(|line| line.strip_prefix(&format!("{key} = ")))
        .unwrap()
}

fn hex<const N: usize>(s: &str) -> [u8; N] {
    assert_eq!(s.len(), 2 * N);
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

fn holder() -> PhantomKey {
    let key = PhantomKey::parse(field(COMMITS, EXAMPLE, "key")).unwrap();
    PhantomKey::parse(key.format_groups().as_str()).unwrap()
}

fn seal_note(key: &PhantomKey, leaf: &mut TreeLeaf, contents: &NoteContents, rng: &mut StdRng) {
    leaf.note = encrypt_note(&key.note_key(), CHAIN_ID, &leaf.commitment, contents, &Capsule::empty(), rng);
}

fn example(name: &str, rng: &mut StdRng) -> TreeLeaf {
    let salt = Salt::from_bytes(hex(field(COMMITS, name, "salt")));
    let mut leaf = TreeLeaf {
        commitment: Commitment::from_bytes(hex(field(COMMITS, name, "commitment"))),
        note: [0; NOTE_BYTES],
        salt: Some(salt),
    };
    let contents = NoteContents {
        type_tag: DATA_V2,
        number: 0,
        amount: Amount::new(0).unwrap(),
        content_fingerprint: ContentFingerprint::from_bytes(hex(field(COMMITS, name, "content-fingerprint"))),
        content_length: field(COMMITS, name, "content-ascii").len() as u64,
        rule: Rule::EMPTY,
        salt,
    };
    seal_note(&holder(), &mut leaf, &contents, rng);
    leaf
}

fn sampler() -> HeaderSampler {
    HeaderSampler::new(
        &Branch::genesis().drafts[0].rlp(),
        CHAIN,
        SampleSettings {
            tail_headers: TAIL,
            check: HeaderCheck::Sampled { attacker_ratio: 0.5, assurance_bits: 4.0 },
        },
    )
    .unwrap()
}

// The two branches agree up to height two. Only one spends the example
// at height three. Membership comes from the shared block at height one.
fn checked(sampler: &mut HeaderSampler, root: [u8; 32], spend: bool) -> ProvenChain {
    let mut branch = Branch::genesis();
    for height in 1..=3 {
        let spent = height == 3 && spend;
        branch.empty(if spent { 2 } else { 1 }, 1);
        let draft = branch.drafts.last_mut().unwrap();
        draft.data_root = root;
        let vector = if spent { "marker-set-one-marker" } else { "marker-set-empty" };
        draft.data_markers = hex(field(TREES, vector, "root"));
        branch.blocks.last_mut().unwrap().hash = draft.hash();
    }
    prove(sampler, &branch, &mut StdRng::seed_from_u64(606))
}

fn data_root(leaves: &[TreeLeaf]) -> [u8; 32] {
    let hashes: Vec<_> = leaves.iter().map(|item| *item.commitment.as_bytes()).collect();
    tree_root(CoinTree::Data, &hashes)
}

#[test]
fn the_digits_restore_the_published_data_commitment_without_the_file() {
    let leaf = example(EXAMPLE, &mut StdRng::seed_from_u64(904));
    let leaves = &[leaf];
    let root = hex(field(TREES, "data-tree-one-leaf", "root"));
    let mut sampler = sampler();
    let before = checked(&mut sampler, root, false);
    let after = checked(&mut sampler, root, true);
    let markers = before.check_data_markers(&[]).unwrap();
    let matches = before.restore_data(&holder(), CHAIN_ID, 1, leaves, &markers).unwrap();
    assert_eq!(matches.len(), 1);
    let item = &matches[0];
    assert_eq!(item.root(), root);
    assert_eq!(item.position(), 0);
    assert_eq!(item.commit().commitment, leaves[0].commitment);
    assert_eq!(item.commit().fingerprint.as_bytes(), &hex(field(COMMITS, EXAMPLE, "fingerprint")));
    let marker = hex(field(COMMITS, EXAMPLE, "marker"));
    assert_eq!(item.commit().marker.as_bytes(), &marker);
    let DataMarkerStatus::Unspent { witness } = item.status_at(&before).unwrap() else { panic!() };
    assert_eq!(witness.root(), Some(hex(field(TREES, "marker-set-empty", "root"))));
    assert_eq!(merkle_root(CoinTree::Data, leaves[0].commitment.as_bytes(), 0, item.path()), root);

    // Only now supply a copy, including two different ways to get it wrong.
    let mut bytes = field(COMMITS, EXAMPLE, "content-ascii").as_bytes().to_vec();
    assert_eq!(item.content_length(), bytes.len() as u64);
    assert!(item.matches_content(&Content::new(bytes.clone())));
    bytes[0] ^= 1;
    assert!(!item.matches_content(&Content::new(bytes.clone())));
    bytes.remove(0);
    assert!(!item.matches_content(&Content::new(bytes)));

    assert!(matches!(item.status_at(&after), Err(DataMarkerError::WrongTip)));
    let mut other_rules = HeaderSampler::new(
        &Branch::genesis().drafts[0].rlp(),
        ChainParams { future_drift: CHAIN.future_drift + 1, ..CHAIN },
        SampleSettings {
            tail_headers: TAIL,
            check: HeaderCheck::Sampled { attacker_ratio: 0.5, assurance_bits: 4.0 },
        },
    ).unwrap();
    let other = checked(&mut other_rules, root, false);
    assert_eq!(before.tip_hash(), other.tip_hash());
    assert!(matches!(item.status_at(&other), Err(DataMarkerError::WrongTip)));
    assert!(matches!(
        markers.status_at(&other, &item.commit().marker),
        Err(DataMarkerError::WrongTip)
    ));
    assert_eq!(
        after.restore_data(&key(), CHAIN_ID, 1, leaves, &markers).err(),
        Some(Error::Markers(DataMarkerError::WrongTip))
    );
    let spends = [marker];
    let spent = after.check_data_markers(&spends).unwrap();
    let used = after.restore_data(&holder(), CHAIN_ID, 1, leaves, &spent).unwrap();
    assert!(matches!(used[0].status_at(&after), Ok(DataMarkerStatus::Spent { position: 1 })));

    let restore = |k: &PhantomKey, id, height, leaves: &[TreeLeaf]| {
        before.restore_data(k, id, height, leaves, &markers).err()
    };
    for height in [2, 3, 4, u64::MAX] {
        assert_eq!(restore(&holder(), CHAIN_ID, height, leaves), Some(Error::NoSettledRoot));
    }
    assert_eq!(restore(&holder(), CHAIN_ID, 1, &[]), Some(Error::InvalidTree));
    assert_eq!(restore(&key(), CHAIN_ID, 1, leaves), Some(Error::NoMatch));
    assert_eq!(restore(&holder(), CHAIN_ID + 1, 1, leaves), Some(Error::NoMatch));
    let mut altered = leaves.clone();
    altered[0].note[0] ^= 1;
    assert_eq!(restore(&holder(), CHAIN_ID, 1, &altered), Some(Error::NoMatch));
    // A fabricated empty slot after the last leaf gives exactly the same
    // root as the real tree. It must not count as a filled position.
    altered[0].commitment = Commitment::from_bytes(empty_leaf());
    let padded = [leaves[0].clone(), altered[0].clone()];
    assert_eq!(data_root(&padded), root);
    assert_eq!(restore(&holder(), CHAIN_ID, 1, &padded), Some(Error::InvalidTree));
}

#[test]
fn authenticated_notes_must_open_their_own_data_and_salt() {
    let mut rng = StdRng::seed_from_u64(905);
    let leaf = example(EXAMPLE, &mut rng);
    let root = data_root(std::slice::from_ref(&leaf));
    let mut sampler = sampler();
    let proof = checked(&mut sampler, root, false);
    let markers = proof.check_data_markers(&[]).unwrap();
    let restore = |leaf| proof.restore_data(&holder(), CHAIN_ID, 1, &[leaf], &markers).err();
    let mut altered = leaf.clone();
    altered.salt = None;
    assert_eq!(restore(altered.clone()), Some(Error::MissingSalt));
    altered.salt = Some(Salt::from_bytes([7; 16]));
    assert_eq!(restore(altered), Some(Error::LeafMismatch));
    let note = ghost_client::decrypt_note(&holder().note_key(), CHAIN_ID, &leaf.commitment, &leaf.note).unwrap();
    let capsule = Capsule::policy([1; 20], [2; 32], b"test", [3; 32], [4; 32], [5; 32]).unwrap();
    let mut policy = leaf.clone();
    policy.note = encrypt_note(
        &holder().note_key(),
        CHAIN_ID,
        &policy.commitment,
        &NoteContents { rule: capsule.rule(), ..note },
        &capsule,
        &mut rng,
    );
    assert_eq!(restore(policy), Some(Error::InvalidData));
    for (contents, error) in [
        (NoteContents { number: 1, ..note }, Error::InvalidData),
        (NoteContents { amount: Amount::new(1).unwrap(), ..note }, Error::InvalidData),
        (NoteContents { type_tag: ghost_client::COIN_V2, ..note }, Error::InvalidData),
        (NoteContents { salt: Salt::from_bytes([1; 16]), ..note }, Error::LeafMismatch),
        (NoteContents { content_fingerprint: ContentFingerprint::COIN, ..note }, Error::LeafMismatch),
    ] {
        let mut altered = leaf.clone();
        seal_note(&holder(), &mut altered, &contents, &mut rng);
        assert_eq!(restore(altered), Some(error));
    }

    let mut second = leaf.clone();
    seal_note(&holder(), &mut second, &NoteContents { content_length: 0, ..note }, &mut rng);
    let leaves = [leaf, second];
    let proof = checked(&mut sampler, data_root(&leaves), false);
    let markers = proof.check_data_markers(&[]).unwrap();
    assert_eq!(proof.restore_data(&holder(), CHAIN_ID, 1, &leaves, &markers).err(), Some(Error::ConflictingMarker));
}

#[test]
fn a_tree_of_mixed_leaves_returns_each_authority_once_with_its_own_path() {
    let mut rng = StdRng::seed_from_u64(906);
    let a = example(EXAMPLE, &mut rng);
    let b = example(SECOND, &mut rng);
    let mut other = a.clone();
    let note = ghost_client::decrypt_note(&holder().note_key(), CHAIN_ID, &a.commitment, &a.note).unwrap();
    let empty = Content::new(vec![]);
    other.commitment = key().data_commit_with_salt(&empty, Rule::EMPTY, note.salt).unwrap().commitment;
    seal_note(
        &key(),
        &mut other,
        &NoteContents { content_length: 0, content_fingerprint: empty.fingerprint(), ..note },
        &mut rng,
    );
    let mut leaves = [other.clone(), a.clone(), other, a, b];
    let root = data_root(&leaves);
    let proof = checked(&mut sampler(), root, true);
    let spends = [hex(field(COMMITS, EXAMPLE, "marker"))];
    let markers = proof.check_data_markers(&spends).unwrap();
    let matches = proof.restore_data(&holder(), CHAIN_ID, 1, &leaves, &markers).unwrap();
    assert_eq!(matches.len(), 2);
    assert_eq!((matches[0].position(), matches[1].position()), (1, 4));
    assert!(matches!(matches[0].status_at(&proof), Ok(DataMarkerStatus::Spent { position: 1 })));
    assert_eq!(matches[0].spent_purpose_at(&proof).unwrap(), None);
    assert!(matches!(matches[1].status_at(&proof), Ok(DataMarkerStatus::Unspent { .. })));
    let empty_files = proof.restore_data(&key(), CHAIN_ID, 1, &leaves, &markers).unwrap();
    assert_eq!(empty_files.len(), 1);
    assert!(empty_files[0].matches_content(&empty));
    for item in matches.iter().chain(&empty_files) {
        assert_eq!(
            merkle_root(CoinTree::Data, item.commit().commitment.as_bytes(), item.position(), item.path()),
            root
        );
    }
    leaves.swap(0, 1);
    assert_eq!(proof.restore_data(&holder(), CHAIN_ID, 1, &leaves, &markers).err(), Some(Error::InvalidTree));
}
