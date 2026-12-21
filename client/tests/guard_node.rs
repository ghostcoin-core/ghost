//! The slot bytes, policy hash and selectors are output of the pinned node.
//! scripts/check-guard-client.sh also submits the resulting action to it.
use ghost_client::{
    Amount, CancelTerms, ChainHead, EscrowSlot, GuardChain, GuardPolicy, GuardSecret, HOLD_BLOCKS, HOLD_SECONDS,
    KeyFormat, Marker, PhantomKey, StopRoot, WalletSeed,
    guard::{SLOT_WORDS, action_cost},
    guard_cancel, guard_release,
};
use rand::{SeedableRng, rngs::StdRng};

fn decode<const N: usize>(line: &str) -> [u8; N] {
    assert_eq!(line.len(), 2 * N);
    std::array::from_fn(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap())
}

#[test]
fn cancel_node_slot() {
    let mut lines = include_str!("fixtures/guard_slot.hex").lines();
    let marker = Marker::from_bytes(decode(lines.next().unwrap()));
    let codehash = decode(lines.next().unwrap());
    let cancel_selector = decode(lines.next().unwrap());
    let release_selector = decode(lines.next().unwrap());
    let encoded = lines.next().unwrap();
    assert_eq!(encoded.len(), SLOT_WORDS * 64);
    let accounting = lines.next().unwrap();
    assert_eq!(accounting.len(), SLOT_WORDS * 64);
    let counters = std::array::from_fn(|i| decode(&accounting[64 * i..64 * i + 64]));
    let accounted = EscrowSlot::from_words(&counters).unwrap();
    assert_eq!(accounted.action_nonce, 7);
    assert_eq!(accounted.remaining.wei(), 71);
    assert_eq!(accounted.out.wei(), 119);
    assert_eq!(accounted.paid.wei(), 5);
    assert_eq!(accounted.recommitted.wei(), 9);
    assert_eq!(accounted.action_debits.wei(), 15);
    assert_eq!(accounted.forfeited.wei(), 19);
    assert_eq!(lines.next(), None);
    let words = std::array::from_fn(|i| decode(&encoded[64 * i..64 * i + 64]));
    let slot = EscrowSlot::from_words(&words).unwrap();
    assert!(slot.open);
    assert_eq!(slot.action_nonce, 1);
    assert_eq!(slot.remaining.wei(), 999_999_998_766);
    assert_eq!(slot.out.wei(), 1_000_000_000_000);
    assert_eq!(slot.action_debits.wei(), 1234);
    assert_eq!((slot.height, slot.timestamp), (100, 1_790_816_800));
    assert_eq!(&slot.instr[12..], &[0x99; 20]);

    let policy = GuardPolicy::new(slot.policy_address, codehash).unwrap();
    let chain = GuardChain {
        chain_id: 1234,
        domain: [7; 32],
    };
    let end = ChainHead {
        height: slot.height + HOLD_BLOCKS,
        timestamp: slot.timestamp + HOLD_SECONDS,
    };
    let release = guard_release(&policy, &marker, &slot, &end, release_selector).unwrap();
    assert_eq!(&release.data[..4], &release_selector);
    assert_eq!(&release.data[4..], marker.as_bytes());

    let mut rng = StdRng::seed_from_u64(2026);
    let key = PhantomKey::generate(KeyFormat::Words, &mut rng);
    let secret = GuardSecret::from_seed(&WalletSeed::from_bytes([0x72; 32]), 0);
    let stop = StopRoot::from_bytes([0x26; 32]).unwrap();
    let cost = action_cost(3).unwrap();
    let terms = CancelTerms {
        debit: Amount::new(cost).unwrap(),
        action_cost: cost,
        head_height: 101,
        expiry: 102,
        selector: cancel_selector,
    };
    let cancel = guard_cancel(
        &chain, &policy, &marker, &slot, &stop, &secret, &key, &terms, &mut rng, [0x67; 32],
    )
    .unwrap();
    assert_eq!(cancel.new_coin.amount.wei() + cost, slot.remaining.wei());
    assert_eq!(cancel.statement.action_nonce, slot.action_nonce);
    ghost_proofs::verify_know_action(&chain.action_params(), &cancel.statement, &cancel.proof).unwrap();

    if let Some(path) = std::env::var_os("GHOST_WALLET_ACTION") {
        let mut result = cancel.new_coin.commitment.as_bytes().to_vec();
        result.extend(release.data);
        result.extend(cancel.envelope());
        std::fs::write(path, result).unwrap();
    }
}
