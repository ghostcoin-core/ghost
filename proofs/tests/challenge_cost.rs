//! Measure challenge bookkeeping only, without proof generation or verification.
use ghost_proofs::{ChallengeBook, ProofError};
use std::time::Instant;

#[test]
#[ignore = "local release-mode timing"]
fn challenge_cost() {
    for size in [1024_u64, 8192, 32768] {
        // Deterministic distinct fixtures, never challenges for actual proofs.
        let inputs: Vec<_> = (0..size)
            .map(|i| {
                let mut bytes = [0; 32];
                bytes[..8].copy_from_slice(&i.wrapping_mul(0x9e3779b97f4a7c15).to_be_bytes());
                bytes
            })
            .collect();
        let mut book = ChallengeBook::new(size);
        let start = Instant::now();
        for (i, &challenge) in inputs.iter().enumerate() {
            assert_eq!(book.issue(challenge, i as u64), Ok(challenge));
        }
        let issued = start.elapsed();
        let start = Instant::now();
        for challenge in &inputs {
            book.accept(challenge, size - 1).unwrap();
            assert_eq!(
                book.check(challenge, size - 1),
                Err(ProofError::ChallengeUsed)
            );
        }
        let checked = start.elapsed();
        let start = Instant::now();
        book.prune(size * 2);
        let expired = start.elapsed();
        for challenge in &inputs {
            assert_eq!(
                book.check(challenge, size * 2),
                Err(ProofError::ChallengeUnknown)
            );
        }
        println!(
            "size={size} issue_us={} redeem_and_replay_us={} expire_us={}",
            issued.as_micros(),
            checked.as_micros(),
            expired.as_micros()
        );
    }
}
