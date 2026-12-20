//! Repeatable local comparison. Run the same release test on both revisions.
//! No wall-clock thresholds are used in CI.
use ghost_client::lookup::{CoinMarkerSet, LookupIndex, LookupTree};
use std::hint::black_box;
use std::time::Instant;

fn entry(n: u64) -> ([u8; 16], [u8; 32]) {
    let mut tag = [0; 16];
    tag[..8].copy_from_slice(&n.wrapping_mul(0x9e3779b97f4a7c15).to_be_bytes());
    let mut marker = [0; 32];
    marker[..16].copy_from_slice(&tag);
    (tag, marker)
}

#[test]
#[ignore = "release-mode lookup tree timing"]
fn lookup_cost() {
    for size in [1024u64, 8192, 32768] {
        let start = Instant::now();
        let mut index = LookupIndex::new(LookupTree::Coin);
        let mut markers = CoinMarkerSet::new();
        for i in 1..=size {
            let (tag, marker) = entry(i);
            index.insert(tag, i).unwrap();
            markers.insert(marker, Some(i)).unwrap();
        }
        let roots = (index.root(), markers.root());
        let build = start.elapsed();
        let start = Instant::now();
        for n in 0..32 {
            let i = (n * 7919) % size + 1;
            let (tag, marker) = entry(i);
            let a = index.membership_witness(&tag, i).unwrap();
            let b = markers.membership_witness(&marker).unwrap();
            assert_eq!(a.root(LookupTree::Coin), roots.0);
            assert_eq!(b.root(), roots.1);
        }
        let checked = start.elapsed();
        let start = Instant::now();
        for i in size + 1..=size + 32 {
            let (tag, marker) = entry(i);
            index.insert(tag, i).unwrap();
            markers.insert(marker, None).unwrap();
            black_box((index.root(), markers.root()));
        }
        let updates = start.elapsed();
        let start = Instant::now();
        for _ in 0..32 {
            black_box((index.clone(), markers.clone()));
        }
        let clones = start.elapsed();
        println!(
            "entries={size} build_us={} checked_us={} updates_us={} clones_us={} roots={:02x?}",
            build.as_micros(),
            checked.as_micros(),
            updates.as_micros(),
            clones.as_micros(),
            (index.root(), markers.root())
        );
    }
}
