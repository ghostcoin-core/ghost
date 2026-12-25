use ghost_client::restore_requests::{hint_bucket, LookupHint};
use rand::{rngs::StdRng, Rng};

/// The entries of one bucket and the entry just before it in key order.
pub(super) fn bucket<T: Copy, K: Ord + AsRef<[u8]>>(
    entries: &[T],
    key: impl Fn(&T) -> K,
    buckets: u64,
    bucket: u64,
) -> Vec<T> {
    let mut out: Vec<T> = entries
        .iter()
        .filter(|entry| hint_bucket(key(*entry).as_ref(), buckets) == bucket)
        .copied()
        .collect();
    if let Some(before) = entries
        .iter()
        .filter(|entry| hint_bucket(key(*entry).as_ref(), buckets) < bucket)
        .max_by_key(|entry| key(*entry))
    {
        out.push(*before);
    }
    out
}

pub(super) fn overflow(rng: &mut StdRng) -> Vec<LookupHint> {
    (0..24)
        .map(|index_position| {
            let mut tag = [0u8; 16];
            rng.fill_bytes(&mut tag);
            LookupHint {
                tag,
                position: index_position * 7,
                index_position,
            }
        })
        .collect()
}
