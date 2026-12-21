//! Compare the exact production Rust seal function to the node corpus.
//! No extra dependencies or changes to the client build.
#[allow(dead_code)]
#[path = "../../client/src/randomx/mod.rs"]
mod randomx;

const SIZE: usize = 32 + 40 + 32;
const CASES_PER_KEY: usize = 128;

fn main() {
    let bytes = std::fs::read(
        std::env::args_os()
            .nth(1)
            .expect("expected a reference corpus"),
    )
    .unwrap();
    assert_eq!(
        bytes.len(),
        3 * CASES_PER_KEY * SIZE,
        "incomplete reference corpus"
    );
    for (group, cases) in bytes.chunks_exact(CASES_PER_KEY * SIZE).enumerate() {
        let key = &cases[..32];
        let cache = randomx::Cache::new(key);
        for (index, case) in cases.chunks_exact(SIZE).enumerate() {
            assert_eq!(&case[..32], key, "inconsistent key {group}");
            let output = randomx::hash(&cache, &case[32..72]);
            assert_eq!(
                output,
                &case[72..],
                "seal mismatch in epoch {group}, example {index}"
            );
        }
        println!("epoch key {group} matches the reference for {CASES_PER_KEY} inputs");
    }
}
