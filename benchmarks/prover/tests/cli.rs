use std::process::Command;

#[test]
fn zero_sessions_preserve_existing_output() {
    let out = std::env::temp_dir().join(format!("ghost-bench-{}.jsonl", std::process::id()));
    std::fs::write(&out, "existing").unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_ghost-bench-native"))
        .arg("--out")
        .arg(&out)
        .args(["--sessions", "0"])
        .output()
        .unwrap();
    let contents = std::fs::read_to_string(&out).unwrap();
    std::fs::remove_file(out).unwrap();
    assert_eq!(result.status.code(), Some(2));
    assert_eq!(contents, "existing");
}

#[test]
fn both_runners_reject_unsupported_blowups() {
    for runner in [env!("CARGO_BIN_EXE_ghost-bench-native"), env!("CARGO_BIN_EXE_ghost-bench-verify")] {
        for value in ["0", "4"] {
            let result = Command::new(runner).args(["--blowup", value]).output().unwrap();
            assert_eq!(result.status.code(), Some(2));
        }
    }
}
