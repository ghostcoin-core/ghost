/// Write a progress line with the process's peak memory to the standard
/// error, uncaptured, so a run killed for memory shows where it was.
pub(super) fn progress(what: &str) {
    use std::io::Write;
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let peak = status.lines().find(|l| l.starts_with("VmHWM:")).unwrap_or("VmHWM: unknown");
    let _ = writeln!(std::io::stderr(), "PROGRESS {what}: {}", peak.trim());
}
