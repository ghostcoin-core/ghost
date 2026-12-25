pub(super) const GIB: f64 = 1024.0 * 1024.0 * 1024.0;

fn proc_file(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_default()
}

fn memory_bytes(contents: &str, field: &str) -> Option<f64> {
    let line = contents.lines().find_map(|line| line.strip_prefix(field))?;
    let mut words = line.split_whitespace();
    let kib = words.next()?.parse::<u64>().ok()?;
    (words.next()? == "kB").then_some(kib as f64 * 1024.0)
}

/// The machine's total memory in bytes (MemTotal).
pub(super) fn machine_bytes() -> Option<f64> {
    memory_bytes(&proc_file("/proc/meminfo"), "MemTotal:")
}

/// The machine: CPU model (or the CPU implementer when the kernel names no
/// model), logical CPU count, total memory and hostname.
pub(super) fn machine(bytes: Option<f64>) -> String {
    let cpuinfo = proc_file("/proc/cpuinfo");
    let field = |name: &str| {
        cpuinfo
            .lines()
            .find(|l| l.starts_with(name))
            .and_then(|l| l.split(':').nth(1))
            .map(|v| v.trim().to_string())
    };
    let model = field("model name")
        .or_else(|| field("CPU implementer").map(|i| format!("CPU implementer {i}")))
        .unwrap_or_else(|| "unknown CPU".into());
    let cpus = cpuinfo.lines().filter(|l| l.starts_with("processor")).count();
    let host = proc_file("/proc/sys/kernel/hostname");
    let memory = bytes.map_or_else(|| "unknown memory".into(), |n| format!("{:.1} GiB", n / GIB));
    format!("{} ({model}, {cpus} logical CPUs, {memory}, {})", host.trim(), std::env::consts::ARCH)
}

/// The process's peak resident memory in GiB (VmHWM).
pub(super) fn peak_gib() -> String {
    memory_bytes(&proc_file("/proc/self/status"), "VmHWM:")
        .map_or_else(|| "unknown".into(), |n| format!("{:.2} GiB", n / GIB))
}

#[test]
fn missing_memory_readings_are_distinct_from_zero() {
    assert_eq!(memory_bytes("", "MemTotal:"), None);
    assert_eq!(memory_bytes("VmHWM: ? kB", "VmHWM:"), None);
    assert_eq!(memory_bytes("VmHWM: 0 kB", "VmHWM:"), Some(0.0));
    assert_eq!(memory_bytes("MemTotal: 1048576 kB", "MemTotal:"), Some(GIB));
}
