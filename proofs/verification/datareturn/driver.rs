// Insert the checked client methods unchanged. The header decoder and
// selected chain supply synthetic public fields. No proving or keys.
#[derive(Debug)]
enum DataCopyError {
    TooLarge,
}
const PROTOCOL_VERSION_1: [u8; 2] = [0, 1];
const DATA_V2: [u8; 2] = [2, 2];
// COPY
// SIZE

#[derive(Clone, Copy)]
struct Boundary {
    height: u64,
    hash: [u8; 32],
}
enum ReceiptError {
    Header(()),
}
struct ProvenChain {
    base: u64,
    count: u8,
    mismatch: Option<u8>,
    tip: u8,
}
impl ProvenChain {
    fn tip_height(&self) -> u64 {
        self.base + u64::from(self.count)
    }
    fn tip_hash(&self) -> [u8; 32] {
        [self.tip; 32]
    }
    fn hash_at(&self, h: u64) -> Option<[u8; 32]> {
        let i = u8::try_from(h - self.base).unwrap();
        if self.mismatch == Some(i) {
            return Some([250; 32]);
        }
        (i == 0 || h == self.tip_height()).then_some([i; 32])
    }
}
mod seal {
    pub struct Link {
        pub number: u64,
        pub parent_hash: [u8; 32],
        pub hash: [u8; 32],
    }
    pub fn receipt_header(bytes: &[u8]) -> Result<(Link, [u8; 32]), ()> {
        let number = u64::from_be_bytes(bytes[..8].try_into().unwrap());
        Ok((
            Link {
                number,
                parent_hash: [bytes[8]; 32],
                hash: [bytes[9]; 32],
            },
            [0; 32],
        ))
    }
}
// VISIT

enum DataMarkerStatus {
    Spent { position: u64 },
    Unspent,
}
fn read(status: DataMarkerStatus, purposes: Option<&[u8]>) -> Option<u8> {
    // PURPOSE
    purpose
}

fn compare(n: u8, h: u64, mode: u8) -> (bool, usize) {
    let mut chain = ProvenChain {
        base: h,
        count: n,
        mismatch: None,
        tip: n,
    };
    let start = Boundary {
        height: h,
        hash: [0; 32],
    };
    let mut input = vec![];
    for i in 1..=n {
        let mut header = (h + u64::from(i)).to_be_bytes().to_vec();
        header.extend_from_slice(&[i - 1, i]);
        input.push((header, Vec::<Vec<u8>>::new()));
    }
    match mode {
        0 => (),
        1 => {
            input.pop();
        }
        2 => {
            input[1].0[8] = 250;
        }
        3 => {
            input[0].0[7] ^= 1;
        }
        4 => {
            chain.mismatch = Some(0);
        }
        5 => {
            chain.mismatch = Some(2);
        }
        6 => {
            chain.tip = 251;
        }
        7 => {
            input.push(input.last().unwrap().clone());
        }
        8 => (),
        _ => unreachable!(),
    }
    let mut seen = vec![];
    let ok = visit_blocks::<_, _, Vec<u8>, _>(
        &chain,
        start,
        input,
        |_| (),
        |_, _| (),
        |boundary, _, _, _| {
            seen.push(boundary.height);
            if mode == 8 && seen.len() == 2 {
                return Err(());
            }
            Ok(())
        },
    )
    .is_ok();
    assert_eq!(ok, mode == 0);
    for (i, value) in seen.iter().enumerate() {
        assert_eq!(*value, h + 1 + i as u64);
    }
    if ok {
        assert_eq!(seen.len(), n as usize);
    }
    (ok, seen.len())
}

// This projection starts just after note authentication. The commit
// reconstruction is a supplied value. Keep the implementation's exact
// field checks and duplicate-handling branch.
struct Amount(u8);
impl Amount {
    fn wei(&self) -> u8 {
        self.0
    }
}
struct Note {
    type_tag: [u8; 2],
    number: u8,
    amount: Amount,
    rule: Vec<u8>,
    salt: u8,
    content_fingerprint: u8,
    content_length: u8,
}
struct Marker(u8);
impl Marker {
    fn as_bytes(&self) -> &u8 {
        &self.0
    }
}
struct Commit {
    commitment: u8,
    marker: Marker,
}
struct Leaf {
    commitment: u8,
}
struct Key;
impl Key {
    fn data_commit_from_fingerprint(&self, rebuilt: u8, _: u8) -> Commit {
        Commit {
            commitment: rebuilt,
            marker: Marker(20),
        }
    }
}
enum DataRestoreError {
    InvalidData,
    LeafMismatch,
    ConflictingMarker,
}
struct Projection {
    key: Key,
    seen: std::collections::BTreeMap<u8, (u8, u8)>,
}
impl Projection {
    fn checked(
        &mut self,
        note: Note,
        salt: u8,
        leaf: Leaf,
    ) -> Result<Option<()>, DataRestoreError> {
        // NOTE
        Ok(Some(()))
    }
}

fn note_cases() {
    use std::collections::BTreeMap;
    let mut codes = vec![];
    for i in 0..256 {
        let mut seen = BTreeMap::new();
        match i / 64 {
            1 => {
                seen.insert(20, (42, 3));
            }
            2 => {
                seen.insert(20, (42, 4));
            }
            3 => {
                seen.insert(20, (43, 3));
            }
            _ => (),
        }
        let n = Note {
            type_tag: if i & 1 == 0 { DATA_V2 } else { [2, 1] },
            number: ((i >> 1) & 1) as u8,
            amount: Amount(((i >> 2) & 1) as u8),
            rule: vec![1; ((i >> 3) & 1) as usize],
            salt: 7 + ((i >> 4) & 1) as u8,
            content_fingerprint: 42 + ((i >> 5) & 1) as u8,
            content_length: 3,
        };
        let mut state = Projection { key: Key, seen };
        let code = match state.checked(n, 7, Leaf { commitment: 42 }) {
            Err(DataRestoreError::InvalidData) => 0,
            Err(DataRestoreError::LeafMismatch) => 1,
            Err(DataRestoreError::ConflictingMarker) => 2,
            Ok(None) => 3,
            Ok(Some(_)) => 4,
        };
        codes.push(code);
    }
    println!("def noteResults : List Nat := {codes:?}\n");
}

// Capture the actual byte sequence sent to the library's Hasher::update.
// No cryptographic primitives or private data are needed in this projection.
use std::io::{self, ErrorKind, Read};
trait Hasher {
    fn update(&mut self, bytes: &[u8]);
}
impl Hasher for Vec<u8> {
    fn update(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}
// WIPE
// TAG
// PREFIX
// READER

type Step = Result<&'static [u8], ErrorKind>;
struct Script<'a> {
    steps: &'a [Step],
    requests: Vec<usize>,
}
impl Read for Script<'_> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        self.requests.push(out.len());
        let Some((next, tail)) = self.steps.split_first() else {
            return Ok(0);
        };
        self.steps = tail;
        let bytes = (*next)?;
        // An overreported count tests the reader's explicit error path.
        if bytes.len() <= out.len() {
            out[..bytes.len()].copy_from_slice(bytes);
        }
        Ok(bytes.len())
    }
}

fn reader_cases() {
    let mut frames = vec![];
    for n in [0, 1, 8191, 8192, 8193, (1u64 << 32) + 17, u64::MAX] {
        let mut reader = Script {
            steps: &[],
            requests: vec![],
        };
        let mut input = vec![];
        assert_eq!(read_content(n, &mut reader, &mut input), Ok(n == 0));
        assert_eq!(reader.requests.len(), 1);
        frames.push(format!("  ({n},{},{input:?})", reader.requests[0]));
    }
    println!(
        "def readFrames : List (Nat × Nat × List Nat) := [\n{}]\n",
        frames.join(",\n")
    );

    let again = Err(ErrorKind::Interrupted);
    let failed = Err(ErrorKind::Other);
    let first: Step = Ok(&[0]);
    let last: Step = Ok(&[128, 255]);
    let scripts: &[&[Step]] = &[
        &[],
        &[again],
        &[failed],
        &[first],
        &[first, failed],
        &[first, last],
        &[first, last, first],
        &[first, last, failed],
        &[again, first, again, last, again],
        &[Ok(&[0, 128, 255])],
    ];
    let mut rows = vec![];
    for n in [0, 1, 3, 4] {
        for &steps in scripts {
            let mut reader = Script {
                steps,
                requests: vec![],
            };
            let mut input = vec![];
            let result = match read_content(n, &mut reader, &mut input) {
                Ok(true) => format!(".accepted {input:?}"),
                Ok(false) => ".mismatch".to_owned(),
                Err(_) => ".failed".to_owned(),
            };
            let events = steps
                .iter()
                .map(|step| match step {
                    Ok(bytes) => format!(".piece {} {:?}", bytes[0], &bytes[1..]),
                    Err(ErrorKind::Interrupted) => ".interrupted".to_owned(),
                    Err(_) => ".failure".to_owned(),
                })
                .collect::<Vec<_>>()
                .join(",");
            rows.push(format!("  ({n},[{events}],{result})"));
        }
    }
    println!(
        "def readRows : List (Nat × List ReadEvent × ReadResult) := [\n{}]\n",
        rows.join(",\n")
    );
}

fn main() {
    println!("import StreamedFile\nnamespace Ghost.Recovery\n");
    reader_cases();
    note_cases();
    let mut results = vec![];
    let mut count = 0;
    for start in [0, 1, 1000, 5_256_000, 1u64 << 53, u64::MAX - 33] {
        for n in 2..=33 {
            for mode in 0..=8 {
                let (ok, total) = compare(n, start, mode);
                if ok {
                    results.push(format!("  ({start}, {}, {total})", start + u64::from(n)));
                }
                count += 1;
            }
        }
    }
    eprintln!("Checked {count} refresh histories.");
    println!(
        "def intervals : List (Nat × Nat × Nat) := [\n{}]\n",
        results.join(",\n")
    );
    let mut cases = vec![];
    for chain in [0, 1, 0x0102030405060708, u64::MAX] {
        let ad = associated_data(chain);
        cases.push(format!("  ({chain},{ad:?})"));
    }
    println!(
        "def domains : List (Nat × List Nat) := [\n{}]\n",
        cases.join(",\n")
    );
    let mut purposes = vec![];
    for n in [1, 2, 3, 8, 31, 32] {
        let ps: Vec<u8> = (0..n).map(|i| 1 + i % 2).collect();
        for i in 1..=n {
            let status = || DataMarkerStatus::Spent {
                position: u64::from(i),
            };
            assert_eq!(read(status(), None), None);
            purposes.push(format!(
                "  ({n},{i},{})",
                read(status(), Some(&ps)).unwrap()
            ));
        }
        assert_eq!(read(DataMarkerStatus::Unspent, Some(&ps)), None);
    }
    println!(
        "def marks : List (Nat × Nat × Nat) := [\n{}]\n",
        purposes.join(",\n")
    );
    let mut lengths = vec![];
    for n in [
        0,
        1,
        23,
        24,
        39,
        40,
        63,
        64,
        65,
        4096,
        274877906879,
        274877906880,
        u64::MAX,
    ] {
        let result = usize::try_from(n)
            .ok()
            .and_then(|v| copy_size(v).ok())
            .unwrap_or(0);
        lengths.push(format!("  ({n},{result})"));
    }
    println!(
        "def sizesChecked : List (Nat × Nat) := [\n{}]\n\nend Ghost.Recovery",
        lengths.join(",\n")
    );
}
