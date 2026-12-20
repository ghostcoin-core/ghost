//! Read a single Ethereum account or storage key from a root and a
//! root-to-leaf EIP-1186 proof. The keys are always 64 nibbles. No
//! server-reported value, address, storage root or slot number is trusted.

use super::{EMPTY_ROOT, keccak256, nibbles, rlp::Reader};

type Check<T> = Result<T, &'static str>;

enum Link<'a> {
    Hash([u8; 32]),
    Inline(&'a [u8]),
}

fn child(item: (&[u8], bool)) -> Check<Option<Link<'_>>> {
    match item {
        ([], false) => Ok(None),
        (hash, false) => Ok(Some(Link::Hash(
            hash.try_into().map_err(|_| "invalid child hash")?,
        ))),
        // A short list has a one-byte length prefix.
        (body, true) if (1..=30).contains(&body.len()) => Ok(Some(Link::Inline(body))),
        _ => Err("invalid inline node"),
    }
}

/// Ok(None) is a proven absence. Missing evidence is an error.
pub(crate) fn value<'a>(root: [u8; 32], preimage: &[u8], proof: &[&'a [u8]]) -> Check<Option<&'a [u8]>> {
    if root == EMPTY_ROOT && proof.is_empty() {
        return Ok(None);
    }
    if root == EMPTY_ROOT || proof.len() > 65 {
        return Err("unexpected proof nodes");
    }
    let mut nodes = proof.iter().copied();
    let path = nibbles(&keccak256(preimage));
    let mut remaining = path.as_slice();
    let mut link = Link::Hash(root);
    // Every branch consumes a nibble and every extension at least one.
    // An exclusion or leaf must finish the proof, including inline nodes.
    let found = loop {
        let body = match link {
            Link::Hash(hash) => {
                let raw = nodes.next().ok_or("missing proof node")?;
                // A branch has 16 child references of at most 33 bytes
                // and an empty value. Account and storage leaves are smaller.
                if raw.len() > 532 || (remaining.len() != 64 && raw.len() < 32) || keccak256(raw) != hash {
                    return Err("wrong proof node");
                }
                let mut encoded = Reader::new(raw);
                let body = encoded.list()?;
                encoded.end()?;
                body
            }
            Link::Inline(body) => body,
        };
        let mut fields = Reader::new(body);
        let first = fields.item()?;
        let second = fields.item()?;
        if fields.is_empty() {
            if first.1 || first.0.is_empty() || first.0.len() > 33 {
                return Err("invalid trie path");
            }
            let compact = nibbles(first.0);
            let flags = compact[0];
            if flags > 3 || (flags & 1 == 0 && compact[1] != 0) {
                return Err("invalid compact path");
            }
            let prefix = &compact[2 - (flags & 1) as usize..];
            if flags & 2 != 0 {
                if prefix.len() != remaining.len() || second.1 || second.0.is_empty() {
                    return Err("invalid fixed-key leaf");
                }
                break (prefix == remaining).then_some(second.0);
            }
            if prefix.is_empty() || prefix.len() >= remaining.len() {
                return Err("invalid extension length");
            }
            link = child(second)?.ok_or("empty extension")?;
            let Some(rest) = remaining.strip_prefix(prefix) else {
                break None;
            };
            remaining = rest;
        } else {
            let (&index, rest) = remaining.split_first().ok_or("branch beyond key")?;
            remaining = rest;
            let mut selected = None;
            let mut occupied = 0;
            for i in 0..16 {
                let item = match i {
                    0 => first,
                    1 => second,
                    _ => fields.item()?,
                };
                let branch = child(item)?;
                if branch.is_some() {
                    occupied += 1;
                }
                if i == index {
                    selected = branch;
                }
            }
            if occupied < 2 || !fields.bytes()?.is_empty() {
                return Err("invalid fixed-key branch");
            }
            fields.end()?;
            let Some(next) = selected else { break None };
            link = next;
        }
    };
    if nodes.next().is_some() {
        return Err("unused proof nodes");
    }
    Ok(found)
}

fn integer(encoded: &[u8]) -> Check<[u8; 32]> {
    if encoded.len() > 32 || encoded.first() == Some(&0) {
        return Err("invalid state integer");
    }
    let mut word = [0; 32];
    word[32 - encoded.len()..].copy_from_slice(encoded);
    Ok(word)
}

pub(crate) fn storage_root(root: [u8; 32], account: &[u8; 20], proof: &[&[u8]]) -> Check<[u8; 32]> {
    let Some(bytes) = value(root, account, proof)? else {
        return Ok(EMPTY_ROOT);
    };
    let mut encoded = Reader::new(bytes);
    let mut fields = Reader::new(encoded.list()?);
    encoded.end()?;
    fields.uint_u64()?;
    integer(fields.bytes()?)?;
    let storage = fields.bytes()?.try_into().map_err(|_| "invalid storage root")?;
    if fields.bytes()?.len() != 32 {
        return Err("invalid code hash");
    }
    fields.end()?;
    Ok(storage)
}

pub(crate) fn slot(root: [u8; 32], number: u8, proof: &[&[u8]]) -> Check<[u8; 32]> {
    let mut key = [0; 32];
    key[31] = number;
    let Some(bytes) = value(root, &key, proof)? else {
        return Ok([0; 32]);
    };
    let mut encoded = Reader::new(bytes);
    let raw = encoded.bytes()?;
    encoded.end()?;
    if raw.is_empty() {
        return Err("zero must be absent");
    }
    integer(raw)
}

#[cfg(test)]
mod tests {
    use super::super::{hex_prefix, node, rlp};
    use super::*;

    fn list(payload: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        rlp::list(&mut out, payload);
        out
    }

    fn short(path: &[u8], value: &[u8]) -> Vec<u8> {
        let mut payload = Vec::new();
        rlp::bytes(&mut payload, path);
        rlp::bytes(&mut payload, value);
        list(&payload)
    }

    #[test]
    fn present_absent_and_incomplete_are_distinct() {
        let key = [1; 32];
        let raw = node(&[(nibbles(&keccak256(&key)), &[1])], 0);
        let hash = keccak256(&raw);
        assert_eq!(value(hash, &key, &[&raw]), Ok(Some(&[1][..])));
        assert_eq!(value(hash, &[2; 32], &[&raw]), Ok(None));
        assert_eq!(value(EMPTY_ROOT, &key, &[]), Ok(None));
        assert!(value(hash, &key, &[]).is_err());
        assert!(value(EMPTY_ROOT, &key, &[&raw]).is_err());
        assert!(value(hash, &key, &[&raw, &raw]).is_err());
        assert!(value(hash, &key, &[&raw[..raw.len() - 1]]).is_err());
        assert!(value(hash, &key, &[raw.as_slice(); 66]).is_err());
    }

    #[test]
    fn inline_branch_behind_extension_proves_membership_and_absence() {
        let key = [7; 32];
        let path = nibbles(&keccak256(&key));
        let mut sibling = path.clone();
        sibling[63] ^= 1;
        let mut items = vec![(path, &[1][..]), (sibling, &[2][..])];
        items.sort();
        let raw = node(&items, 0);
        let hash = keccak256(&raw);
        assert_eq!(value(hash, &key, &[&raw]), Ok(Some(&[1][..])));
        assert_eq!(value(hash, &[0; 32], &[&raw]), Ok(None));
        // Same long extension, but the selected branch is now absent.
        for (path, _) in &mut items {
            path[63] ^= 2;
        }
        items.sort();
        let raw = node(&items, 0);
        assert_eq!(value(keccak256(&raw), &key, &[&raw]), Ok(None));
    }

    #[test]
    fn noncanonical_paths_and_storage_values_fail_even_under_matching_roots() {
        let key = [0; 32];
        let path = nibbles(&keccak256(&key));
        let good = hex_prefix(&path, true);
        for bad in [
            vec![],
            vec![0x00],
            vec![0x20],
            vec![0x41],
            vec![0x01],
            vec![0; 34],
        ] {
            let raw = short(&bad, &[1]);
            assert!(value(keccak256(&raw), &key, &[&raw]).is_err());
        }
        for bad in [
            vec![],
            vec![0],
            vec![0x80],
            vec![0x81, 1],
            vec![0x82, 0, 1],
            vec![0xc0],
            vec![1, 2],
            vec![0xa1; 34],
        ] {
            let raw = short(&good, &bad);
            assert!(slot(keccak256(&raw), 0, &[&raw]).is_err());
        }
        let good = short(&good, &[0x81, 0xff]);
        assert_eq!(slot(keccak256(&good), 0, &[&good]).unwrap()[31], 0xff);
        let oversized = vec![1; 533];
        assert!(value(keccak256(&oversized), &key, &[&oversized]).is_err());
    }

    #[test]
    fn extension_requires_a_canonical_reference_and_progress() {
        let key = [0; 32];
        let path = nibbles(&keccak256(&key));
        let small = short(&hex_prefix(&[], true), &[1]);
        for len in [0, 1, 63, 64] {
            let ext = short(&hex_prefix(&path[..len], false), &keccak256(&small));
            assert!(value(keccak256(&ext), &key, &[&ext, &small]).is_err());
        }
        for reference in [&[][..], &[0; 31], &[0; 33]] {
            let raw = short(&hex_prefix(&path[..1], false), reference);
            assert!(value(keccak256(&raw), &key, &[&raw]).is_err());
        }
        for n in [0, 1, 3, 15, 16, 17, 18] {
            let raw = list(&vec![rlp::EMPTY; n]);
            assert!(value(keccak256(&raw), &key, &[&raw]).is_err());
        }
    }
}
