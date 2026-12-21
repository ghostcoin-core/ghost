//! Native checkpoint builder companion. The caller supplies a previously
//! authenticated start followed by consecutive RLP headers on stdin. Use the
//! very same proof-of-work checks as a new client, never its saved-header path.
use ghost_client::{ChainParams, HeaderChain, PinnedStart, U256, header_chain::ParsedHeader};
use std::{
    error::Error,
    io::{self, BufRead},
    time::{SystemTime, UNIX_EPOCH},
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const GENESIS: &str = "7c89bbc7eaa62e1924c31cad47fa0d00228bd1c88af64a720ce7882e2783605f";
const GENESIS_TIME: u64 = 1797256800;
const PARAMS: ChainParams = ChainParams {
    block_time: 30,
    half_life: 3600,
    start_difficulty: 16384,
    min_difficulty: 4096,
    future_drift: 30,
};

fn decode(text: &str) -> Result<Vec<u8>> {
    if text.is_empty()
        || text.len() > 131072
        || text.len() % 2 != 0
        || !text.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err("invalid hexadecimal input".into());
    }
    Ok((0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16))
        .collect::<std::result::Result<_, _>>()?)
}

fn hash(text: &str) -> Result<[u8; 32]> {
    decode(text)?
        .try_into()
        .map_err(|_| "invalid hash width".into())
}

fn check(input: impl BufRead, now: u64) -> Result<HeaderChain> {
    let mut lines = input.lines();
    // First the start height, cumulative work (hex) and hash. Then zero
    // or more lines of key height and hash, a blank line, and the RLP
    // headers (one per line, starting with the trusted block itself).
    let first = lines.next().ok_or("missing start")??;
    let parts = first.split_whitespace().collect::<Vec<_>>();
    let [number, work, start] = parts.as_slice() else {
        return Err("invalid start".into());
    };
    let height = number.parse::<u64>()?;
    let total_work = U256::from_be_bytes(&decode(work)?).ok_or("invalid work")?;
    let mut key_blocks = vec![];
    loop {
        let line = lines.next().ok_or("missing start header")??;
        if line.is_empty() {
            break;
        }
        if key_blocks.len() >= 3 {
            return Err("too many key blocks".into());
        }
        let (n, h) = line.split_once(' ').ok_or("invalid key")?;
        key_blocks.push((n.parse()?, hash(h)?));
    }
    let header = decode(&lines.next().ok_or("missing start header")??)?;
    let mut chain = if height == 0 {
        if !key_blocks.is_empty()
            || hash(start)? != hash(GENESIS)?
            || total_work != U256::from(PARAMS.start_difficulty)
        {
            return Err("wrong test network genesis".into());
        }
        HeaderChain::from_genesis(&header, PARAMS)
    } else {
        if key_blocks.first() != Some(&(0, hash(GENESIS)?)) {
            return Err("wrong test network".into());
        }
        HeaderChain::from_pinned(
            PinnedStart {
                header,
                height,
                total_work,
                genesis_timestamp: GENESIS_TIME,
                key_blocks,
            },
            PARAMS,
        )
    }
    .map_err(|e| format!("invalid start: {e:?}"))?;
    if chain.start_hash() != hash(start)? {
        return Err("wrong start hash".into());
    }
    loop {
        let batch = lines
            .by_ref()
            .take(128)
            .map(|line| decode(&line?))
            .collect::<Result<Vec<_>>>()?;
        if batch.is_empty() {
            break;
        }
        let headers = batch
            .iter()
            .map(|raw| ParsedHeader::parse(raw).map_err(|e| format!("invalid header: {e:?}")))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let before = chain.best_height();
        let (added, error) = chain.add_parsed_headers(&headers, now);
        if let Some(e) = error {
            return Err(format!("refused header after {}: {e:?}", chain.best_height()).into());
        }
        if added.len() != batch.len()
            || chain.best_height().checked_sub(before) != Some(batch.len() as u64)
        {
            return Err("input must extend one chain".into());
        }
    }
    Ok(chain)
}

fn main() -> Result<()> {
    let chain = check(
        io::stdin().lock(),
        SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs(),
    )?;
    print!("{} ", chain.best_height());
    for b in chain.best_hash() {
        print!("{b:02x}");
    }
    print!(" ");
    for b in chain.best_total_work().to_be_bytes() {
        print!("{b:02x}");
    }
    println!();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    // Public test network headers 0 and 1, in wire order. Exercise an
    // actual verified extension, then the same start at a nonzero height.
    const PAIR: &str = include_str!("../tests/fixtures/check_pin.hex");
    const ONE: &str = "4beb59146d46072a67732e53c8c71a03426030e97ccec8afcb574901708c8379";

    #[test]
    fn verified_extension_and_resume_agree() {
        let input = format!("0 4000 {GENESIS}\n\n{PAIR}");
        let chain = check(input.as_bytes(), GENESIS_TIME + 86400).unwrap();
        assert_eq!(chain.best_height(), 1);
        assert_eq!(chain.best_hash(), hash(ONE).unwrap());
        let total = chain.best_total_work();
        let work = total
            .to_be_bytes()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>();
        let last = PAIR.lines().nth(1).unwrap();
        let start = format!("1 {work} {ONE}\n0 {GENESIS}\n\n{last}\n");
        let resumed = check(start.as_bytes(), GENESIS_TIME + 86400).unwrap();
        assert_eq!(resumed.best_hash(), chain.best_hash());
        assert_eq!(resumed.best_total_work(), total);
        assert!(check(start.replace(ONE, GENESIS).as_bytes(), GENESIS_TIME + 86400).is_err());
    }

    #[test]
    fn reject_invalid_start_and_incomplete_extension() {
        let genesis = PAIR.lines().next().unwrap();
        for input in [
            format!("0 4001 {GENESIS}\n\n{genesis}\n"),
            format!("0 4000 {ONE}\n\n{genesis}\n"),
            format!("0 4000 {GENESIS}\n0 {GENESIS}\n\n{genesis}\n"),
            format!("1 8000 {ONE}\n\n{genesis}\n"),
            format!("0 4000 {GENESIS}\n\n{genesis}\n00\n"),
            format!("0 4000 {GENESIS}\n\n{genesis}\n0\n"),
        ] {
            assert!(check(input.as_bytes(), GENESIS_TIME + 86400).is_err());
        }
    }
}
