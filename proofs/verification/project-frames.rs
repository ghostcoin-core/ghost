// Exercise every public statement constructor and check its binding
// schedule. Compiled only in the temporary verifier source projections.
use super::*;
use crate::NOTE_V3_BYTES;
use crate::ffi::{COIN_REVEAL_BYTES, coin_reveal_from_bytes};
use crate::native::{
    KnowAction, KnowPreimage, PREIMAGE_CONTEXT_BYTES, know_action_public_values,
    know_preimage_public_values,
};
use crate::policy_reveal::{PolicyReveal, policy_reveal_public_values};
include!("domain-adapter.rs");

fn encode(b: Binding, network: &[u8; 42], wire: &[u8]) -> Vec<u8> {
    let p = chain_params_from_bytes(network);
    match b {
        Binding::CoinReveal => {
            crate::reveal::observed(&p, &coin_reveal_from_bytes(wire.try_into().unwrap()))
        }
        Binding::CoinRevealV2 => {
            coin_reveal_v2_public_values(&p, &coin_reveal_v2_from_bytes(wire.try_into().unwrap()))
        }
        Binding::PolicyReveal => {
            policy_reveal_public_values(&p, &policy_reveal_from_bytes(wire.try_into().unwrap()))
        }
        Binding::Hold => {
            crate::hold::observed(&p, &hold_context_from_bytes(wire.try_into().unwrap())).unwrap()
        }
        Binding::DataReveal => crate::data::observed(
            &p,
            &data_reveal_from_bytes(wire.try_into().unwrap()).unwrap(),
        ),
        Binding::Action => {
            know_action_public_values(&p, &know_action_from_bytes(wire.try_into().unwrap()))
        }
        Binding::Preimage => {
            know_preimage_public_values(&p, &know_preimage_from_bytes(wire.try_into().unwrap()))
        }
    }
}

#[test]
fn public_frames() {
    use crate::binding::*;
    let cols: Vec<_> = (0..NUM_KECCAK_COLS).collect();
    let columns: &KeccakCols<usize> = cols.as_slice().borrow();
    let mut text = String::from(
        "-- Public value constructors and binding rows in both source trees.\nnamespace Ghost.Frame\n\n\
      structure Layout where\n  tag : List Nat\n  code : List Nat\n  widths : List Nat\n  order : List Nat\n  start : List Nat\n  size : Nat\n\n",
    );
    let mut checked = vec![];
    for (name, stmt, b, id, ver, typ, purpose, n) in [
        (
            "oldCoin",
            Statement::SaltedCoinReveal,
            Binding::CoinReveal,
            STATEMENT_COIN_REVEAL,
            1,
            Some(COIN_V2),
            PURPOSE_SPEND,
            COIN_REVEAL_BYTES,
        ),
        (
            "coin",
            Statement::CoinRevealV2,
            Binding::CoinRevealV2,
            STATEMENT_COIN_REVEAL,
            2,
            Some(COIN_V2),
            PURPOSE_SPEND,
            COIN_REVEAL_V2_BYTES,
        ),
        (
            "release",
            Statement::SaltedDataReveal,
            Binding::DataReveal,
            STATEMENT_DATA_REVEAL,
            1,
            Some(DATA_V2),
            PURPOSE_REVEAL,
            DATA_REVEAL_BYTES,
        ),
        (
            "revoke",
            Statement::SaltedDataReveal,
            Binding::DataReveal,
            STATEMENT_DATA_REVEAL,
            1,
            Some(DATA_V2),
            PURPOSE_REVOKE,
            DATA_REVEAL_BYTES,
        ),
        (
            "hold",
            Statement::SaltedHold,
            Binding::Hold,
            STATEMENT_HOLD,
            1,
            Some(DATA_V2),
            PURPOSE_HOLD,
            HOLD_CONTEXT_BYTES,
        ),
        (
            "policy",
            Statement::PolicyReveal,
            Binding::PolicyReveal,
            STATEMENT_POLICY_REVEAL,
            1,
            Some(COIN_V2),
            PURPOSE_POLICY_SPEND,
            POLICY_REVEAL_BYTES,
        ),
        (
            "action",
            Statement::KnowAction,
            Binding::Action,
            STATEMENT_KNOW_ACTION,
            1,
            None,
            PURPOSE_ACTION,
            ACTION_STATEMENT_BYTES,
        ),
        (
            "preimage",
            Statement::KnowPreimage,
            Binding::Preimage,
            STATEMENT_KNOW_PREIMAGE,
            1,
            None,
            PURPOSE_PREIMAGE,
            PREIMAGE_STATEMENT_BYTES,
        ),
    ] {
        let mut code = vec![id, ver];
        if let Some(leaf) = typ {
            code.extend(leaf);
        }
        code.push(purpose);
        let at = 42 + code.len();
        let mut index = 0;
        let mut widths = vec![];
        let mut fields = vec![];
        for f in b.layout() {
            assert_eq!(f.offset, index);
            assert!(f.width > 0);
            index += f.width;
            if f.offset >= at {
                widths.push(f.width);
                fields.push(f.name);
            }
        }
        assert_eq!(index, b.fields_len());
        assert_eq!(index, at + widths.iter().sum::<usize>());
        assert_eq!(
            [
                b.offset("chain_id"),
                b.offset("version"),
                b.offset("domain"),
                b.offset("statement"),
                b.offset("statement_version"),
                b.offset("purpose")
            ],
            [0, 8, 10, 42, 43, at - 1]
        );
        if typ.is_some() {
            assert_eq!(b.offset("type"), 44);
        }
        let order: Vec<usize> = match b {
            Binding::CoinReveal => vec![0, 1, 2, 7, 3, 4, 5, 6],
            Binding::CoinRevealV2 => vec![0, 1, 2, 6, 3, 4, 5, 7],
            _ => (0..fields.len()).collect(),
        };
        let mut sorted = order.clone();
        sorted.sort();
        assert_eq!(sorted, (0..fields.len()).collect::<Vec<_>>());
        let prefix = match b {
            Binding::Hold => DATA_V2.to_vec(),
            Binding::DataReveal => vec![purpose],
            _ => vec![],
        };
        // Mark each input byte by both digits of its index and exercise
        // constant and alternating patterns through the real decoders.
        for pattern in 0..5 {
            let val = |i: usize| match pattern {
                0 => 0u8,
                1 => 255,
                2 => i as u8,
                3 => (i >> 8) as u8,
                _ => (i.wrapping_mul(137) + 87) as u8,
            };
            let network: [u8; 42] = std::array::from_fn(val);
            let mut arg = prefix.clone();
            let mut next = 42;
            let mut pieces = vec![Vec::new(); order.len()];
            for &j in &order {
                let bytes: Vec<u8> = (next..next + widths[j]).map(val).collect();
                next += bytes.len();
                arg.extend(&bytes);
                pieces[j] = bytes;
            }
            assert_eq!(arg.len(), n);
            let values = encode(b, &network, &arg);
            let mut expected = network.to_vec();
            expected.extend(&code);
            expected.extend(pieces.concat());
            let frame = [tag_bytes(b.tag()), expected.clone()].concat();
            assert_eq!(frame.len(), b.input_len());
            expected.extend(keccak256(&frame));
            assert_eq!(values, expected, "field order in {name}");
        }
        let air = stmt.air();
        let s = &air.schedule;
        assert_eq!(air.num_public_values(), index + 32);
        for (i, &value) in code.iter().enumerate() {
            if b != Binding::DataReveal || 42 + i != at - 1 {
                assert!(s.public_consts.contains(&(42 + i, value)));
            }
        }
        let checks = Checks {
            air: &air,
            assertions: get_symbolic_constraints(&air, AirLayout::from_air(&air)),
            columns,
        };
        checks.sources();
        block(
            &air,
            s.hashes.len() - 1,
            b.tag(),
            &[Seg::Public {
                offset: 0,
                len: index,
            }],
            Some(index),
        );
        checked.push(stmt);
        writeln!(text,"-- {}\ndef {name} : Layout := ⟨{:?},\n  {code:?}, {widths:?}, {order:?}, {prefix:?}, {index}⟩",fields.join(", "),tag_bytes(b.tag())).unwrap();
    }
    assert!(Statement::ALL.iter().all(|x| checked.contains(x)));
    for c in 0..=u8::MAX {
        let mut wire = [0; DATA_REVEAL_BYTES];
        wire[0] = c;
        let expected = c == PURPOSE_REVEAL || c == PURPOSE_REVOKE;
        let result = data_reveal_from_bytes(&wire);
        assert_eq!(result.is_ok(), expected);
        if let Ok(tx) = result {
            assert_eq!(tx.purpose.code(), c);
        }
    }
    text.push_str("\nend Ghost.Frame\n");
    let file = std::path::PathBuf::from(std::env::var_os("GHOST_PROJECTION").unwrap());
    std::fs::write(file.with_file_name("FrameLayout.lean"), text).unwrap();
}
