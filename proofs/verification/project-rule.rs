// The two private digest constraints and the rule input switch.
// Compiled only with the opening projection in a temporary source tree.
use super::*;
use crate::schedule::CarriedOutput;

#[test]
fn rule_profile() {
    use Seg::*;

    let cols: Vec<_> = (0..NUM_KECCAK_COLS).collect();
    let columns: &KeccakCols<usize> = cols.as_slice().borrow();
    let mut result = String::new();
    let mut examples = String::new();
    for air in [
        Statement::CoinRevealV2.air(),
        crate::scale::reveal_air(crate::scale::SCALE_NUM_QUERIES),
    ] {
        let checks = Checks {
            air: &air,
            assertions: get_symbolic_constraints(&air, AirLayout::from_air(&air)),
            columns,
        };
        checks.sources();
        let s = &air.schedule;
        let sw = s.switch.unwrap();
        assert_eq!(
            (sw.bit, sw.nonzero, sw.nonzero_len, sw.inverse),
            (102, 135, 32, 167)
        );
        assert_eq!((air.height(), air.width(), CARRY), (2048, 3890, 3722));
        assert_eq!(EMPTY_RULE, [0; 32]);
        assert_eq!(POLICY_ADDRESS_BYTES, 20);
        let rule = CarriedOutput {
            col: 103,
            gate: None,
        };
        let auth = CarriedOutput {
            col: 135,
            gate: Some(sw.bit),
        };
        block_output(
            &air,
            0,
            TAG_REVEAL_POLICY_V2,
            &[
                Const(vec![0; 12]),
                Free(20),
                Free(32),
                Free(32),
                Carried { col: 135, len: 32 },
                Free(32),
                Free(32),
            ],
            None,
            Some(rule),
        );
        block_output(
            &air,
            1,
            TAG_POLICY_OVERRIDE_V1,
            &[Free(32)],
            None,
            Some(auth),
        );
        block(
            &air,
            2,
            TAG_COIN_FINGERPRINT_V2,
            &[
                Free(32),
                Carried { col: 0, len: 32 },
                Carried { col: 32, len: 32 },
                Carried { col: 64, len: 16 },
                Const(COIN_V2.to_vec()),
                Const(vec![0; 32]),
                Gated {
                    col: 103,
                    len: 32,
                    gate: 102,
                },
            ],
            None,
        );
        let bit = col(CARRY + sw.bit);
        checks.require(bit.clone() * (bit.clone() - num(1)));
        let sum = (0..32).fold(num(0), |acc, k| acc + col(CARRY + sw.nonzero + k));
        checks.require(bit.clone() * (sum * col(CARRY + sw.inverse) - num(1)));
        assert_eq!(air.carried_outputs.len(), 2);
        for (i, expected) in [rule, auth].into_iter().enumerate() {
            let (selector, actual) = air.carried_outputs[i];
            assert_eq!(actual, expected);
            let end = last_row(s.first_perm(i + 1) - 1);
            assert!(checks.active(selector, end));
            let sel = match actual.gate {
                None => periodic(selector),
                Some(_) => periodic(selector) * bit.clone(),
            };
            for j in 0..16 {
                let c = CARRY + actual.col + 2 * j;
                let limbs = col(c) + col(c + 1) * num(256);
                checks.require(sel.clone() * (col(out(columns, j)) - limbs));
            }
        }
        let mut text = String::from(
            "-- Checked positions and message prefixes for ordinary input rules.\nnamespace Ghost.Rule\n\n",
        );
        for (i, tag) in [(0, TAG_REVEAL_POLICY_V2), (1, TAG_POLICY_OVERRIDE_V1)].into_iter() {
            let name = if i == 0 { "rule" } else { "override" };
            writeln!(
                text,
                "def {name}Start : Nat := {}",
                first_row(s.first_perm(i))
            )
            .unwrap();
            writeln!(
                text,
                "def {name}End : Nat := {}",
                last_row(s.first_perm(i + 1) - 1)
            )
            .unwrap();
            writeln!(text, "def {name}Tag : List Nat := {:?}", tag_bytes(tag)).unwrap();
        }
        for (name, pos) in [
            ("useBit", sw.bit),
            ("ruleBase", rule.col),
            ("overrideBase", sw.nonzero),
            ("inverse", sw.inverse),
        ] {
            writeln!(text, "def {name} : Nat := {}", CARRY + pos).unwrap();
        }
        text.push_str("\nend Ghost.Rule\n");
        if !result.is_empty() {
            assert_eq!(text, result);
        }
        result = text;
        let sample = cases(columns, &air);
        if !examples.is_empty() {
            assert_eq!(examples, sample);
        }
        examples = sample;
    }
    let output = std::path::PathBuf::from(std::env::var_os("GHOST_PROJECTION").unwrap());
    std::fs::write(output.with_file_name("RuleLayout.lean"), result).unwrap();
    std::fs::write(output.with_file_name("RuleWitnesses.lean"), examples).unwrap();
}

fn pack(bytes: &[u8]) -> String {
    let mut text = String::from("0x");
    for b in bytes.iter().rev() {
        write!(text, "{b:02x}").unwrap();
    }
    text
}

fn cases(columns: &KeccakCols<usize>, air: &StatementAir) -> String {
    let mut text = String::from("import RuleSample\n\nnamespace Ghost.Rule\n\n");
    for (name, enabled) in [("plainCase", false), ("activeCase", true)] {
        let a = crate::reveal_v2::example_assignment(enabled);
        let execution = crate::schedule::execute(&air.schedule, &a);
        let matrix = air.generate_trace(&execution, &a);
        let public: Vec<_> = a.public.iter().copied().map(F::from_u8).collect();
        p3_air::check_constraints(air, &matrix, &public);
        let get = |r: usize, c: usize| matrix.values[r * air.width() + c].as_canonical_u32();
        let mut copies = Vec::new();
        let mut blocks = Vec::new();
        let mut digests = Vec::new();
        for col in CARRY..=3889 {
            let v = get(0, col);
            assert!((0..air.height()).all(|r| get(r, col) == v));
            if col != 3889 {
                copies.extend(u16::try_from(v).unwrap().to_le_bytes());
            }
        }
        for r in (0..120).step_by(NUM_ROUNDS) {
            for j in 0..RATE_BYTES {
                blocks.push((0..8).fold(0u8, |v, k| {
                    let bit = get(r, BITS + 8 * j + k);
                    assert!(bit <= 1);
                    v | ((bit as u8) << k)
                }));
            }
            for j in 0..16 {
                digests.extend(
                    u16::try_from(get(r + NUM_ROUNDS - 1, out(columns, j)))
                        .unwrap()
                        .to_le_bytes(),
                );
            }
        }
        assert_eq!(get(0, 3824), u32::from(enabled));
        let rule = &blocks[..215];
        let auth = &blocks[272..329];
        assert_eq!(keccak256(rule), digests[32..64]);
        assert_eq!(keccak256(auth), digests[64..96]);
        writeln!(
            text,
            "def {name} : Example := ⟨{}, {}, {}, {}, {}, {}⟩",
            pack(&blocks),
            pack(&digests),
            pack(&copies),
            get(0, 3889),
            pack(rule),
            pack(auth)
        )
        .unwrap();
    }
    text.push_str("\nend Ghost.Rule\n");
    text
}
