pub(super) fn invoke(
    before: &super::ProvenChain,
    now: &super::ProvenChain,
    branch: u8,
    revoke: bool,
) -> String {
    CALLS.set(Calls::default());
    let fee = before.data_reveal_fee().unwrap().wei();
    let chain = ProvenChain {
        tail: Tail {
            network: 3,
            tip_hash: [9; 32],
            tip_height: before.tip_height(),
        },
        old: None,
        prices: super::copy_tail(before),
    };
    let mut record = FoundData {
        commit: DataCommit {
            marker: Field([10; 32]),
            content_fingerprint: Field([18; 32]),
        },
        tip: chain.checked_tip(),
        chain_id: 1,
        root: [11; 32],
        status: DataMarkerStatus::Unspent {
            witness: Box::new(AbsenceWitness),
        },
    };
    let terms = DataRevealTerms {
        purpose: if revoke {
            DataPurpose::Revoke
        } else {
            DataPurpose::Reveal
        },
        party: [29; 20],
        fee: Amount(fee),
    };
    let (params, req) = match record.public_release(&chain, &Ownership(branch != 5), terms) {
        Ok(pair) => pair,
        Err(e) => return format!("(.inl {})", reason(e)),
    };
    assert_eq!(req.fee, Amount(fee).to_bytes());
    let statement = DataReveal {
        purpose: req.purpose,
        root: req.root,
        party: req.party,
        fee: req.fee,
        rule: req.rule,
        marker: *record.commit().marker.as_bytes(),
        cf: *record.commit().content_fingerprint.as_bytes(),
    };
    let built = BuiltDataReveal {
        params,
        statement,
        network: chain.network(),
        proof: proof(3),
    };
    let later = ProvenChain {
        tail: Tail {
            network: 3,
            tip_hash: [16; 32],
            tip_height: now.tip_height(),
        },
        old: None,
        prices: super::copy_tail(now),
    };
    if branch != 4 {
        record.tip = later.checked_tip();
    }
    match branch {
        1 => record.root = [12; 32],
        2 => record.commit.content_fingerprint = Field([19; 32]),
        3 => record.status = DataMarkerStatus::Spent { position: 1 },
        6 => record.commit.marker = Field([22; 32]),
        _ => (),
    }
    let submitted = match built.encode_tracked(&later, &record) {
        Err(e) => format!("some {}", reason(e)),
        Ok((bytes, pending)) => {
            assert_eq!(bytes.len(), 1_638_747);
            assert_eq!(&bytes[159..191], &Amount(fee).to_bytes());
            assert_eq!(bytes[106], if revoke { 2 } else { 1 });
            assert_eq!(pending.network, later.network());
            CALLS.with_borrow(|c| assert_eq!(c.bytes.as_deref(), Some(bytes.as_slice())));
            "none".to_owned()
        }
    };
    format!("(.inr ({fee},{submitted}))")
}
