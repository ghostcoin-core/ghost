pub(super) fn invoke(before: &super::ProvenChain, now: &super::ProvenChain, branch: u8) -> String {
    CALLS.set(Calls::default());
    let fee = before.coin_reveal_fee().unwrap().wei();
    let chain = ProvenChain {
        tail: Tail {
            network: 3,
            tip_hash: number(9),
            tip_height: before.tip_height(),
        },
        old: None,
        prices: super::copy_tail(before),
    };
    let marker = number(15);
    let coin = FoundCoin {
        number: 2,
        amount: Amount(fee + 1000),
        commitment: number(11),
        tree_index: 1,
        position: 2,
        marker: Field(marker),
    };
    let mut record = RecoveredCoin {
        coin,
        chain_id: 1,
        path: Some(Box::new(0)),
        tip: chain.checked_tip(),
        status: CoinStatus::Settled(HeaderRoot {
            height: 4,
            root: number(21),
        }),
    };
    let terms = CoinSpendTerms {
        chain_id: 1,
        max_fee: Amount(if branch == 5 { fee - 1 } else { fee }),
        action: CoinSpend::Partial {
            recipient: number(77),
            amount: Amount(40),
        },
    };
    let supply = Supply {
        id: 0,
        marker,
        note: [77; 380],
        tag: [79; 16],
    };
    let result = record.public_payment(&chain, terms, &supply);
    let input = INPUT.take();
    let built = match result {
        Ok(built) => built,
        Err(e) => {
            assert!(input.is_none());
            return format!("(.inl {})", reason(e));
        }
    };
    assert!(input.is_some());
    assert_eq!(built.height, 4);
    let made = wei(&built.statement().fee);
    assert_eq!(made, fee);
    let later = ProvenChain {
        tail: Tail {
            network: 3,
            tip_hash: number(16),
            tip_height: now.tip_height(),
        },
        old: (branch == 1).then_some(number(21)),
        prices: super::copy_tail(now),
    };
    if branch != 4 {
        record.tip = later.checked_tip();
    }
    if branch == 6 {
        record.coin.marker = Field(number(16));
    }
    record.status = if branch == 3 {
        CoinStatus::Spent
    } else {
        CoinStatus::Settled(HeaderRoot {
            height: later.tip_height() - 2,
            root: number(if matches!(branch, 1 | 2) { 20 } else { 21 }),
        })
    };
    let submitted = match built.encode_tracked(&later, &record) {
        Err(e) => format!("some {}", reason(e)),
        Ok((bytes, pending)) => {
            assert_eq!(bytes.len(), 1_638_987);
            assert_eq!(&bytes[159..191], &number::<32>(made));
            assert_eq!(&bytes[127..159], &number::<32>(40));
            assert_eq!(pending.network, later.network());
            CALLS.with_borrow(|c| assert_eq!(c.bytes.as_deref(), Some(bytes.as_slice())));
            "none".to_owned()
        }
    };
    format!("(.inr ({made},{submitted}))")
}
