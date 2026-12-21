// Only the target selection stage. The project script inserts the client's
// decision tree and number check verbatim. Synthetic key identifiers model
// whole-byte equality after parsing. The actual client runs in rust-client.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
struct Amount(u128);
impl Amount {
    fn wei(self) -> u128 { self.0 }
}
struct Coin {
    amount: Amount,
    number: u64,
}
impl Coin {
    // INSERT NEXT
}
struct PhantomKey(u8);
impl PhantomKey {
    fn parse(&saved: &u8) -> Result<Self, ()> {
        if saved == 0 { Err(()) } else { Ok(Self(saved)) }
    }
    fn key_bytes(&self) -> &Self { self }
    fn as_bytes(&self) -> &[u8] { std::slice::from_ref(&self.0) }
}
enum CoinSpend {
    Full { recipient: [u8; 20] },
    Partial { recipient: [u8; 20], amount: Amount },
    Claim { new_key: PhantomKey, backup: u8 },
}
#[derive(Debug)]
enum RevealError { ClaimToSameKey, NumbersExhausted }
#[allow(dead_code)]
enum CoinSpendError { FeeLimit, Amount, Recipient, Reveal(RevealError), ClaimBackup }

fn select(coin: &Coin, fee: Amount, max_fee: Amount, action: CoinSpend)
    -> Result<[u8; 20], CoinSpendError>
{
    let key = PhantomKey(1);
    // INSERT LOGIC
    Ok(recipient)
}

fn main() {
    let mut checked = 0;
    for number in [0, u64::MAX - 1, u64::MAX] {
        for value in 0..=10u128 {
            let coin = Coin { number, amount: Amount(value) };
            for cost in 0..=11u128 {
                for limit in [0, 5, 11] {
                    let allowed = cost <= limit && cost < value;
                    let next = number < u64::MAX;
                    let mut test = |action, expected, byte: u8| {
                        let answer = select(&coin, Amount(cost), Amount(limit), action).ok();
                        assert_eq!(answer, if expected { Some([byte; 20]) } else { None });
                        checked += 1;
                    };
                    for byte in [0, 1] {
                        let recipient = [byte; 20];
                        let pay = allowed && next && byte != 0;
                        test(CoinSpend::Full { recipient }, pay, byte);
                        for n in 0..=11 {
                            let action = CoinSpend::Partial { recipient, amount: Amount(n) };
                            test(action, pay && n > 0 && n + cost < value, byte);
                        }
                    }
                    for k in [1, 2] {
                        for backup in [0, 1, 2, 3] {
                            let action = CoinSpend::Claim { new_key: PhantomKey(k), backup };
                            test(action, allowed && k != 1 && k == backup, 0);
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 40392);
    println!("Checked {checked} native plan decisions");
}
