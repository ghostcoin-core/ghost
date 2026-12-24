//! Bounded `postcard` deserialization for untrusted proof payloads.
//!
//! Plonky3 proof structs contain nested `Vec`s (`Vec<Vec<Vec<F>>>`,
//! `Vec<Vec<EF>>`, etc.). In `postcard`, an empty `Vec` encodes as a single
//! `0x00` byte while consuming 24 bytes of heap header on 64-bit platforms, so
//! unbounded deserialization of a crafted 1–2 MiB payload can amplify heap
//! allocations ~24× before shape validation runs.
//!
//! [`GuardDeserializer`] wraps `postcard`'s slice deserializer and enforces
//! strict ceilings on total `Vec`/map allocations, per-sequence length, total
//! decoded elements, and recursion depth before allocations occur.

use core::fmt;

use postcard::Deserializer as PostcardDeserializer;
use serde::Serialize;
use serde::de::{
    self, Deserialize, DeserializeSeed, Deserializer, EnumAccess, MapAccess, SeqAccess, VariantAccess, Visitor,
};

use crate::ProofError;

/// Structural resource limits enforced during proof deserialization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DeserializeBudget {
    /// Maximum number of variable-length sequence/map containers (`Vec`s)
    /// decoded in one proof.
    pub(crate) max_seqs: usize,
    /// Maximum declared or decoded length of any single sequence/map.
    pub(crate) max_seq_len: usize,
    /// Maximum total elements decoded across all variable-length sequences/maps.
    pub(crate) max_elems: usize,
    /// Maximum serde container nesting depth.
    pub(crate) max_depth: usize,
}

/// Budget for standalone `StarkProof<Config>` and `scale::StarkProof` payloads.
///
/// Even at 96–128 queries and 3,890 columns, a valid proof decodes far fewer
/// than 32,768 `Vec`s and 1,500,000 sequence elements; capping containers at
/// 32,768 keeps worst-case empty-`Vec` header allocation under ~768 KiB.
pub(crate) const STARK_PROOF_BUDGET: DeserializeBudget = DeserializeBudget {
    max_seqs: 32_768,
    max_seq_len: 16_384,
    max_elems: 1_500_000,
    max_depth: 24,
};

/// Budget for recursive `LayerProof` (`BatchProof<ScaleConfig>`) payloads.
///
/// Covers up to 15 tables (ML-DSA chunks and 5-table recursion layers) and up
/// to 256 queries while capping empty-`Vec` header amplification under ~1.5 MiB.
pub(crate) const LAYER_PROOF_BUDGET: DeserializeBudget = DeserializeBudget {
    max_seqs: 65_536,
    max_seq_len: 16_384,
    max_elems: 2_000_000,
    max_depth: 24,
};

#[derive(Debug)]
struct BudgetError;

impl fmt::Display for BudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("proof deserialization failed or exceeded structural bounds")
    }
}

impl core::error::Error for BudgetError {}

impl de::Error for BudgetError {
    fn custom<T: fmt::Display>(_msg: T) -> Self {
        BudgetError
    }
}

struct BudgetState {
    remaining_seqs: usize,
    max_seq_len: usize,
    remaining_elems: usize,
    depth: usize,
    max_depth: usize,
}

impl BudgetState {
    fn new(b: DeserializeBudget) -> Self {
        Self {
            remaining_seqs: b.max_seqs,
            max_seq_len: b.max_seq_len,
            remaining_elems: b.max_elems,
            depth: 0,
            max_depth: b.max_depth,
        }
    }

    fn enter(&mut self) -> Result<(), BudgetError> {
        if self.depth >= self.max_depth {
            return Err(BudgetError);
        }
        self.depth += 1;
        Ok(())
    }

    fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn charge_seq(&mut self, hint: Option<usize>) -> Result<(), BudgetError> {
        if self.remaining_seqs == 0 {
            return Err(BudgetError);
        }
        self.remaining_seqs -= 1;
        if let Some(len) = hint {
            if len > self.max_seq_len || len > self.remaining_elems {
                return Err(BudgetError);
            }
        }
        Ok(())
    }

    fn charge_elem(&mut self, seq_count: &mut usize) -> Result<(), BudgetError> {
        if *seq_count >= self.max_seq_len || self.remaining_elems == 0 {
            return Err(BudgetError);
        }
        *seq_count += 1;
        self.remaining_elems -= 1;
        Ok(())
    }
}

struct GuardDeserializer<'a, D> {
    inner: D,
    budget: &'a mut BudgetState,
}

struct GuardVisitor<'a, V> {
    visitor: V,
    budget: &'a mut BudgetState,
    charge_seq: bool,
}

struct GuardSeed<'a, T> {
    seed: T,
    budget: &'a mut BudgetState,
}

impl<'de, T: DeserializeSeed<'de>> DeserializeSeed<'de> for GuardSeed<'_, T> {
    type Value = T::Value;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        self.seed
            .deserialize(GuardDeserializer {
                inner: deserializer,
                budget: self.budget,
            })
            .map_err(de::Error::custom)
    }
}

struct CountingSeed<'a, T> {
    seed: T,
    budget: &'a mut BudgetState,
    count: &'a mut usize,
    charge: bool,
}

impl<'de, T: DeserializeSeed<'de>> DeserializeSeed<'de> for CountingSeed<'_, T> {
    type Value = T::Value;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        if self.charge {
            self.budget.charge_elem(self.count).map_err(de::Error::custom)?;
        }
        self.seed
            .deserialize(GuardDeserializer {
                inner: deserializer,
                budget: self.budget,
            })
            .map_err(de::Error::custom)
    }
}

struct GuardSeq<'a, A> {
    access: A,
    budget: &'a mut BudgetState,
    count: usize,
    charge_elems: bool,
}

impl<'de, A: SeqAccess<'de>> SeqAccess<'de> for GuardSeq<'_, A> {
    type Error = BudgetError;

    fn next_element_seed<T>(&mut self, seed: T) -> Result<Option<T::Value>, Self::Error>
    where
        T: DeserializeSeed<'de>,
    {
        let wrapped = CountingSeed {
            seed,
            budget: self.budget,
            count: &mut self.count,
            charge: self.charge_elems,
        };
        self.access.next_element_seed(wrapped).map_err(|_| BudgetError)
    }

    fn size_hint(&self) -> Option<usize> {
        let hint = self.access.size_hint()?;
        if self.charge_elems {
            Some(hint.min(self.budget.max_seq_len).min(self.budget.remaining_elems))
        } else {
            Some(hint)
        }
    }
}

struct GuardMap<'a, A> {
    access: A,
    budget: &'a mut BudgetState,
    count: usize,
}

impl<'de, A: MapAccess<'de>> MapAccess<'de> for GuardMap<'_, A> {
    type Error = BudgetError;

    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>
    where
        K: DeserializeSeed<'de>,
    {
        let wrapped = CountingSeed {
            seed,
            budget: self.budget,
            count: &mut self.count,
            charge: true,
        };
        self.access.next_key_seed(wrapped).map_err(|_| BudgetError)
    }

    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value, Self::Error>
    where
        V: DeserializeSeed<'de>,
    {
        self.access
            .next_value_seed(GuardSeed {
                seed,
                budget: self.budget,
            })
            .map_err(|_| BudgetError)
    }

    fn size_hint(&self) -> Option<usize> {
        let hint = self.access.size_hint()?;
        Some(hint.min(self.budget.max_seq_len).min(self.budget.remaining_elems))
    }
}

struct GuardEnum<'a, A> {
    access: A,
    budget: &'a mut BudgetState,
}

impl<'a, 'de, A: EnumAccess<'de>> EnumAccess<'de> for GuardEnum<'a, A> {
    type Error = BudgetError;
    type Variant = GuardVariant<'a, A::Variant>;

    fn variant_seed<V>(self, seed: V) -> Result<(V::Value, Self::Variant), Self::Error>
    where
        V: DeserializeSeed<'de>,
    {
        let (val, variant) = self
            .access
            .variant_seed(GuardSeed {
                seed,
                budget: self.budget,
            })
            .map_err(|_| BudgetError)?;
        Ok((
            val,
            GuardVariant {
                access: variant,
                budget: self.budget,
            },
        ))
    }
}

struct GuardVariant<'a, A> {
    access: A,
    budget: &'a mut BudgetState,
}

impl<'de, A: VariantAccess<'de>> VariantAccess<'de> for GuardVariant<'_, A> {
    type Error = BudgetError;

    fn unit_variant(self) -> Result<(), Self::Error> {
        self.access.unit_variant().map_err(|_| BudgetError)
    }

    fn newtype_variant_seed<T>(self, seed: T) -> Result<T::Value, Self::Error>
    where
        T: DeserializeSeed<'de>,
    {
        self.access
            .newtype_variant_seed(GuardSeed {
                seed,
                budget: self.budget,
            })
            .map_err(|_| BudgetError)
    }

    fn tuple_variant<V>(self, len: usize, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        self.budget.enter()?;
        let res = self.access.tuple_variant(
            len,
            GuardVisitor {
                visitor,
                budget: self.budget,
                charge_seq: false,
            },
        );
        self.budget.leave();
        res.map_err(|_| BudgetError)
    }

    fn struct_variant<V>(self, fields: &'static [&'static str], visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        self.budget.enter()?;
        let res = self.access.struct_variant(
            fields,
            GuardVisitor {
                visitor,
                budget: self.budget,
                charge_seq: false,
            },
        );
        self.budget.leave();
        res.map_err(|_| BudgetError)
    }
}

macro_rules! forward_visit {
    ($($method:ident($ty:ty)),* $(,)?) => {
        $(
            fn $method<E: de::Error>(self, v: $ty) -> Result<Self::Value, E> {
                self.visitor.$method::<BudgetError>(v).map_err(de::Error::custom)
            }
        )*
    };
}

impl<'de, V: Visitor<'de>> Visitor<'de> for GuardVisitor<'_, V> {
    type Value = V::Value;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.visitor.expecting(formatter)
    }

    forward_visit!(
        visit_bool(bool),
        visit_i8(i8),
        visit_i16(i16),
        visit_i32(i32),
        visit_i64(i64),
        visit_i128(i128),
        visit_u8(u8),
        visit_u16(u16),
        visit_u32(u32),
        visit_u64(u64),
        visit_u128(u128),
        visit_f32(f32),
        visit_f64(f64),
        visit_char(char),
        visit_str(&str),
        visit_borrowed_str(&'de str),
        visit_bytes(&[u8]),
        visit_borrowed_bytes(&'de [u8]),
    );

    fn visit_none<E: de::Error>(self) -> Result<Self::Value, E> {
        self.visitor.visit_none::<BudgetError>().map_err(de::Error::custom)
    }

    fn visit_some<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        self.budget.enter().map_err(de::Error::custom)?;
        let res = self.visitor.visit_some(GuardDeserializer {
            inner: deserializer,
            budget: self.budget,
        });
        self.budget.leave();
        res.map_err(de::Error::custom)
    }

    fn visit_unit<E: de::Error>(self) -> Result<Self::Value, E> {
        self.visitor.visit_unit::<BudgetError>().map_err(de::Error::custom)
    }

    fn visit_newtype_struct<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        self.budget.enter().map_err(de::Error::custom)?;
        let res = self.visitor.visit_newtype_struct(GuardDeserializer {
            inner: deserializer,
            budget: self.budget,
        });
        self.budget.leave();
        res.map_err(de::Error::custom)
    }

    fn visit_seq<A: SeqAccess<'de>>(self, seq: A) -> Result<Self::Value, A::Error> {
        if self.charge_seq {
            self.budget.charge_seq(seq.size_hint()).map_err(de::Error::custom)?;
        }
        self.budget.enter().map_err(de::Error::custom)?;
        let res = self.visitor.visit_seq(GuardSeq {
            access: seq,
            budget: self.budget,
            count: 0,
            charge_elems: self.charge_seq,
        });
        self.budget.leave();
        res.map_err(de::Error::custom)
    }

    fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
        self.budget.charge_seq(map.size_hint()).map_err(de::Error::custom)?;
        self.budget.enter().map_err(de::Error::custom)?;
        let res = self.visitor.visit_map(GuardMap {
            access: map,
            budget: self.budget,
            count: 0,
        });
        self.budget.leave();
        res.map_err(de::Error::custom)
    }

    fn visit_enum<A: EnumAccess<'de>>(self, data: A) -> Result<Self::Value, A::Error> {
        self.budget.enter().map_err(de::Error::custom)?;
        let res = self.visitor.visit_enum(GuardEnum {
            access: data,
            budget: self.budget,
        });
        self.budget.leave();
        res.map_err(de::Error::custom)
    }
}

macro_rules! forward_de {
    ($($method:ident),* $(,)?) => {
        $(
            fn $method<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
                self.inner
                    .$method(GuardVisitor {
                        visitor,
                        budget: self.budget,
                        charge_seq: false,
                    })
                    .map_err(|_| BudgetError)
            }
        )*
    };
}

impl<'de, D: Deserializer<'de>> Deserializer<'de> for GuardDeserializer<'_, D> {
    type Error = BudgetError;

    fn is_human_readable(&self) -> bool {
        self.inner.is_human_readable()
    }

    forward_de!(
        deserialize_any,
        deserialize_bool,
        deserialize_i8,
        deserialize_i16,
        deserialize_i32,
        deserialize_i64,
        deserialize_i128,
        deserialize_u8,
        deserialize_u16,
        deserialize_u32,
        deserialize_u64,
        deserialize_u128,
        deserialize_f32,
        deserialize_f64,
        deserialize_char,
        deserialize_str,
        deserialize_string,
        deserialize_bytes,
        deserialize_byte_buf,
        deserialize_option,
        deserialize_unit,
        deserialize_identifier,
        deserialize_ignored_any,
    );

    fn deserialize_unit_struct<V: Visitor<'de>>(self, name: &'static str, visitor: V) -> Result<V::Value, Self::Error> {
        self.inner
            .deserialize_unit_struct(
                name,
                GuardVisitor {
                    visitor,
                    budget: self.budget,
                    charge_seq: false,
                },
            )
            .map_err(|_| BudgetError)
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.inner
            .deserialize_newtype_struct(
                name,
                GuardVisitor {
                    visitor,
                    budget: self.budget,
                    charge_seq: false,
                },
            )
            .map_err(|_| BudgetError)
    }

    fn deserialize_seq<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.inner
            .deserialize_seq(GuardVisitor {
                visitor,
                budget: self.budget,
                charge_seq: true,
            })
            .map_err(|_| BudgetError)
    }

    fn deserialize_tuple<V: Visitor<'de>>(self, len: usize, visitor: V) -> Result<V::Value, Self::Error> {
        self.inner
            .deserialize_tuple(
                len,
                GuardVisitor {
                    visitor,
                    budget: self.budget,
                    charge_seq: false,
                },
            )
            .map_err(|_| BudgetError)
    }

    fn deserialize_tuple_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        len: usize,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.inner
            .deserialize_tuple_struct(
                name,
                len,
                GuardVisitor {
                    visitor,
                    budget: self.budget,
                    charge_seq: false,
                },
            )
            .map_err(|_| BudgetError)
    }

    fn deserialize_map<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.inner
            .deserialize_map(GuardVisitor {
                visitor,
                budget: self.budget,
                charge_seq: true,
            })
            .map_err(|_| BudgetError)
    }

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.inner
            .deserialize_struct(
                name,
                fields,
                GuardVisitor {
                    visitor,
                    budget: self.budget,
                    charge_seq: false,
                },
            )
            .map_err(|_| BudgetError)
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        name: &'static str,
        variants: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.inner
            .deserialize_enum(
                name,
                variants,
                GuardVisitor {
                    visitor,
                    budget: self.budget,
                    charge_seq: false,
                },
            )
            .map_err(|_| BudgetError)
    }
}

/// Deserialize `T` from the start of `bytes` under `budget`, requiring the
/// consumed bytes to match `postcard`'s canonical serialization of `T`, and
/// returning the value and the unconsumed trailing bytes.
pub(crate) fn take_bounded<'de, T: Deserialize<'de> + Serialize>(
    bytes: &'de [u8],
    budget: DeserializeBudget,
) -> Result<(T, &'de [u8]), ProofError> {
    let mut de = PostcardDeserializer::from_bytes(bytes);
    let mut state = BudgetState::new(budget);
    let value = T::deserialize(GuardDeserializer {
        inner: &mut de,
        budget: &mut state,
    })
    .map_err(|_| ProofError::MalformedProof)?;
    let rest = de.finalize().map_err(|_| ProofError::MalformedProof)?;
    let consumed = bytes.len() - rest.len();
    // Reject non-canonical payload encodings (such as overlong varints) so
    // every decoded value has a unique canonical postcard serialization within
    // the consumed prefix; decode_zero_padded enforces trailing frame padding
    // separately.
    let mut canonical = alloc::vec![0u8; consumed];
    let encoded = postcard::to_slice(&value, &mut canonical).map_err(|_| ProofError::MalformedProof)?;
    if encoded != &bytes[..consumed] {
        return Err(ProofError::MalformedProof);
    }
    Ok((value, rest))
}

/// Deserialize `T` from `bytes` under `budget`, refusing any trailing bytes.
pub(crate) fn decode_exact<'de, T: Deserialize<'de> + Serialize>(
    bytes: &'de [u8],
    budget: DeserializeBudget,
) -> Result<T, ProofError> {
    let (value, rest) = take_bounded(bytes, budget)?;
    if !rest.is_empty() {
        return Err(ProofError::MalformedProof);
    }
    Ok(value)
}

/// Deserialize `T` from `bytes` under `budget`, allowing optional trailing
/// zero padding and refusing any non-zero trailing byte.
pub(crate) fn decode_zero_padded<'de, T: Deserialize<'de> + Serialize>(
    bytes: &'de [u8],
    budget: DeserializeBudget,
) -> Result<T, ProofError> {
    let (value, rest) = take_bounded(bytes, budget)?;
    if rest.iter().any(|&b| b != 0) {
        return Err(ProofError::MalformedProof);
    }
    Ok(value)
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use super::*;

    #[test]
    fn nested_empty_vec_flood_is_refused() {
        // 100,000 empty inner Vecs encoded as 100,000 zero bytes behind a
        // length varint: must be stopped well before allocating 2.4 MiB.
        let mut payload = Vec::new();
        // Postcard varint for 100_000 (0x186a0 -> 0xa0, 0x8d, 0x06)
        payload.extend_from_slice(&[0xa0, 0x8d, 0x06]);
        payload.resize(payload.len() + 100_000, 0u8);
        let res = decode_zero_padded::<Vec<Vec<u32>>>(&payload, STARK_PROOF_BUDGET);
        assert_eq!(res, Err(ProofError::MalformedProof));
    }

    #[test]
    fn sequence_over_max_len_is_refused_before_allocation() {
        let mut payload = Vec::new();
        // 20,000 > STARK_PROOF_BUDGET.max_seq_len (16,384)
        let n = 20_000usize;
        let encoded = postcard::to_allocvec(&vec![0u8; n]).unwrap();
        payload.extend_from_slice(&encoded);
        assert_eq!(
            decode_exact::<Vec<u8>>(&payload, STARK_PROOF_BUDGET),
            Err(ProofError::MalformedProof)
        );
    }

    #[test]
    fn trailing_bytes_rules() {
        let ok = postcard::to_allocvec(&vec![1u32, 2, 3]).unwrap();
        assert_eq!(decode_exact::<Vec<u32>>(&ok, STARK_PROOF_BUDGET), Ok(vec![1, 2, 3]));
        let mut padded = ok.clone();
        padded.extend_from_slice(&[0, 0, 0, 0]);
        assert_eq!(decode_exact::<Vec<u32>>(&padded, STARK_PROOF_BUDGET), Err(ProofError::MalformedProof));
        assert_eq!(decode_zero_padded::<Vec<u32>>(&padded, STARK_PROOF_BUDGET), Ok(vec![1, 2, 3]));
        padded.push(1);
        assert_eq!(
            decode_zero_padded::<Vec<u32>>(&padded, STARK_PROOF_BUDGET),
            Err(ProofError::MalformedProof)
        );
    }

    #[test]
    fn non_canonical_varints_are_refused() {
        // Canonical zero is [0x00]; overlong varint [0x80, 0x00] also decodes to 0 in postcard.
        assert_eq!(decode_exact::<u32>(&[0x00], STARK_PROOF_BUDGET), Ok(0));
        assert_eq!(decode_exact::<u32>(&[0x80, 0x00], STARK_PROOF_BUDGET), Err(ProofError::MalformedProof));
        assert_eq!(
            decode_zero_padded::<u32>(&[0x80, 0x00, 0x00], STARK_PROOF_BUDGET),
            Err(ProofError::MalformedProof)
        );

        // Overlong varint for 1u32 ([0x81, 0x00]) and 0u64 ([0x80, 0x80, 0x00]).
        assert_eq!(decode_exact::<u32>(&[0x81, 0x00], STARK_PROOF_BUDGET), Err(ProofError::MalformedProof));
        assert_eq!(
            decode_exact::<u64>(&[0x80, 0x80, 0x00], STARK_PROOF_BUDGET),
            Err(ProofError::MalformedProof)
        );

        // Overlong sequence length prefix: length 1 encoded as [0x81, 0x00] before element 5.
        assert_eq!(decode_exact::<Vec<u32>>(&[0x01, 0x05], STARK_PROOF_BUDGET), Ok(vec![5]));
        assert_eq!(
            decode_exact::<Vec<u32>>(&[0x81, 0x00, 0x05], STARK_PROOF_BUDGET),
            Err(ProofError::MalformedProof)
        );
        // Overlong element varint inside a sequence.
        assert_eq!(
            decode_exact::<Vec<u32>>(&[0x01, 0x85, 0x00], STARK_PROOF_BUDGET),
            Err(ProofError::MalformedProof)
        );
        // take_bounded rejects overlong varint even when trailing bytes exist, and accepts canonical.
        assert_eq!(
            take_bounded::<u32>(&[0x80, 0x00, 0xff], STARK_PROOF_BUDGET),
            Err(ProofError::MalformedProof)
        );
        assert_eq!(
            take_bounded::<u32>(&[0x05, 0xff], STARK_PROOF_BUDGET),
            Ok((5, &[0xff][..]))
        );
    }
}
