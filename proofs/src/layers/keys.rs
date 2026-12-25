//! Layer keys, proving and verifying each layer, and planning the layers of
//! a shape too large to build here.

use alloc::vec::Vec;

use p3_air::symbolic::SymbolicAirBuilder;
use p3_air::{Air, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_uni_stark::StarkGenericConfig;

use super::bundle::{
    BINDING_ELEMS, LAYER_PUBLICS, LayerChild, LayerKind, LayerTag, NativeDigest, UniChild, batch_circuit, digest_u32,
    key_words, layer_circuit, layer_publics, native_hash, native_running_digest, uni_key_digest,
};
use super::circuit::Circuit;
use super::pcs::DIGEST;
use super::tables::{self, CircuitKey, TABLES, TableAir};
use super::verifier::{
    LayerProof, LayerSpec, TableConstraints, UniProof, UniShape, cap_root, layer_shape_ok, log_quotient_chunks,
    table_constraints, uni_shape_ok,
};
use super::{F, LayerShape};
use crate::{ChainParams, ProofError, STATEMENT_VERSION_2};

/// What a bundle is bound to: the chain and the versions every layer's tag
/// names, and every layer's public values carry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binding {
    pub chain_id: [u8; 8],
    pub protocol_version: [u8; 2],
    pub statement_version: u8,
}

impl Binding {
    /// The binding of reveals of the version 2 coin reveal on a chain.
    pub fn of(params: &ChainParams) -> Self {
        Self {
            chain_id: params.chain_id,
            protocol_version: params.version,
            statement_version: STATEMENT_VERSION_2,
        }
    }

    /// The binding among a layer's public values: the chain identifier's
    /// bytes, the protocol version's, the statement version.
    pub(crate) fn elements(&self) -> [F; BINDING_ELEMS] {
        let mut out = [F::ZERO; BINDING_ELEMS];
        for (o, &b) in out.iter_mut().zip(self.chain_id.iter().chain(&self.protocol_version)) {
            *o = F::from_u8(b);
        }
        out[BINDING_ELEMS - 1] = F::from_u8(self.statement_version);
        out
    }

    /// The binding a tag names.
    pub(crate) fn of_tag(tag: &LayerTag) -> Self {
        Self {
            chain_id: tag.chain_id,
            protocol_version: tag.protocol_version,
            statement_version: tag.statement_version,
        }
    }
}

/// What a layer proof claims about the reveals under it, in order: the
/// running digest before them, the running digest after them, and their
/// count. A node computes it from the block's ordered reveals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Claim {
    pub start: [u32; DIGEST],
    pub end: [u32; DIGEST],
    pub count: u32,
}

impl Claim {
    /// The claim of reveals with public values `contents`, in order, from the
    /// running digest `start`.
    pub fn of(start: &[u32; DIGEST], contents: &[Vec<F>]) -> Self {
        let s = native_of(start);
        Self {
            start: *start,
            end: digest_u32(&native_running_digest(&s, contents)),
            count: u32::try_from(contents.len()).expect("fewer than 2^32 reveals"),
        }
    }

    /// The claim of consecutive layers' claims: from the first one's start
    /// to the last one's end. `None` for no claims or a total count above `u32::MAX`.
    pub fn joined(parts: &[Claim]) -> Option<Self> {
        Some(Self {
            start: parts.first()?.start,
            end: parts.last()?.end,
            count: parts.iter().try_fold(0u32, |sum, p| sum.checked_add(p.count))?,
        })
    }

    fn publics(&self, binding: &Binding) -> [F; LAYER_PUBLICS] {
        layer_publics(
            &binding.elements(),
            &native_of(&self.start),
            &native_of(&self.end),
            self.count as usize,
        )
    }
}

pub(crate) fn native_of(d: &[u32; DIGEST]) -> NativeDigest {
    core::array::from_fn(|i| F::from_u32(d[i]))
}

/// The verifier key of a layer: its circuit's tables (the preprocessed
/// commitment of the batch STARK), its shape and what its children are.
pub struct LayerKey {
    pub(crate) kind: LayerKind,
    pub(crate) shape: LayerShape,
    pub(crate) capacity: usize,
    pub(crate) child_key: NativeDigest,
    pub(crate) circuit: CircuitKey,
    /// A batch's children: their shape and log trace height.
    pub(crate) leaf: Option<(LayerShape, usize)>,
    /// Log of the tallest table the key allows; below the field's own limit
    /// only for tests that pack tables into several lanes.
    pub(crate) max_log: usize,
}

impl LayerKey {
    pub fn kind(&self) -> LayerKind {
        self.kind
    }

    pub fn shape(&self) -> LayerShape {
        self.shape
    }

    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// The digest of the children's verifier key this layer fixes.
    pub fn child_key(&self) -> [u32; DIGEST] {
        digest_u32(&self.child_key)
    }

    /// Drop what only this layer's own prover uses: each table's
    /// preprocessed columns and their coefficients. The key still verifies
    /// proofs of its layer and still keys and proves the layer above it, which
    /// reads only its tables' shapes, lookups and commitment, so a root is
    /// proven without the batch prover's data beside it; it proves nothing
    /// itself any more.
    pub fn release_prover_data(&mut self) {
        self.circuit.release();
    }

    /// The height of each of the layer's five tables (wires, arithmetic,
    /// permutation, bits, packing).
    pub fn table_heights(&self) -> Vec<usize> {
        self.circuit.airs.iter().map(TableAir::height).collect()
    }

    /// The lanes of each of the layer's five tables.
    pub fn table_lanes(&self) -> Vec<usize> {
        self.circuit.airs.iter().map(TableAir::lanes).collect()
    }

    /// The preprocessed commitment of the layer's tables.
    pub(crate) fn commitment(&self) -> NativeDigest {
        let root = self
            .circuit
            .common()
            .preprocessed
            .as_ref()
            .map(|p| cap_root(&p.commitment))
            .unwrap_or_default();
        core::array::from_fn(|i| root.get(i).copied().unwrap_or(F::ZERO))
    }

    /// The digest of this key, which the layer above fixes: its kind, shape,
    /// public value count, tables, preprocessed commitment and children's key.
    pub fn digest(&self) -> [u32; DIGEST] {
        digest_u32(&self.native_digest())
    }

    pub(crate) fn native_digest(&self) -> NativeDigest {
        let tables: Vec<(usize, usize)> = self.circuit.airs.iter().map(|a| (a.lanes(), a.height())).collect();
        native_hash(&key_words(
            self.kind,
            self.shape,
            LAYER_PUBLICS,
            &tables,
            &self.commitment(),
            &self.child_key,
        ))
    }

    /// The tag of a proof of this layer at position `index` under `binding`.
    pub fn tag(&self, binding: &Binding, index: u32) -> LayerTag {
        LayerTag {
            kind: self.kind,
            index,
            protocol_version: binding.protocol_version,
            statement_version: binding.statement_version,
            chain_id: binding.chain_id,
            child_key: digest_u32(&self.child_key),
        }
    }

    /// What a parent circuit fixes about this layer.
    pub(crate) fn spec(&self) -> LayerSpec {
        LayerSpec {
            kind: self.kind,
            shape: self.shape,
            airs: self.circuit.airs.clone(),
            lookups: self.circuit.common().lookups.clone(),
            commitment: self.commitment(),
            child_key: self.child_key,
            key_digest: self.native_digest(),
        }
    }
}

/// The shape a batch fixes for its children.
fn uni_shape(child: LayerShape, log_height: usize) -> UniShape {
    UniShape {
        fri: child.fri(),
        log_height,
    }
}

/// The layers run no grinding of their own before the lookup challenges or
/// the out-of-domain point, which the in-circuit verifier relies on.
pub(crate) fn check_config(shape: LayerShape) -> Result<(), ProofError> {
    let config = crate::scale::layer_config([0; 32], &shape.fri(), crate::scale::tagged_challenger(&[]))?;
    if config.lookup_proof_of_work_bits() != 0 || config.ood_proof_of_work_bits() != 0 {
        return Err(ProofError::Proving);
    }
    Ok(())
}

/// What a key is built for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum KeyUse {
    /// Proving and verifying: the key keeps its tables' preprocessed columns
    /// and their coefficients ([`tables::setup`]).
    Prove,
    /// Verifying, and keying the layer above, alone: the key is released as
    /// it is made ([`tables::verifier_setup`]), with the same commitment.
    Verify,
}

/// The key of the blank circuit `c` at `shape`, its tables no taller than
/// `2^max_log` (with the ML-DSA tables after the five when `ml`), built for
/// `key_use`. The circuit's wire values are dropped before its columns are
/// written, and the circuit once they are ([`KeyMemory`]).
pub(crate) fn circuit_key(
    mut c: Circuit,
    shape: LayerShape,
    max_log: usize,
    ml: bool,
    key_use: KeyUse,
) -> Result<CircuitKey, ProofError> {
    let fri = shape.fri();
    c.drop_values();
    let airs = if ml {
        tables::table_airs_with_ml(&c, &fri, max_log)?
    } else {
        tables::table_airs_within(&c, &fri, max_log)?
    };
    drop(c);
    match key_use {
        KeyUse::Prove => tables::setup(airs, &fri),
        KeyUse::Verify => tables::verifier_setup(airs, &fri),
    }
}

/// The key of a batch of `capacity` children of `air`, each proven at
/// `child` over `2^child_log_height` rows, the batch proven at `shape`,
/// built for `key_use`.
pub(crate) fn batch_key_of<A>(
    air: &A,
    binding_slots: &[usize; BINDING_ELEMS],
    child: LayerShape,
    child_log_height: usize,
    capacity: usize,
    shape: LayerShape,
    key_use: KeyUse,
) -> Result<LayerKey, ProofError>
where
    A: BaseAir<F> + Air<SymbolicAirBuilder<F>>,
{
    if capacity == 0 || binding_slots.iter().any(|&s| s >= air.num_public_values()) {
        return Err(ProofError::Proving);
    }
    check_config(shape)?;
    let ushape = uni_shape(child, child_log_height);
    let child_key = uni_key_digest(air, &ushape);
    let mut c = Circuit::new();
    let zeros = [F::ZERO; LAYER_PUBLICS];
    batch_circuit(&mut c, air, &ushape, binding_slots, &child_key, capacity, &zeros, None);
    let max_log = tables::max_log_height(&shape.fri());
    let circuit = circuit_key(c, shape, max_log, false, key_use)?;
    Ok(LayerKey {
        kind: LayerKind::Batch,
        shape,
        capacity,
        child_key,
        circuit,
        leaf: Some((child, child_log_height)),
        max_log,
    })
}

/// The public values of a batch under `binding` whose children have
/// `contents`, in order, from `start`.
pub(crate) fn batch_publics(binding: &Binding, start: &NativeDigest, contents: &[Vec<F>]) -> Vec<F> {
    let end = native_running_digest(start, contents);
    layer_publics(&binding.elements(), start, &end, contents.len()).to_vec()
}

/// Prove a batch of uni-STARK children under `tag`. Refuses a child of
/// another shape, and, unless `unchecked`, a circuit some child breaks
/// (a child of another chain or version among them); `unchecked` proves it
/// anyway, for tests that the proof is then refused.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_batch_of<A>(
    key: &LayerKey,
    air: &A,
    binding_slots: &[usize; BINDING_ELEMS],
    tag: &LayerTag,
    start: &NativeDigest,
    children: &[(Vec<u8>, Vec<F>)],
    zk_seed: [u8; 32],
    unchecked: bool,
) -> Result<Vec<u8>, ProofError>
where
    A: BaseAir<F> + Air<SymbolicAirBuilder<F>>,
{
    let Some((child, child_log_height)) = key.leaf else {
        return Err(ProofError::Proving);
    };
    if children.is_empty() || children.len() > key.capacity || key.kind != LayerKind::Batch {
        return Err(ProofError::Proving);
    }
    let ushape = uni_shape(child, child_log_height);
    let num_chunks = 1usize << (log_quotient_chunks(air, child_log_height) + 1);
    let mut proofs: Vec<UniProof> = Vec::with_capacity(children.len());
    for (bytes, publics) in children {
        if publics.len() != air.num_public_values() {
            return Err(ProofError::MalformedProof);
        }
        let proof: UniProof = crate::bounded::decode_exact(bytes, crate::bounded::STARK_PROOF_BUDGET)?;
        if !uni_shape_ok(air, &ushape, &proof, num_chunks) {
            return Err(ProofError::MalformedProof);
        }
        proofs.push(proof);
    }
    let kids: Vec<UniChild<'_>> = proofs
        .iter()
        .zip(children)
        .map(|(proof, (_, publics))| UniChild { proof, publics })
        .collect();
    let contents: Vec<Vec<F>> = children.iter().map(|(_, p)| p.clone()).collect();
    let publics = batch_publics(&Binding::of_tag(tag), start, &contents);
    let publics: [F; LAYER_PUBLICS] = core::array::from_fn(|i| publics[i]);
    let mut c = Circuit::new();
    batch_circuit(
        &mut c,
        air,
        &ushape,
        binding_slots,
        &key.child_key,
        key.capacity,
        &publics,
        Some(&kids),
    );
    finish(key, &c, tag, zk_seed, unchecked)
}

/// The key of a layer of `kind` (a root over batches, or a shrink over one
/// root) with `capacity` children of `child`'s key, proven at `shape`, its
/// tables no taller than `2^max_log` (the field's limit, or less), built for
/// `key_use`.
pub(crate) fn layer_key_of(
    child: &LayerKey,
    kind: LayerKind,
    capacity: usize,
    shape: LayerShape,
    max_log: usize,
    key_use: KeyUse,
) -> Result<LayerKey, ProofError> {
    let fits = match kind {
        LayerKind::Root => child.kind == LayerKind::Batch && capacity > 0,
        LayerKind::Shrink => child.kind == LayerKind::Root && capacity == 1,
        // A batch of chunk proofs; a batch of uni-STARK children has its own
        // key ([`batch_key_of`]).
        LayerKind::Batch => child.kind == LayerKind::Chunk && capacity > 0,
        LayerKind::Chunk => false,
    };
    if !fits {
        return Err(ProofError::Proving);
    }
    check_config(shape)?;
    let spec = child.spec();
    let cons = table_constraints(&spec);
    let mut c = Circuit::new();
    layer_circuit(&mut c, &spec, &cons, capacity, &[F::ZERO; LAYER_PUBLICS], None);
    let max_log = max_log.min(tables::max_log_height(&shape.fri()));
    let circuit = circuit_key(c, shape, max_log, false, key_use)?;
    Ok(LayerKey {
        kind,
        shape,
        capacity,
        child_key: spec.key_digest,
        circuit,
        leaf: None,
        max_log,
    })
}

/// Prove a root or a shrink over `children`, each a proof of `child`'s key
/// with its claim, in order, under `tag`. The layer claims from the first
/// child's start to the last one's end. Refuses a child of another shape,
/// and, unless `unchecked`, a circuit some child breaks (one that does not
/// verify, or does not start where the one before it ended).
pub(crate) fn prove_layer_of(
    key: &LayerKey,
    child: &LayerKey,
    tag: &LayerTag,
    children: &[(Vec<u8>, Claim)],
    zk_seed: [u8; 32],
    unchecked: bool,
) -> Result<Vec<u8>, ProofError> {
    let layer_children = match key.kind {
        LayerKind::Batch => child.kind == LayerKind::Chunk,
        LayerKind::Root | LayerKind::Shrink => true,
        LayerKind::Chunk => false,
    };
    if !layer_children
        || key.child_key != child.native_digest()
        || children.is_empty()
        || children.len() > key.capacity
    {
        return Err(ProofError::Proving);
    }
    let spec = child.spec();
    let cons = table_constraints(&spec);
    let mut proofs: Vec<LayerProof> = Vec::with_capacity(children.len());
    for (bytes, _) in children {
        let proof: LayerProof = crate::bounded::decode_exact(bytes, crate::bounded::LAYER_PROOF_BUDGET)?;
        if !layer_shape_ok(&spec, &cons, &proof) {
            return Err(ProofError::MalformedProof);
        }
        proofs.push(proof);
    }
    let binding = Binding::of_tag(tag);
    let child_publics: Vec<[F; LAYER_PUBLICS]> = children.iter().map(|(_, claim)| claim.publics(&binding)).collect();
    let claims: Vec<Claim> = children.iter().map(|(_, claim)| *claim).collect();
    let claim = Claim::joined(&claims).ok_or(ProofError::Proving)?;
    let kids: Vec<LayerChild<'_>> = proofs
        .iter()
        .zip(&child_publics)
        .enumerate()
        .map(|(i, (proof, publics))| LayerChild {
            proof,
            index: i as u32,
            publics,
        })
        .collect();
    let mut c = Circuit::new();
    layer_circuit(&mut c, &spec, &cons, key.capacity, &claim.publics(&binding), Some(&kids));
    finish(key, &c, tag, zk_seed, unchecked)
}

/// The public values of a layer under `binding` claiming `claim`.
pub(crate) fn claim_publics(binding: &Binding, claim: &Claim) -> Vec<F> {
    claim.publics(binding).to_vec()
}

/// Check the circuit holds (unless `unchecked`), then prove its tables
/// under `tag`.
pub(crate) fn finish(
    key: &LayerKey,
    c: &Circuit,
    tag: &LayerTag,
    zk_seed: [u8; 32],
    unchecked: bool,
) -> Result<Vec<u8>, ProofError> {
    if c.failure().is_some() && !unchecked {
        return Err(ProofError::Rejected);
    }
    // The circuit's own tables, dropped before proving: the key holds them.
    let same = {
        let airs = tables::table_airs_within(c, &key.shape.fri(), key.max_log)?;
        airs.len() == key.circuit.airs.len()
            && airs
                .iter()
                .zip(&key.circuit.airs)
                .all(|(a, b)| a.height() == b.height() && a.lanes() == b.lanes())
    };
    if !same {
        return Err(ProofError::Proving);
    }
    let proof = tables::prove(&key.circuit, c, &key.shape.fri(), &tag.elements(), zk_seed)?;
    postcard::to_allocvec(&proof).map_err(|_| ProofError::Proving)
}

/// Verify a layer proof against its key, tag and public values.
pub(crate) fn verify_layer(key: &LayerKey, tag: &LayerTag, publics: &[F], proof: &[u8]) -> Result<(), ProofError> {
    let proof: LayerProof = crate::bounded::decode_exact(proof, crate::bounded::LAYER_PROOF_BUDGET)?;
    tables::verify(
        &key.circuit.airs,
        key.circuit.common(),
        &proof,
        publics,
        &key.shape.fri(),
        &tag.elements(),
    )
}

/// A layer known by its tables' entries alone, at `shape`: its lanes and
/// heights as a key would plan them, the lookups the library derives for
/// them, and no commitment. Enough to build the circuit of the layer above
/// it, row for row, without proving anything.
pub(crate) fn shape_spec(
    kind: LayerKind,
    shape: LayerShape,
    rows: [usize; 5],
    num_publics: usize,
) -> Result<LayerSpec, ProofError> {
    shape_spec_within(kind, shape, rows, num_publics, tables::max_log_height(&shape.fri()))
}

/// [`shape_spec`] with every table no taller than `2^max_log`.
pub(crate) fn shape_spec_within(
    kind: LayerKind,
    shape: LayerShape,
    rows: [usize; 5],
    num_publics: usize,
    max_log: usize,
) -> Result<LayerSpec, ProofError> {
    let fri = shape.fri();
    let plans = tables::plan(rows, &fri, max_log.min(tables::max_log_height(&fri)))?;
    let airs: Vec<TableAir> = TABLES
        .into_iter()
        .zip(plans)
        .map(|(t, (lanes, height))| TableAir::shape(t, num_publics, lanes, height))
        .collect();
    let lookups = tables::lookups_for(&airs, &fri)?;
    let zero = [F::ZERO; DIGEST];
    let tables: Vec<(usize, usize)> = plans.to_vec();
    let key_digest = native_hash(&key_words(kind, shape, num_publics, &tables, &zero, &zero));
    Ok(LayerSpec {
        kind,
        shape,
        airs,
        lookups,
        commitment: zero,
        child_key: zero,
        key_digest,
    })
}

/// The entries of each table of a batch circuit of `capacity` children.
pub(crate) fn batch_rows<A>(
    air: &A,
    binding_slots: &[usize; BINDING_ELEMS],
    child: LayerShape,
    child_log_height: usize,
    capacity: usize,
) -> [usize; 5]
where
    A: BaseAir<F> + Air<SymbolicAirBuilder<F>>,
{
    let ushape = uni_shape(child, child_log_height);
    let mut c = Circuit::new();
    let zeros = [F::ZERO; LAYER_PUBLICS];
    batch_circuit(&mut c, air, &ushape, binding_slots, &[F::ZERO; DIGEST], capacity, &zeros, None);
    tables::table_rows(&c)
}

/// The entries of each table of a layer circuit of `capacity` children of
/// `child`.
pub(crate) fn layer_rows(child: &LayerSpec, cons: &[TableConstraints], capacity: usize) -> [usize; 5] {
    let mut c = Circuit::new();
    layer_circuit(&mut c, child, cons, capacity, &[F::ZERO; LAYER_PUBLICS], None);
    tables::table_rows(&c)
}

/// The entries of each table at `capacity` slots, from circuits of one, two
/// and three slots: every slot past the first adds the same rows, and at
/// most one new constant (its index), counted for each slot.
pub(crate) fn extrapolate(mut rows: impl FnMut(usize) -> [usize; 5], capacity: usize) -> [usize; 5] {
    if capacity <= 3 {
        return rows(capacity);
    }
    let (r1, r2, r3) = (rows(1), rows(2), rows(3));
    core::array::from_fn(|t| {
        let step = (r2[t] - r1[t]).max(r3[t] - r2[t]);
        let margin = if t == 0 { capacity } else { 0 };
        r1[t] + (capacity - 1) * step + margin
    })
}

/// An upper bound on the bytes of a layer proof with these tables, lookups
/// and constraints at `shape`, as the library serializes it: every opened
/// value, every hiding opening, every input row with its salt, every
/// Merkle sibling a pruned multiproof can hold (at most one a node pair
/// level by level, and at most one a query), every folding step, every
/// commitment, and every length as the varint postcard writes for it.
pub(crate) fn proof_bytes_bound(
    airs: &[TableAir],
    lookups: &[p3_lookup::Lookups<F>],
    cons: &[TableConstraints],
    shape: LayerShape,
) -> usize {
    const FE: usize = 4;
    const EF: usize = 32;
    const DIG: usize = 4 * DIGEST;
    // A length (or a degree) as a varint: seven bits a byte.
    let len = |n: usize| -> usize { (usize::BITS as usize - n.leading_zeros() as usize).div_ceil(7).max(1) };
    let cap = len(1) + DIG;
    let salt = crate::scale::SCALE_SALT_ELEMS;
    let hiding = crate::scale::SCALE_RANDOM_CODEWORDS;
    let q = shape.num_queries;
    let siblings = |depth: usize| -> usize { (0..depth).map(|k| q.min(1usize << k.min(40))).sum() };

    struct Mat {
        log_lde: usize,
        width: usize,
        points: usize,
        hiding: usize,
    }
    let n = airs.len();
    let log_ext: Vec<usize> = airs.iter().map(|a| a.height().trailing_zeros() as usize + 1).collect();
    let aux: Vec<usize> = lookups.iter().map(|l| if l.is_empty() { 0 } else { (l.len() + 1) * 8 }).collect();
    let chunks: Vec<usize> = cons.iter().map(|c| 1usize << (c.log_chunks + 1)).collect();
    let mat = |i: usize, width: usize, points: usize, hiding: usize| Mat {
        log_lde: log_ext[i] + shape.log_blowup,
        width,
        points,
        hiding,
    };
    let rounds: Vec<Vec<Mat>> = alloc::vec![
        (0..n).map(|i| mat(i, 8, 1, hiding)).collect(),
        (0..n)
            .map(|i| mat(i, BaseAir::<F>::width(&airs[i]), 1 + usize::from(airs[i].reads_next()), hiding))
            .collect(),
        (0..n)
            .flat_map(|i| (0..chunks[i]).map(move |_| i))
            .map(|i| mat(i, 8, 1, hiding))
            .collect(),
        (0..n).map(|i| mat(i, BaseAir::<F>::preprocessed_width(&airs[i]), 1, 0)).collect(),
        (0..n).filter(|&i| aux[i] > 0).map(|i| mat(i, aux[i], 2, hiding)).collect(),
    ];

    let mut bytes = 0;
    // Commitments: main, permutation, quotient, randomization.
    bytes += 4 * cap + 2;
    // Opened values at zeta (and zeta next for the permutation trace).
    bytes += len(n);
    for i in 0..n {
        let w = BaseAir::<F>::width(&airs[i]);
        let pw = BaseAir::<F>::preprocessed_width(&airs[i]);
        bytes += len(w) + w * EF + 1;
        if airs[i].reads_next() {
            bytes += len(w) + w * EF;
        }
        bytes += 1 + len(pw) + pw * EF + 1;
        bytes += len(chunks[i]) + chunks[i] * (len(8) + 8 * EF);
        bytes += 1 + len(8) + 8 * EF;
        bytes += 2 * (len(aux[i]) + aux[i] * EF);
    }
    // The hiding openings: per round, matrix and point.
    bytes += len(rounds.len());
    for round in &rounds {
        bytes += len(round.len());
        for m in round {
            bytes += len(m.points) + m.points * (len(m.hiding) + m.hiding * EF);
        }
    }
    // FRI: the input openings of every round, with salts and paths.
    let log_max = rounds.iter().flatten().map(|m| m.log_lde).max().unwrap_or(0);
    let num_folds = log_max.saturating_sub(shape.log_blowup);
    bytes += FE + len(num_folds) + num_folds * cap + len(num_folds) + num_folds * FE;
    bytes += len(rounds.len());
    for round in &rounds {
        let depth = round.iter().map(|m| m.log_lde).max().unwrap_or(0);
        let rows: usize = round.iter().map(|m| len(m.width + m.hiding) + (m.width + m.hiding) * FE).sum();
        bytes += len(q) + q * (len(round.len()) + rows);
        bytes += len(q) + q * (len(round.len()) + round.len() * (len(salt) + salt * FE));
        bytes += len(siblings(depth)) + siblings(depth) * DIG;
    }
    // FRI: the folding steps, each a sibling a query, its salt and paths.
    bytes += len(num_folds);
    for r in 0..num_folds {
        let depth = log_max - r - 1;
        bytes += len(q) + q * (len(1) + EF);
        bytes += len(q) + q * (len(1) + len(salt) + salt * FE);
        bytes += len(siblings(depth)) + siblings(depth) * DIG;
    }
    // The final polynomial and the query grinding witness.
    bytes += len(1) + EF + FE;
    // Lookup terminals, degree bits, the two grinding witnesses.
    bytes += len(n) + n * (1 + EF) + len(n) + log_ext.iter().map(|&d| len(d)).sum::<usize>() + 1 + FE + FE;
    bytes
}

/// The height limit, from the field's own down to six levels below it, whose
/// lane plan gives a layer of `kind` with these entries at `shape` the
/// smallest proof bound: packing a tall table into lanes widens its rows
/// but shortens every Merkle path and the folding, which a shrink proof,
/// the one a block carries, is mostly made of. Ties keep the taller limit.
pub(crate) fn smallest_proof_limit(
    kind: LayerKind,
    shape: LayerShape,
    rows: [usize; 5],
    num_publics: usize,
) -> Result<(usize, usize), ProofError> {
    let top = tables::max_log_height(&shape.fri());
    let mut best: Option<(usize, usize)> = None;
    for max_log in (top.saturating_sub(6)..=top).rev() {
        let Ok(spec) = shape_spec_within(kind, shape, rows, num_publics, max_log) else {
            continue;
        };
        let cons = table_constraints(&spec);
        let bound = proof_bytes_bound(&spec.airs, &spec.lookups, &cons, shape);
        if best.is_none_or(|(_, b)| bound < b) {
            best = Some((max_log, bound));
        }
    }
    best.ok_or(ProofError::Proving)
}

/// What a layer's streamed prover (`super::stream`) holds, in bytes, by
/// part, modeled from its tables: the circuit, the key, the coefficients of
/// every committed matrix, and the peak of each proving phase above them.
/// The child key a root or shrink is proven with counts nothing: its prover
/// data is released first ([`LayerKey::release_prover_data`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProverMemory {
    /// The circuit: a 32-byte value a wire, a 16-byte arithmetic row, a
    /// permutation row's 24 inputs, outputs and values, a bits row, a
    /// packing row.
    pub circuit: usize,
    /// The key: each table's preprocessed columns over its rows, and their
    /// coefficients over the zero-knowledge doubled domain.
    pub key: usize,
    /// The coefficients of the main, permutation, quotient and randomization
    /// matrices over the doubled domain (hiding columns included), held from
    /// their commitment to the last opening, the one block of any
    /// commitment small enough to keep it (`super::stream::KEEP_BYTES`),
    /// and each commitment's Merkle levels above its pieces
    /// (`super::stream::piece_bytes`).
    pub committed: usize,
    /// The main traces, the permutation traces and the largest table's
    /// randomized copy while they are built, above the coefficients held then.
    pub traces_phase: usize,
    /// The largest table's quotient: its evaluations on one coset of the
    /// trace's size, its values over the quotient domain and the masked
    /// chunks, above the coefficients held then.
    pub quotient_phase: usize,
    /// The batched openings, one extension value a row of each height, and
    /// the folding layers of the opening argument with their salts and
    /// Merkle trees.
    pub opening_phase: usize,
    /// The largest block of extended rows evaluated at once, with its salts,
    /// its Merkle subtree and one matrix's rows unsalted beside them: what a
    /// commitment or an opening recomputes.
    pub block: usize,
    /// The peak: the circuit, the key, the largest block, and the largest
    /// phase with what it holds.
    pub peak: usize,
}

/// [`ProverMemory`] of a layer with these tables, lookups and constraints at
/// `shape`, its circuit filling `entries` (wires, arithmetic rows,
/// permutation rows, bits rows, packing rows). Nothing is ever held over an
/// extended domain whole: each commitment, the batched openings and the
/// query openings evaluate the extension one block at a time
/// ([`super::stream::block_count`]).
pub(crate) fn prover_memory(
    airs: &[TableAir],
    lookups: &[p3_lookup::Lookups<F>],
    cons: &[TableConstraints],
    shape: LayerShape,
    entries: [usize; 5],
) -> ProverMemory {
    use super::stream;
    const FE: usize = 4;
    const EFB: usize = 32;
    let r = crate::scale::SCALE_RANDOM_CODEWORDS;
    let circuit = circuit_bytes(entries);

    struct T {
        h: usize,
        log_lde: usize,
        w: usize,
        pw: usize,
        aux: usize,
        chunks: usize,
    }
    let tabs: Vec<T> = airs
        .iter()
        .zip(lookups)
        .zip(cons)
        .map(|((air, l), c)| T {
            h: air.height(),
            log_lde: air.height().trailing_zeros() as usize + 1 + shape.log_blowup,
            w: BaseAir::<F>::width(air),
            pw: BaseAir::<F>::preprocessed_width(air),
            aux: if l.is_empty() { 0 } else { (l.len() + 1) * 8 },
            chunks: 1usize << (c.log_chunks + 1),
        })
        .collect();
    // The matrices of each commitment: log extended height, width.
    let prep: Vec<(usize, usize)> = tabs.iter().filter(|t| t.pw > 0).map(|t| (t.log_lde, t.pw)).collect();
    let main: Vec<(usize, usize)> = tabs.iter().map(|t| (t.log_lde, t.w + r)).collect();
    let aux: Vec<(usize, usize)> = tabs.iter().filter(|t| t.aux > 0).map(|t| (t.log_lde, t.aux + r)).collect();
    let quotient: Vec<(usize, usize)> =
        tabs.iter().flat_map(|t| (0..t.chunks).map(move |_| (t.log_lde, 8 + r))).collect();
    let random: Vec<(usize, usize)> = tabs.iter().map(|t| (t.log_lde, r + 8)).collect();
    // Coefficients over the doubled domain: 2^(log_lde - log_blowup) rows.
    let coeffs = |mats: &[(usize, usize)]| -> usize {
        mats.iter().map(|&(l, w)| (1usize << (l - shape.log_blowup)) * w * FE).sum()
    };
    // A commitment small enough to keep its one block keeps it to the end,
    // and every commitment keeps the Merkle levels above its pieces.
    let held = |mats: &[(usize, usize)]| {
        coeffs(mats)
            + if mats.is_empty() {
                0
            } else {
                stream::kept_bytes(mats, stream::BLOCK_BYTES) + stream::piece_bytes(mats, stream::BLOCK_BYTES)
            }
    };
    let key = tabs.iter().map(|t| t.h * t.pw * FE).sum::<usize>() + held(&prep);
    let (c_main, c_aux, c_quot, c_rand) = (held(&main), held(&aux), held(&quotient), held(&random));
    let committed = c_main + c_aux + c_quot + c_rand;

    // The main traces until the permutation traces are built, and the
    // largest table's transient copies then.
    let traces = tabs.iter().map(|t| t.h * t.w * FE).sum::<usize>();
    let build = tabs
        .iter()
        .map(|t| {
            let m = 2 * t.h;
            let main_copy = m * (t.w + r) * FE;
            let aux_copy = t.h * t.aux * FE + m * (t.aux + r) * FE + t.h * t.pw * FE;
            main_copy.max(aux_copy)
        })
        .max()
        .unwrap_or(0);
    let traces_phase = traces + c_main + c_aux + build;

    // The quotient, one table at a time: evaluations on one coset of the
    // trace's size, its values over the quotient domain (one extension value
    // a point, split into chunks, masked with hiding columns), and the masks
    // of the chunk being extended and of the last chunk.
    let quotient_transient = tabs
        .iter()
        .map(|t| {
            let q = t.chunks * t.h;
            t.h * (t.w + t.pw + t.aux) * FE + q * (EFB + EFB + 2 * (8 + r) * FE) + 2 * t.h * (8 + r) * FE
        })
        .max()
        .unwrap_or(0);
    let quotient_phase = c_main + c_aux + c_quot + quotient_transient;

    // The batched openings, one extension value a row for each height, then
    // the folding layers: each row of two extension values, its salt and its
    // two digests, halving round by round.
    let mut heights: Vec<usize> = tabs.iter().map(|t| t.log_lde).collect();
    heights.sort_unstable();
    heights.dedup();
    let reduced: usize = heights.iter().map(|&l| (1usize << l) * EFB).sum();
    let log_max = heights.last().copied().unwrap_or(0);
    let fold_row = 2 * EFB + crate::scale::SCALE_SALT_ELEMS * FE + 2 * 4 * DIGEST;
    let layers: usize =
        (1..=log_max.saturating_sub(shape.log_blowup)).map(|k| (1usize << (log_max - k)) * fold_row).sum();
    let opening_phase = committed + reduced + layers;

    let block = [&prep, &main, &aux, &quotient, &random]
        .iter()
        .filter(|mats| !mats.is_empty())
        .map(|mats| stream::block_peak(mats, stream::block_count(mats, stream::BLOCK_BYTES)))
        .max()
        .unwrap_or(0);
    let peak = circuit + key + block + traces_phase.max(quotient_phase).max(opening_phase);
    ProverMemory {
        circuit,
        key,
        committed,
        traces_phase,
        quotient_phase,
        opening_phase,
        block,
        peak,
    }
}

/// The bytes of a circuit filling `entries` (wires, arithmetic rows,
/// permutation rows, bits rows, packing rows), modeled as
/// [`ProverMemory::circuit`] counts them.
pub(crate) fn circuit_bytes(entries: [usize; 5]) -> usize {
    entries[0] * 32 + entries[1] * 16 + entries[2] * (24 * 4 * 3 + 32) + entries[3] * 132 + entries[4] * 36
}

/// The bytes of a blank circuit's rows filling `entries` (wires, arithmetic
/// rows, permutation rows, bits rows, packing rows), each row as the circuit
/// holds it, without the wires' values.
pub(crate) fn circuit_rows_bytes(entries: [usize; 5]) -> usize {
    use super::circuit::{ArithRow, BitsRow, PackRow, PermRow};
    use core::mem::size_of;
    entries[1] * size_of::<ArithRow>()
        + entries[2] * size_of::<PermRow>()
        + entries[3] * size_of::<BitsRow>()
        + entries[4] * size_of::<PackRow>()
}

/// What building a layer's key for verifying holds (`KeyUse::Verify`),
/// in bytes, by part, modeled from its tables. Nothing is proven: the blank
/// circuit is built, its wire values are dropped, its preprocessed columns
/// are written from its rows and the circuit is dropped; then each table's
/// columns become their coefficients in place, and the commitment is made
/// one block of their extension at a time (`super::stream::KEY_BLOCK_BYTES`),
/// nothing of a block kept once it is hashed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyMemory {
    /// The blank circuit as it is built: its rows and one extension value a
    /// wire (for a chunk, its ML-DSA rows at one main-trace row an entry
    /// beside them).
    pub circuit: usize,
    /// The blank circuit's rows alone, its wire values dropped: what is held
    /// while the columns are written.
    pub rows: usize,
    /// Each table's preprocessed columns over its rows, and then, in their
    /// place, their coefficients.
    pub columns: usize,
    /// The largest block of the extension evaluated at once, its rows
    /// before and after they are salted, and its Merkle subtree
    /// (`super::stream::key_block_peak`).
    pub block: usize,
    /// The largest of the circuit, its rows with the columns, and the
    /// columns with a block.
    pub peak: usize,
}

/// [`KeyMemory`] of a key with these tables at `shape`, its blank circuit
/// filling `entries`, with `extra` bytes of rows beside them (a chunk's
/// ML-DSA rows).
pub(crate) fn key_memory(airs: &[TableAir], shape: LayerShape, entries: [usize; 5], extra: usize) -> KeyMemory {
    use super::stream;
    const FE: usize = 4;
    let prep: Vec<(usize, usize)> = airs
        .iter()
        .map(|a| (a.height(), BaseAir::<F>::preprocessed_width(a)))
        .filter(|&(_, w)| w > 0)
        .collect();
    let columns = prep.iter().map(|&(h, w)| h * w * FE).sum::<usize>();
    let mats: Vec<(usize, usize)> =
        prep.iter().map(|&(h, w)| (h.trailing_zeros() as usize + 1 + shape.log_blowup, w)).collect();
    let block = if mats.is_empty() {
        0
    } else {
        let budget = stream::key_block_budget(&mats, columns);
        stream::key_block_peak(&mats, stream::block_count(&mats, budget))
    };
    let rows = circuit_rows_bytes(entries) + extra;
    let circuit = rows + entries[0] * core::mem::size_of::<super::EF>();
    KeyMemory {
        circuit,
        rows,
        columns,
        block,
        peak: circuit.max(rows + columns).max(columns + block),
    }
}

/// A layer known by its tables alone, any number of them, as
/// [`shape_spec_within`] knows one: the lookups the library derives for them
/// and no commitment.
pub(crate) fn airs_spec(kind: LayerKind, shape: LayerShape, airs: Vec<TableAir>) -> Result<LayerSpec, ProofError> {
    let lookups = tables::lookups_for(&airs, &shape.fri())?;
    let zero = [F::ZERO; DIGEST];
    let sizes: Vec<(usize, usize)> = airs.iter().map(|a| (a.lanes(), a.height())).collect();
    let num_publics = airs.first().map_or(LAYER_PUBLICS, |a| a.num_publics());
    let key_digest = native_hash(&key_words(kind, shape, num_publics, &sizes, &zero, &zero));
    Ok(LayerSpec {
        kind,
        shape,
        airs,
        lookups,
        commitment: zero,
        child_key: zero,
        key_digest,
    })
}

/// The peak of [`prover_memory`]: the bytes a layer's streamed prover holds
/// at its peak, modeled.
pub(crate) fn prover_bytes_model(
    airs: &[TableAir],
    lookups: &[p3_lookup::Lookups<F>],
    cons: &[TableConstraints],
    shape: LayerShape,
    entries: [usize; 5],
) -> usize {
    prover_memory(airs, lookups, cons, shape, entries).peak
}

/// [`proof_bytes_bound`] for a key's own proofs.
pub(crate) fn key_proof_bytes_bound(key: &LayerKey) -> usize {
    let spec = key.spec();
    let cons = table_constraints(&spec);
    proof_bytes_bound(&spec.airs, &spec.lookups, &cons, key.shape)
}
