# Formal methods and proof-carrying compositional verification

**Research direction:** `research/compositional-verification`  
**Status:** proposed research charter; no new theorem or empirical result is asserted here.  
**Common verified source base:** [`3da6db737e53676e52354ee586f8a782b66d04ed`](https://github.com/larsbx/fujimoto-oragami-theory-research/commit/3da6db737e53676e52354ee586f8a782b66d04ed) (merged PR #8, December 5, 2026).

## Research foundation

Merged `SpectreSeam.lean`, `SpectreTransport.lean`, `SpectreCollar.lean` and `SpectreIntercell.lean` compose exact local maps, expose transport obstructions and justify a global restriction refutation from geometric premises. The repository combines Lean theorems with independent rational replay.

## Candidate contribution

A reusable proof-carrying finite-geometry verification protocol: producers supply literal inputs, exact local maps, boundary interfaces, and witnesses/refutations; independent consumers check source-bound semantics and composition rather than trusting a solver or a local pass. The reusable structure is the relation between source semantics, interface compatibility and certificate verification, not a claim that geometry proves unrelated policies.

Baseline: Cruz-Filipe et al., [Efficient Certified RAT Verification](https://www.cs.cmu.edu/~mheule/publications/lrat.pdf), and existing proof-checking systems. Standard clausal proof replay is established prior art; investigate novel source binding, compositional geometry interfaces and verifiable boundary transfer.

## Ordered obligations

1. Specify typed source identities, exact coordinate/model versions, interface signatures, admissibility hypotheses and all evidence classes (geometry, local order, transport, static-layer witness, refutation, unresolved).
2. Prove a generic composition contract: local compatibility and stated global closure/overlap conditions entail the advertised model, not merely the presence of certificates. Treat counterexamples to unchecked composition as first-class results.
3. Bind geometry-to-constraint extraction to exact source predicates; prove correctness of each lowering and any restriction/projection step. Accept UNSAT only with independently checkable proofs against reconstructed authorized premises; accept SAT only after literal witness replay.
4. Implement a versioned deterministic certificate format and minimal verifier. Test independent producer/checker correspondence, source substitution, omitted premises, reordering, duplicate/missing identifiers, stale source and malformed witnesses.
5. Assess reuse in finite-math-kernels certified_records and Lean/other-model correspondence work (including the I6 formal-link program), requiring separate semantic proofs for each consumer. No cross-repository write is part of this charter.

## Acceptance

Lean soundness endpoints, fresh kernel/axiom replay, independent executable checker, reproducible source hashes, and a differential test suite demonstrating rejection of a certificate that is locally valid but fails its assembly contract. Publish an explicit dependency/evidence ledger and any measured checker overhead.

## Boundary

A proof receipt certifies exactly its declared model and source. Neither formal verification of geometry nor the presence of a signature implies physical validity, governance authority or correctness of an unrelated effect.

## Evidence and integration gates

- Keep a dated obligation ledger separating checked theorems, executable witnesses, conjectures, failed attempts, and external hypotheses.
- Use exact arithmetic and independently replayable data wherever the problem admits it. Bind every new result to the actual source geometry or program semantics, not merely a matching abstract count.
- For Lean contributions require a clean build under the pinned toolchain, ordinary kernel replay, theorem/axiom inventory, and positive and negative controls. For experiments retain inputs, methods, seeds where appropriate, and independent reproducibility.
- Compare the proposed contribution with the closest prior art before claiming novelty. Do not silently promote conditional, bounded, static, or experimental results into general theorems.
- Develop on this branch; do not modify unrelated tracks, merge into `main`, or publish a research claim without its evidence and review.
