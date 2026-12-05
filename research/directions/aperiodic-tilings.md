# Aperiodic tilings, quasicrystals and transport

**Research direction:** `research/aperiodic-tilings`  
**Status:** proposed research charter; no new theorem or empirical result is asserted here.  
**Common verified source base:** [`3da6db737e53676e52354ee586f8a782b66d04ed`](https://github.com/larsbx/fujimoto-oragami-theory-research/commit/3da6db737e53676e52354ee586f8a782b66d04ed) (merged PR #8, December 5, 2026).

## Research foundation

The [Spectre boundary theory](../spectre-fujimoto.md) transcribes nine marked hexagons, 54 poses, 45 edge classes and 10 vertex classes; abstract port decoding preserves translation periods conditional on the published hierarchy. [Junction theory](../spectre-junctions.md) proves the restricted single-port and four-port obstructions and a minimal seven-port neutral directional alphabet within its stated class.

## Candidate contribution

A mechanically interpretable, exact local derivation between marked aperiodic tilings and admissible crease-pattern decorations. Study the transport cocycle of boundary signatures and whether intrinsic crease geometry recovers the source carrier and hierarchy. If the decoder is established in both directions, compare tiling spaces, periodicity and cohomological invariants of the crease decoration—not of the collapsed folded image.

Prior art: Smith, Myers, Kaplan and Goodman-Strauss, [A chiral aperiodic monotile](https://doi.org/10.5070/C64264241); Baake, Gähler, Mazáč and Sadun, [On the long-range order of the Spectre tilings](https://doi.org/10.1007/s00454-025-00756-z) (and the published correction). These works establish substantial aperiodic-order results already. The new potential lies in the certified crease/signature realization and its faithful relation to them.

## Ordered obligations

1. Define general sorted ports, reversal, signed alphabet balance, and affine endpoint transport (s,d) with composition (s,d)(t,e)=(st,d+s e). Prove necessary loop closure for nondegenerate frames, and the appropriate converse under explicit connectivity/cycle hypotheses.
2. Bind to the literal neutral signatures and the old four-port negative control on all 54 poses; retain the seven-port minimality hypotheses.
3. Give an intrinsic local decoder of the marked carrier from a precisely specified unlabelled crease decoration. Prove locality, uniqueness and translation equivariance, or record the least ambiguity witness. Treat rotations, handedness and substituted levels separately.
4. Construct genuine finite collared cell complexes from the source hierarchy, and test incidence, chain-complex identities and refinement maps by independent exact replay. Investigate invariant transfer only after establishing the required tiling-space map/conjugacy.
5. Coordinate with the algebraic tessellations/quasicrystals and PSC programs: reuse suitable exact kernel/recognizability and cohomology methodology, but do not transplant the one-dimensional Barge–Diamond theorem as a two-dimensional result.

## Acceptance

The 54-pose positive, mirror, endpoint and transport controls agree independently; finite patch decoding is reproducible; any claim of mutual local derivability states its finite radii and extraction hypotheses; cohomology computations bind to actual geometric complexes with checked boundary-square-zero and refinement correspondence.

## Boundary

The external marked-hexagon hierarchy is not yet independently kernel-proved here. Finite patches do not establish infinite extendability. Aperiodicity of port/crease configurations does not imply aperiodicity of the folded image or global physical foldability.

## Evidence and integration gates

- Keep a dated obligation ledger separating checked theorems, executable witnesses, conjectures, failed attempts, and external hypotheses.
- Use exact arithmetic and independently replayable data wherever the problem admits it. Bind every new result to the actual source geometry or program semantics, not merely a matching abstract count.
- For Lean contributions require a clean build under the pinned toolchain, ordinary kernel replay, theorem/axiom inventory, and positive and negative controls. For experiments retain inputs, methods, seeds where appropriate, and independent reproducibility.
- Compare the proposed contribution with the closest prior art before claiming novelty. Do not silently promote conditional, bounded, static, or experimental results into general theorems.
- Develop on this branch; do not modify unrelated tracks, merge into `main`, or publish a research claim without its evidence and review.
