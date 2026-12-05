# Computational origami and certified geometry

**Research direction:** `research/computational-origami`  
**Status:** proposed research charter; no new theorem or empirical result is asserted here.  
**Common verified source base:** [`3da6db737e53676e52354ee586f8a782b66d04ed`](https://github.com/larsbx/fujimoto-oragami-theory-research/commit/3da6db737e53676e52354ee586f8a782b66d04ed) (merged PR #8, December 5, 2026).

## Research foundation

`Twist.lean`, `TwistFolding.lean` and `TwistGluing.lean` establish face geometry, local layer classification and edge gluing; D1''' remains open. The neutral ribbon/star construction and its exact collar checker (see [junction theory](../spectre-junctions.md)) supply a second, larger family of test instances.

## Candidate contribution

A certificate-oriented static origami geometry kernel for Fujimoto families: exact face maps and an independently checkable certificate of layer validity on literal folded overlaps. The goal is not another approximate crease-pattern viewer. It is a restricted, sound geometric certificate interface that can distinguish a positive local result, an obstruction and an unresolved instance.

Existing [FOLD](https://edemaine.github.io/fold/) data already represent crease patterns, folded meshes and overlap orders; [CGAL's exact computation paradigm](https://www.cgal.org/FAQ.html) already supplies robust geometric predicates. Our differentiator must be a theorem connecting exact Fujimoto source faces and a portable, replayable layer certificate. Interoperate with existing formats rather than claiming to invent them.

## Ordered obligations

1. Reconstruct all 2n+1 face polygons and exact affine isometries for the basic twist; start with the regular hexagonal half, third, quarter and rotated/mirrored cases. Use the cyclotomic basis with w²=w−1 for hexagons, retaining the original metric.
2. Construct the folded arrangement and classify disjointness, positive-area overlap, boundary contact and coincident/crossing creases. Distinguish the outer boundary from interior crease incidence.
3. Define comparisons on actual overlap components and prove the relevant compatibility, nonpenetration and noninterleaving conditions in a stated static layer model. Do not interpret all local order relations as a single unconditional total order.
4. Export a machine-readable mesh/certificate pair and independently replay it, then prove the restricted certificate checker's soundness in Lean. Compare accepted and rejected cases with existing collar and twist controls.

## Acceptance

- Exact face count, adjacency, isometry and shared-crease equalities derived from the literal crease pattern.
- Independent arrangement and static layer replay; face-map substitution, omitted contact, boundary-only/positive-area confusion, crossing and mirror controls.
- The published Γ–Θ(1) unsplit-block obstruction is recovered under that restriction, not misused to reject all sector orders.
- A documented FOLD-compatible export plus a separate exact certificate schema and reproducible example suite.

## Boundary

Static validity is not an existence theorem for a continuous collision-free motion, a thickness-aware fold or an arbitrarily filled aperiodic sheet. The graph-constraints track develops the search/model compression; this track owns geometry and certificate semantics.

## Evidence and integration gates

- Keep a dated obligation ledger separating checked theorems, executable witnesses, conjectures, failed attempts, and external hypotheses.
- Use exact arithmetic and independently replayable data wherever the problem admits it. Bind every new result to the actual source geometry or program semantics, not merely a matching abstract count.
- For Lean contributions require a clean build under the pinned toolchain, ordinary kernel replay, theorem/axiom inventory, and positive and negative controls. For experiments retain inputs, methods, seeds where appropriate, and independent reproducibility.
- Compare the proposed contribution with the closest prior art before claiming novelty. Do not silently promote conditional, bounded, static, or experimental results into general theorems.
- Develop on this branch; do not modify unrelated tracks, merge into `main`, or publish a research claim without its evidence and review.
