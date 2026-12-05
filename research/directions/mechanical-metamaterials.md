# Mechanical metamaterials and tunable folded structures

**Research direction:** `research/mechanical-metamaterials`  
**Status:** proposed research charter; no new theorem or empirical result is asserted here.  
**Common verified source base:** [`3da6db737e53676e52354ee586f8a782b66d04ed`](https://github.com/larsbx/fujimoto-oragami-theory-research/commit/3da6db737e53676e52354ee586f8a782b66d04ed) (merged PR #8, December 5, 2026).

## Research foundation

The [twist theory](../finite-regime.md#d-the-twist-folds-themselves-twistlean) establishes parameter-independent local flat-foldability, a shift/pleat-width law, local stacking regimes and gluing obstructions. The [neutral collar interface](../spectre-junctions.md) supplies exact transport-compatible local motifs, not a material specimen or load-bearing result.

## Candidate contribution

A geometry-first, certificate-constrained library of benign paper/cardboard cellular motifs with adjustable size, folded footprint and stack distributions. Investigate whether aperiodic decorations or variable twist ratios enable useful spatial variation in low-load shape response compared with periodic controls. First establish what is geometrically admissible; measure mechanical behavior separately.

Prior art: Overvelde and colleagues, [A three-dimensional actuated origami-inspired transformable metamaterial with multiple degrees of freedom](https://doi.org/10.1038/ncomms10929), and the wider origami metamaterials literature. Known origami-inspired tunability is not novel by itself. A useful differentiator would be source-bound exact admissibility, novel proven topology, or independently measured response of a new family.

## Ordered obligations

1. Construct an exact geometric parameter sweep for small, nonstructural paper models: twist ratio, n, pleat direction and handedness; record pleat width, valid local orders, gluing limits, folded footprint, layer counts and interference status where certified.
2. Choose only statically certified small coupons for desk-scale demonstrators. Distinguish ordinary uncut twists from cut/open collar samples and compare matched periodic/reference motifs.
3. Develop a reproducible, low-risk experiment protocol for qualitative deformation and repeatability of paper/card specimens. Record material, crease preparation, thickness, uncertainty and failure observations; no property is inferred from zero-thickness kinematics alone.
4. Where evidence supports it, formulate a constrained inverse-design problem over certified motif classes. Compare geometric objectives and measured responses to matched baseline samples.

## Acceptance

Every candidate's exact geometry and static assumptions have a replayable provenance record. Any claimed material benefit has a matched baseline, measurement protocol, uncertainty and repeated evidence. Negative and degenerate geometry controls are retained.

## Boundary

Do not claim rigidity, stiffness, bistability, fatigue life, force response, collision-free actuation, thickness compatibility or safety-critical structural performance from the current theorems. Whole-sheet aperiodic origami remains an open geometry problem. This branch is limited to civilian/nonstructural demonstrators.

## Evidence and integration gates

- Keep a dated obligation ledger separating checked theorems, executable witnesses, conjectures, failed attempts, and external hypotheses.
- Use exact arithmetic and independently replayable data wherever the problem admits it. Bind every new result to the actual source geometry or program semantics, not merely a matching abstract count.
- For Lean contributions require a clean build under the pinned toolchain, ordinary kernel replay, theorem/axiom inventory, and positive and negative controls. For experiments retain inputs, methods, seeds where appropriate, and independent reproducibility.
- Compare the proposed contribution with the closest prior art before claiming novelty. Do not silently promote conditional, bounded, static, or experimental results into general theorems.
- Develop on this branch; do not modify unrelated tracks, merge into `main`, or publish a research claim without its evidence and review.
