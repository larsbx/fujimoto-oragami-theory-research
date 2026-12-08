# Manufacturing and geometric calibration

**Research direction:** `research/manufacturing-calibration`  
**Status:** proposed research charter; no new theorem or empirical result is asserted here.  
**Common verified source base:** [`3da6db737e53676e52354ee586f8a782b66d04ed`](https://github.com/larsbx/fujimoto-oragami-theory-research/commit/3da6db737e53676e52354ee586f8a782b66d04ed) (merged PR #8, December 5, 2026).

**2026-12-07 increment:** [bounded-error reference marks](../manufacturing-calibration.md) develops conditional Lean bounds, exact interval selection and unexecuted paper specimens; claim boundaries below remain in force.

**Follow-up increment:** [nonuniform profiles and uncertain width](../manufacturing-calibration-profiles.md) extends the conditional model and study protocol without asserting empirical calibration.

**Finite-search increment:** [paid-depth completeness](../manufacturing-calibration-search.md) gives a Lean-checked closed catalogue/shortlex/Pareto certificate contract tied to the same finite residual model. It does not establish physical optimality.

**Correlated-width increment:** [exact dimensional extrema and geometric transfer](../manufacturing-calibration-width.md) resolves fixed-target width correlation, gives arbitrarily tight fractional enclosures and exact X5/X7 maxima, and proves additional shared-mark, unequal-rectangle and ideal angle results. It does not rerank the complete conservative catalogue.

## Research foundation

The exact division maps, mixed-cost bounds, midpoint normal form and side/rectangle construction error theorems in [finite-regime theory](../finite-regime.md) support reference marks and geometric templates with mathematical error certificates.

## Candidate contribution

A low-cost, independently checkable reference-mark/angle generator for simple paper templates: choose a restricted fold program minimizing a declared budget while guaranteeing an ideal target or a bounded ideal approximation. Add a stated measurement-error model and evaluate robustness empirically. This could be useful for education, craft jigs and noncritical fabrication.

Baseline: Robert Lang's [ReferenceFinder](https://langorigami.com/article/referencefinder/) already searches folding sequences for reference points and lines. Our candidate improvement is certified cost/error guarantees for a precise operation set and a clear distinction between ideal geometry and measured accuracy.

## Ordered obligations

1. Derive machine-readable exact reference programs from `ExactRegime`, `ExactCost`, `BinaryFolds`, `MidpointFolds` and angle error modules. Define target tolerances, program count versus paper-fold cost, and reachable mark conventions.
2. Model bounded per-operation perturbations explicitly; prove propagation of ideal/perturbed error for affine rounds (e.g. |e_(k+1)| ≤ ρ|e_k|+ε_k), and investigate legal nonlinear division bounds with appropriate domain restrictions.
3. Build a Pareto selector for exactness, ideal tolerance, count and explicitly modeled error. Reuse the arithmetic-complexity optimizer instead of maintaining a divergent program semantics.
4. Generate repeatable printable references and desk-scale paper-template validation samples. Compare measured errors and usability with simple ruler/known-fold baselines; document material and independent measurement precision.

## Acceptance

The generator emits a verified target, program, cost convention and ideal bound. Perturbed bounds state all hypotheses and are independently checked; physical observations carry uncertainty and matched comparisons. Include exact endpoints, near-threshold decisions, accumulated perturbation and out-of-domain controls.

## Boundary

Ideal folding theorems are not evidence of physical manufacturing tolerances. No calibration, certification or suitability claim for safety-critical fabrication without separate professional/experimental validation.

## Evidence and integration gates

- Keep a dated obligation ledger separating checked theorems, executable witnesses, conjectures, failed attempts, and external hypotheses.
- Use exact arithmetic and independently replayable data wherever the problem admits it. Bind every new result to the actual source geometry or program semantics, not merely a matching abstract count.
- For Lean contributions require a clean build under the pinned toolchain, ordinary kernel replay, theorem/axiom inventory, and positive and negative controls. For experiments retain inputs, methods, seeds where appropriate, and independent reproducibility.
- Compare the proposed contribution with the closest prior art before claiming novelty. Do not silently promote conditional, bounded, static, or experimental results into general theorems.
- Develop on this branch; do not modify unrelated tracks, merge into `main`, or publish a research claim without its evidence and review.
