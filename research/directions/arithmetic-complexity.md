# Number theory and arithmetic complexity of fold programs

**Research direction:** `research/arithmetic-complexity`  
**Status:** proposed research charter; no new theorem or empirical result is asserted here.  
**Common verified source base:** [`3da6db737e53676e52354ee586f8a782b66d04ed`](https://github.com/larsbx/fujimoto-oragami-theory-research/commit/3da6db737e53676e52354ee586f8a782b66d04ed) (merged PR #8, December 5, 2026).

## Research foundation

[Finite-regime theory](../finite-regime.md), `ExactRegime.lean`, `ExactCost.lean`, `BinaryFolds.lean` and `MidpointFolds.lean` establish exact rational reachability, continued-fraction division cost, mixed-cost logarithmic bounds, and affine cycle normal forms.

## Candidate contribution

An exact theory of minimal programs for the three paid operations a↦a/2, a↦a/(1+a), a↦1/(1+a), together with the zero-cost complement a↦1−a in `MixReach`, related to rational trees, continued fractions and addition-chain-style complexity. Seek genuinely stronger constructive bounds, exact cost classifications, or an optimal weighted synthesis algorithm. The classical [Calkin–Wilf rational tree](https://www.math.clemson.edu/~calkin/Papers/recount.pdf) and binary/Euclidean algorithms are baselines, not our inventions.

## Ordered obligations

1. Bind the program syntax and operational semantics to `PhiReach`, `MixReach` and `CostReach`; prove that the inverse canonical parent graph exactly represents legal programs, including reduction, symmetry and boundary cases. Separate construction count, single physical folds, weighted cost and shared-mark DAG cost.
2. Independently reproduce the bounded unit-fraction optimum evidence with exact witnesses and a complete finite search/minimality certificate (not just found programs).
3. Attack open A1: is the mixed optimum for 1/q always floor(log₂ q)+popcount(q)−1? Preserve the proven two-bit cases and denominator growth lower bound. Explore joint numerator/denominator potentials that charge doubling-orbit walks. A counterexample is an equally valid outcome.
4. Address A2/A3 for general reduced p/q: construct an O(log q) algorithm or find sharp limitations, comparing the conjectured 2 floor(log₂ q) bound with exact data. Prove all new lower and upper bounds against the same operation model.
5. Address B1/B2 with certified finite-budget approximation synthesis; characterize optimal contraction/error and weighted trade-offs. Keep exact rational comparisons distinct from analytic angle estimates.

## Acceptance

Produce an executable exact optimizer, a Lean proof of its witness soundness and suitably scoped optimality, and an independently replayed result table. Include q=1, powers of two, two-bit, highly composite, odd-cycle and non-unit-numerator controls. If A1 remains open, report verified conditional results or counterexamples without promoting finite evidence.

## Boundary

This is a restricted computational model, not a lower bound on all possible origami operations, addition-chain algorithms, or general arithmetic circuits. Never equate a fold construction with a physical crease without accounting for its implementation cost.

## Evidence and integration gates

- Keep a dated obligation ledger separating checked theorems, executable witnesses, conjectures, failed attempts, and external hypotheses.
- Use exact arithmetic and independently replayable data wherever the problem admits it. Bind every new result to the actual source geometry or program semantics, not merely a matching abstract count.
- For Lean contributions require a clean build under the pinned toolchain, ordinary kernel replay, theorem/axiom inventory, and positive and negative controls. For experiments retain inputs, methods, seeds where appropriate, and independent reproducibility.
- Compare the proposed contribution with the closest prior art before claiming novelty. Do not silently promote conditional, bounded, static, or experimental results into general theorems.
- Develop on this branch; do not modify unrelated tracks, merge into `main`, or publish a research claim without its evidence and review.
