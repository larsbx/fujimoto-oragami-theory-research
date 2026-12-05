# Mathematics education and constructive reasoning

**Research direction:** `research/mathematics-education`  
**Status:** proposed research charter; no new theorem or empirical result is asserted here.  
**Common verified source base:** [`3da6db737e53676e52354ee586f8a782b66d04ed`](https://github.com/larsbx/fujimoto-oragami-theory-research/commit/3da6db737e53676e52354ee586f8a782b66d04ed) (merged PR #8, December 5, 2026).

## Research foundation

The booklet formalization, [finite-regime theory](../finite-regime.md), and existing `lab/fold-lab.html` provide a runnable foundation for exact fractions, recursive construction, Fibonacci convergence, geometric proof, and local versus global reasoning.

## Candidate contribution

A proof-backed origami mathematics learning system with dynamic exercise generation, exact answer oracles and accessible parallel representations. Teach students how to distinguish exact construction, approximation, evidence and proof. Paper folding as mathematics pedagogy is already established; the prospective contribution is the verified, adaptive exercise/oracle pipeline and its measured instructional value.

One example of existing work is the [2019 UTFPR dissertation on origami in mathematics learning](https://repositorio.utfpr.edu.br/jspui/handle/1/4688), which includes Fujimoto fraction approximations.

## Ordered obligations

1. Map a sequence of age-appropriate objectives: equal parts and rational marks; binary programs and error; geometry of congruence/reflections; Fibonacci ratios; local rules and counterexamples to assembly. Do not require advanced algebra for the introductory activities.
2. Build deterministic seeded generators tied to exact rational or verified geometry oracles. Include worked examples distinguishing mathematical ideal, physical fold measurement and conjecture.
3. Provide accessible parallel forms: paper folding, text/diagram descriptions and keyboard-operable digital interactions. Textual and physical variants must test the same stated objective and use the same scoring semantics.
4. Design independent assessments and rubrics with missing-evidence, conflicting-evidence, wrong-operation and omitted-rubric controls. Preserve draft instructional status; keep fresh assessment seeds and answer keys out of public commits.
5. Prepare an optional SchoolOps lesson/pilot integration with source-bound objectives and review gates. Evaluate transfer and usability before asserting learning gains; do not alter another repository or publish an assessment as part of this charter.

## Acceptance

Each activity names its theorem/model source, objective, allowed evidence, exact answer oracle, accessibility equivalent and rubric. Test generated cases independently and verify that scoring rejects missing evidence rather than rewarding coincidental answers. Mark all pilot lessons and efficacy claims as draft pending review and evaluation.

## Boundary

An exact oracle does not establish instructional effectiveness, physical precision or teacher approval. No learner data or private assessment answer keys are committed to the research branch.

## Evidence and integration gates

- Keep a dated obligation ledger separating checked theorems, executable witnesses, conjectures, failed attempts, and external hypotheses.
- Use exact arithmetic and independently replayable data wherever the problem admits it. Bind every new result to the actual source geometry or program semantics, not merely a matching abstract count.
- For Lean contributions require a clean build under the pinned toolchain, ordinary kernel replay, theorem/axiom inventory, and positive and negative controls. For experiments retain inputs, methods, seeds where appropriate, and independent reproducibility.
- Compare the proposed contribution with the closest prior art before claiming novelty. Do not silently promote conditional, bounded, static, or experimental results into general theorems.
- Develop on this branch; do not modify unrelated tracks, merge into `main`, or publish a research claim without its evidence and review.
