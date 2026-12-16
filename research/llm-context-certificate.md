# Quantised next-token certificate: first increment

Charter: [directions/llm-context-transport.md](directions/llm-context-transport.md), obligations 1 and 4.
Source base: `f55215556db2f0ce2e360447fae0924a7a35d931`.

## Semantics (obligation 1, restricted)

| Piece | Declared semantics |
| --- | --- |
| Lattice | Step t uses εₜℤ with εₜ = 2^(−fₜ); unbounded (overflow out of scope) |
| Rounding | *Faithful*: each coordinate is ⌊x⌋_ε or ⌈x⌉_ε, chosen freely. This covers nearest-even, toward zero, up and down at once |
| State | hₜ₊₁ = R(A hₜ + B x_{tokenₜ} + c), h₀ on the first lattice |
| Readout | z = W h_T + u, exact rational, no logit rounding |
| Target | j = strict argmax of z on the nearest-even reference trajectory |
| Refused | Softmax, normalisation, gates, logit rounding, unknown instance keys, off-lattice h₀ |

## Certificate (obligation 4)

Every faithful trajectory is the unrounded one plus Σₛ A^(T−1−s) eₛ with |eₛ,ᵢ| ≤ εₛ
(`faithful_error`, `run_errors`, `run_split`). For each rival k, with w = W_j − W_k and
Gₛ = w A^(T−1−s):

  margin_k ≥ m̂_k − Σₛ εₛ ‖Gₛ‖₁   (`margin_lower`),

and the right side is the exact minimum over the error box (`width_attained`). Then:

- **accept** when every lower bound is positive. `accept_of_check` turns one `decide +kernel` evaluation into "every faithful trajectory keeps j strictly on top".
- **refuse** when a floor/ceil witness, replayed exactly, gives z_k ≥ z_j. `refuse_of_replay` exhibits it as a literal faithful trajectory.
- **unresolved** otherwise. Each open rival carries an enclosure [lower, realised] of its true minimum margin.

The witness is greedy: floor where Gₛ,ᵢ > 0, ceil otherwise. The box ignores the fact that each eₛ depends on earlier errors, so there are two separate reasons a verdict can stay unresolved. Both occur, and both are tested.

## Results on the ladder instance (synthetic, d = 2, V = 3, T = 3)

One model at four precisions (`context-certificate/instances/ladder-f*.json`). The true minimum margin to rival 0 comes from all 2⁶ faithful trajectories.

| f | ε | nominal m̂₀ | correlated width | interval width | true min₀ | verdict |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1793/4096 | 759/256 | 977/256 | −1 | refuse |
| 1 | 1/2 | 1793/4096 | 759/512 | 977/512 | 0 | unresolved: a flip (tie) exists, the greedy witness realises 1/8 |
| 2 | 1/4 | 1793/4096 | 759/1024 | 977/1024 | 1/16 | unresolved: no flip, the box is loose |
| 3 | 1/8 | 1793/4096 | 759/2048 | 977/2048 | 7/32 | **accept** |

At f = 3 the uncorrelated interval baseline leaves a margin of 1793/4096 − 977/2048 = −161/4096 < 0 and cannot certify the token. The correlated width certifies it.

## Evidence

| Kind | Item |
| --- | --- |
| Lean theorem | `FujimotoOrigami/ContextCertificate.lean`: `faithful_error`, `run_split`, `run_errors`, `margin_lower`, `width_attained`, `accept_of_check`, `replay_faithful`, `refuse_of_replay`; axioms audited (`context_certificate_axioms.lean`) |
| Kernel controls | `context_certificate_controls.lean`: check true at f = 3, false at f = 0, 1, 2; f = 0 flip replay; the charter's x ↦ R(x/2 + 1/4) counterexample keeps 0 and 1 apart for 8 steps |
| Executable | `context_certificate.py` (producer, Lean export only for accept/refuse); `check_context_certificate.py` (independent: backward-recurrence gains, its own tie rule, its own replay) |
| Tests | `test_context_certificate.py`: 400 seeded random instances against exhaustive enumeration (accept ⇒ no flip, refuse ⇒ flip, lower ≤ truth ≤ realised, correlated ≤ interval width); pinned ladder; tamper controls (substituted weight, omitted or reordered steps, non-faithful witness entry, flipped witness bit, forged accept, forged bound, stale source, cross-instance, duplicate or missing rivals, unknown keys) |

## Obligation ledger (2026-12-16)

| Item | State |
| --- | --- |
| Faithful fixed-point semantics, affine recurrence, exact readout | checked (Lean + independent replay) |
| Correlated-width soundness and box sharpness | proved |
| Three-way decision with replayed witnesses | checked; Lean witnesses for accept and refuse |
| Floating-point formats (bf16, Q4_K block scales), overflow | open |
| Lean statement binding tokens and embedding (currently the drive b is bound only by the instance hash) | open |
| Tighter enclosure using lattice structure of eₛ (closes "box loose" cases) | open |
| Stronger witness search (closes "missed flip" cases) | open |
| Public weights instance | open; only a synthetic instance so far |
| Per-step precision Pareto (obligation 5) | open; the semantics already allows a per-step fₜ |
| Softmax (obligation 6) | refused by construction |

## Boundary

A certificate covers the literal instance, the faithful-rounding relation and exact readout. It says nothing about a kernel whose rounding is not faithful (such as fused or reassociated accumulation with intermediate rounding), other inputs, or the real-valued model. Prior art (interval bound propagation, CROWN, DeepT) bounds real perturbations. The differentiators claimed here are exact lattice semantics, a sharp correlated width and a kernel-checked three-way decision. A literature comparison is still owed before any novelty claim.
