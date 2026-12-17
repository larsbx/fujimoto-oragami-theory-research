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

## Public weights: Mamba-130m, last-layer recurrent state

Model: `state-spaces/mamba-130m-hf` (Apache-2.0, float32, 24 layers, state 1536 × 16 per layer,
vocabulary 50,280), `model.safetensors` sha256 `1a5ed29c…cbea`.

**What is certified.** Faithful fixed-point rounding of the **last layer's SSM state** at every
prompt step, h_t = R_t(Ābar_t ⊙ h_{t−1} + drive_t), with every other computation exact. In the last layer
the decision is affine in the state, so the restriction loses nothing:
- no later layer reads the state;
- the final RMSNorm divides g ⊙ r by a positive scalar, which preserves the argmax (`order_of_pos_scale`);
- the SiLU gate, D·u, out_proj and residual are fixed by the prompt.

Soundness for time-varying transitions is `acceptT`, via `runT_split` and `marginT_lower`.

**Pipeline.**
1. `mamba_reference.py` is the declared, uncertified extraction: a float64 NumPy forward pass straight
   from safetensors. It matches Transformers in argmax on every prompt tried, with max logit difference
   2·10⁻⁵ (Transformers computes RMSNorm statistics in float32). It exports Ābar_t, drive_t, C, D·u, gate
   and residual as float64 literals, which are exact dyadic rationals, and the float32 weights Wout, g, L.
2. `context_certificate_ssm.py` computes the rival-independent factor κ exactly, so width_k = Σ_c |q_k[c]| κ_c
   with q_k = Woutᵀ(g ⊙ (L_j − L_k)).
3. A float64 screen with explicit γ_n rounding-error bounds clears rivals. Every rival it does not clear is
   recomputed exactly, ordered from smallest slack, and stops at the first replayed refutation or at a
   cap; unexamined rivals can only make the verdict unresolved.
4. `check_context_certificate_ssm.py` re-derives κ by a backward sweep, runs its own screen in a different
   evaluation order, replays witnesses with its own code, and never trusts the producer's screen.

**Results** (`context-certificate/mamba-130m/*.reports.json`). Verdict by fractional bits f, lattice 2^−f:

| Prompt (tokens) | Next token | f ≤ 7 | f = 8 | f ≥ 9 |
| --- | --- | --- | --- | --- |
| "The capital of France is" (5) | " in" | refuse: at f = 7 a replayed rounding makes " Paris" win | unresolved: " Paris", " the" (witnesses realise +0.52, +0.40) | **accept**, all 50,279 rivals cleared by the screen |
| "Origami is the art of" (7) | " creating" | refuse: " drawing" | unresolved: " making", " drawing" | **accept** |
| "def fibonacci(n):⏎    return" (10) | " fib" | refuse: " n" | unresolved: " n" | **accept** |

- **Threshold.** All three prompts flip at the same bit: provably not robust at 7 fractional bits,
  provably robust from 9, with one undecided bit between.
- **Precision.** The nominal state peaks at |h| = 42.5, so a 16-bit fixed-point state (sign, 6 integer,
  9 fractional bits) preserves the next token on these prompts under any faithful rounding. Overflow on
  rounded trajectories is not modelled.
- **Correlation.** For a diagonal recurrence the correlated width equals per-coordinate interval
  propagation. The ladder's advantage needs cross-coordinate mixing; here the gain comes from the exact
  readout and the rival-independent factorisation, not from correlation.

**Reproduce.** Download the pinned checkpoint, then run:

```sh
python3 research/scripts/mamba_reference.py MODEL_DIR --ids 510 5347 273 6181 310 \
  --prompt "The capital of France is" --out-npz france.npz --out-meta france.json
python3 research/scripts/context_certificate_ssm.py france.npz france.json --bits 7 8 9 --output r.json
python3 research/scripts/check_context_certificate_ssm.py r.json france.npz france.json
```

The 160 MB extracted arrays are not committed. The metadata pins the model, config and extraction
script hashes.

## All 24 layers rounded (Mamba-130m)

Semantics: every layer's SSM state is rounded faithfully onto 2^−f ℤ at every prompt step, and all
other computation is real-valued and exact. Later layers read earlier states through RMSNorm, conv,
SiLU, softplus and exp, so the decision is no longer affine in the errors and `acceptT` does not apply.

**Refuting is rigorous.**
1. `mamba_allayer_search.py` (PyTorch) proposes a rounding: straight-through greedy floor/ceil along
   the margin gradient, 4 rounds.
2. `mamba_allayer_replay.py` (python-flint/Arb, 768 bits) replays that rounding in the real-valued
   model. Each chosen lattice value v must satisfy |v − x| < ε for the whole Arb ball enclosing the
   pre-rounding value x, so v ∈ {⌊x⌋, ⌈x⌉} whatever x is inside the ball and the trajectory is faithful.
3. The refutation holds iff the final ball (L_j − L_k)·(g ⊙ r_T) lies entirely at or below 0. The final
   RMSNorm is a positive scale, so it can be dropped.

**Results** (`context-certificate/mamba-130m/allayer/`; witnesses pinned in `witnesses.sha256`):

| Prompt | First-order estimate | Rigorous refutation | Margin at that f | Search finds no flip from |
| --- | --- | --- | --- | --- |
| France → " in" | 17.4 bits | f = 14, 15, 16 (rival " the") | −1.322 ± 10⁻¹⁵¹ | f = 17 |
| Origami → " creating" | 16.5 bits | f = 15 (rival 2403) | −4.359 ± 10⁻¹⁵⁰ | f = 16 |
| fib → " fib" | 17.2 bits | f = 16 (rival " n") | −3.124 ± 10⁻¹⁴⁸ | f = 17 |

- No replay had to override a proposed direction.
- The smallest rounding slack, ε − |v − x|, was 7.5·10⁻¹⁶ against ball radii of about 10⁻¹⁵⁰.

**Reading.**
- With every layer rounded, the next token on these prompts is provably *not* robust at 16 (France,
  fib) or 15 (origami) fractional bits. Last-layer rounding needed only 9.
- The first-order width per layer is roughly uniform, about 2¹⁵ ε, over layers 0–20; the last three
  layers contribute about 1% (`search.json`, `per_layer`).
- The fragility therefore lives in the early and middle layers' states. The last-layer-only
  certificate measured the least sensitive layer.

**Accepting is open (negative result).**
- The first-order width is a linearisation, not a bound.
- Naive interval (box) propagation through the nonlinear layers is vacuous. Even with ε = 2⁻⁴⁰ the box
  radius grows from about 10⁻⁹ to 10⁻⁵, 0.1, 10⁹ and 10¹⁸³ over the first four layers. Every coordinate
  of the 1536-wide hidden state is treated as independent.
- Arb shows the same blow-up from 2⁻⁷⁶⁸, about 2¹⁰ per layer. That is why the replay runs at 768 bits:
  at 256 bits a ball straddled the lattice in layer 22.
- A sound all-layer accept needs correlated propagation through the nonlinearities: zonotopes (DeepZ /
  DeepPoly style, with error symbols for the 24 · T · 1536 · 16 rounding terms) or a Lipschitz/Taylor
  model per layer. It stays open. The first-order estimate puts the true threshold at about 17–18 bits,
  so a tight method should close it within one or two bits of the refutations; that is a conjecture.

**Reproduce** (one witness, about 2.5 min):

```sh
python3 research/scripts/mamba_allayer_replay.py MODEL_DIR \
  research/context-certificate/mamba-130m/allayer/france/witness-f16-k253.npz \
  --ids 510 5347 273 6181 310 --bits 16 --target 275 --rival 253
```

## Evidence

| Kind | Item |
| --- | --- |
| Lean theorem | `FujimotoOrigami/ContextCertificate.lean`: `faithful_error`, `run_split`, `run_errors`, `margin_lower`, `width_attained`, `accept_of_check`, `replay_faithful`, `refuse_of_replay`; axioms audited (`context_certificate_axioms.lean`) |
| Kernel controls | `context_certificate_controls.lean`: check true at f = 3, false at f = 0, 1, 2; f = 0 flip replay; the charter's x ↦ R(x/2 + 1/4) counterexample keeps 0 and 1 apart for 8 steps |
| Executable | `context_certificate.py` (producer, Lean export only for accept/refuse); `check_context_certificate.py` (independent: backward-recurrence gains, its own tie rule, its own replay) |
| SSM executables | `mamba_reference.py` (extraction), `context_certificate_ssm.py`, `check_context_certificate_ssm.py`; the independent checker confirmed every committed f = 7, 8, 9 and 20 report |
| All-layer executables | `mamba_allayer_search.py` (witness search, first-order widths), `mamba_allayer_replay.py` (Arb ball replay, the only trusted step) |
| SSM tests | `test_context_certificate_ssm.py`: exhaustive soundness on tiny diagonal SSMs, a screen that never wrongly clears, exact width agreement with the general certificate for constant Ābar, checker tamper controls; a mutated κ recurrence fails two tests |
| Tests | `test_context_certificate.py`: 400 seeded random instances against exhaustive enumeration (accept ⇒ no flip, refuse ⇒ flip, lower ≤ truth ≤ realised, correlated ≤ interval width); pinned ladder; tamper controls (substituted weight, omitted or reordered steps, non-faithful witness entry, flipped witness bit, forged accept, forged bound, stale source, cross-instance, duplicate or missing rivals, unknown keys) |

## Obligation ledger (2026-12-17)

| Item | State |
| --- | --- |
| Faithful fixed-point semantics, affine recurrence, exact readout | checked (Lean + independent replay) |
| Correlated-width soundness and box sharpness | proved |
| Three-way decision with replayed witnesses | checked; Lean witnesses for accept and refuse |
| Floating-point formats (bf16, Q4_K block scales), overflow | open |
| Lean statement binding tokens and embedding (currently the drive b is bound only by the instance hash) | open; for Mamba the extraction step is declared and uncertified |
| Time-varying transitions (selective SSMs) | proved (`acceptT`); diagonal κ factorisation is tested (exhaustive, and agreement with the general certificate), not proved |
| Float screen | sound by γ_n accounting; tested never to clear a rival that exact arithmetic does not; not formalised |
| Tighter enclosure using lattice structure of eₛ (closes "box loose" cases) | open |
| Stronger witness search (closes "missed flip" cases) | open |
| Public weights instance | done for Mamba-130m's last-layer state (3 prompts) |
| All-layer rounding | refutation rigorous by Arb replay (France f ≤ 16, origami f ≤ 15, fib f ≤ 16); sound accept open: box propagation vacuous, needs zonotope/Taylor-model propagation |
| Per-step precision Pareto (obligation 5) | open; the semantics already allows a per-step fₜ |
| Softmax (obligation 6) | refused by construction |

## Boundary

A certificate covers the literal instance, the faithful-rounding relation and exact readout. It says nothing about a kernel whose rounding is not faithful (such as fused or reassociated accumulation with intermediate rounding), other inputs, or the real-valued model. Prior art (interval bound propagation, CROWN, DeepT) bounds real perturbations. The differentiators claimed here are exact lattice semantics, a sharp correlated width and a kernel-checked three-way decision. A literature comparison is still owed before any novelty claim.
