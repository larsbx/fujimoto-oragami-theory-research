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

**Accepting by zonotope propagation** (`mamba_zonotope.py`). The semantics is the same real-valued
model, with every layer's state perturbed by any |e| < ε at every step. That covers every faithful
rounding. Every value is a zonotope c + Gε + diag(r)η: ε are shared symbols, η are private to one
element.
- **Linear maps** act exactly on (c, G).
- **Elementwise nonlinearities** are linearised at the centre. The Taylor remainder
  ½·sup|φ''|·ρ² goes to r (silu ≤ ½, softplus ≤ ¼, rsqrt on [max(c − ρ, ε_norm), ·]).
- **The selective scan** is linearised as a whole.
  - Its first-order part keeps the shared generators exactly.
  - Its second-order remainder (exp curvature, (Ã − A)·d, δv·δB, δC·d) is bounded by an interval
    recurrence.
  - exp(AΔ̃) is bounded through max(Δ − ρ, 0), because trained |A| reaches about 10⁴.
  - Rounding errors are boxed per (t, c).
- **The decision** is linear: the final RMSNorm is a positive scale, so each rival's bound is
  (L_j − L_k)·(g ⊙ x_T) over the zonotope.
- **Floating point** is accounted for by adding TAU·Σ|terms| (TAU = 2⁻³⁶) to every operation, as in
  the float screen. This assumes NumPy's exp/log1p/sqrt are accurate to 2¹³ ulp. It is sound by
  accounting and tested, not formalised.

What made it work, each step found by measuring growth per layer:

| Variant | Residual radius growth per layer |
| --- | --- |
| interval boxes | vacuous by layer 4 at ε = 2⁻⁴⁰ |
| zonotope + order reduction to K generators (ℓ1, Girard or PCA boxing) | ×3–10 even at ε = 2⁻⁴⁰, because reduction destroys correlation |
| no reduction: keep all 7,680 · 24 generators, float32 storage, two passes per layer | roughly additive at first order |
| + lift private radii to local generators before in_proj and after x_proj; box local generators per (t, c) before out_proj | removes the ×10 per-projection amplification of second-order terms (boxed radii through \|W\|); stable through 24 layers at ε = 2⁻²⁴ |
| same without the in_proj lift | diverges by layer 8 at ε = 2⁻²⁴ |
| lifting before x_proj instead of after | 6% tighter at layer 8, but T·1536 local columns on 1536-wide tensors: O(T²) memory, 11.6 GB at T = 7 |

Without reduction the generator part of a layer is its nominal Jacobian applied column by column.
Each layer therefore runs twice:
1. column chunks in "record" mode, accumulating Σ|G| per node;
2. once in "replay" mode, computing private radii and remainders from those sums.

The cost is about 1 h and 5 GB at T = 5. The float32 generator buffer is 24·T²·1536·768·4 bytes, so 5.5 GB at T = 7 and
11.3 GB at T = 10. The fib prompt (T = 10) does not fit this 15 GB machine.

**Results.**

| Prompt (T) | Lift | Diverges or stalls | Accepted at | Worst rival bound |
| --- | --- | --- | --- | --- |
| France → " in" (5) | x_proj input | f = 22 (inf at layer 13), f = 23 (×2 per layer from layer 11) | **f = 24**: all 50,279 rivals (50,176 by box screen, 103 exact) | +0.231 screen (rival 3052, centre 72.2); exact on the current code: **+4.09** (rival 253 " the", centre 4.19), all 202 exact checks pass |
| France (5) | x_proj output | f = 24: ≈ 60% looser by layer 16 (run stopped by a machine restart) | — | — |
| Origami → " creating" (7) | x_proj output | f = 24 (×2 per layer from layer 12; stopped) | **f = 27**: all rivals by box screen | +9.59 (rival 2403, centre 10.36) |
| fib → " fib" (10) | — | not run: the generator buffer alone is 11.3 GB | — | — |

Brackets with every layer's state rounded, refutation (Arb replay) vs accept (zonotope):
- France: **(16, 24]**, i.e. provably flippable at 16 fractional bits, provably robust at 24;
- origami: **(15, 27]**. The accept at 27 has a wide margin (+9.6 of 10.4), so a lower f likely
  passes too; each run takes about 4 h at T = 7, so it was not bisected.

**Where the gap comes from** (France, f = 24; the diagnostics are in the scratch scripts, not CI).

1. *Not first order.* An unsound run with every remainder removed gives margin spreads within 13%
   of the exact linear widths from autograd (rival 3052: 0.0649 against 0.0576; " the": 0.0495
   against 0.0439). Boxing rounding errors per (t, c) and keeping all generators costs almost nothing.
2. *Second-order remainders, boxed per element.* Each lifted column's contribution to the margin is
   linear in its private radius r_y[t, c], which splits the exact spread by source:

   | Rival | rounding | scan remainder | scan private | gate silu | y·silu(g) | boxed local generators | total |
   | --- | --- | --- | --- | --- | --- | --- | --- |
   | 671 | 0.056 | 0.020 | 0.008 | 0.009 | 0.030 | 0.395 | 0.518 |
   | 253 " the" | 0.049 | 0.015 | 0.006 | 0.006 | 0.022 | 0.274 | 0.373 |

   The local generators carry the RMSNorm and conv-silu remainders lifted at in_proj and x_proj.
3. *The reported worst bound was a screen value.* The exact bounds at f = 24 are far from marginal:
   rival 671 is about +37.1 (screen +0.217) and " the" is +3.82 (+4.09 on the final code, the exact
   worst over all rivals; `allayer/france/zonotope-f24-exact.json`). `certify` now always bounds the
   200 lowest screened rivals exactly. What fails below 24 bits is the radius diverging, not the margin.

Two sound refinements followed from this.
- **Local curvature intervals** for silu'' and softplus'' on [c − ρ, c + ρ] replace the global ½
  and ¼. At the typical dt pre-activation of −5, softplus'' ≈ 0.0066.
- **A rank-one RMSNorm scale.** inv is one scalar per step, so its radius is lifted before x·inv and
  stays one symbol instead of 768 boxes |x_i|·r_inv. Those boxes cost most on the outlier coordinates
  (|x_i| up to about 800).

Together they shrink the f = 24 spreads by about 1.5–2× and the f = 22 radius at layer 7 from
1.07·10⁻² to 7.2·10⁻³ (pure first-order scaling: 6.4·10⁻³). f = 22 still diverges from layer 11.
There the private radii are ≤ 3·10⁻³ against generators of about 2·10⁻², yet the residual radius at
layer 12 is 0.15 against about 0.014 for first order. The generators have become mostly lifted
second-order mass from many small, comparable sources: δx² in RMSNorm, products, scan, gate.

**Next lever: second order in the margin direction.** Per-element boxing charges every one of the
roughly 10⁴ remainders per node at its own worst vertex simultaneously, and in the margin they add
without cancellation. The actual second-order term is a quadratic form εᵀQε in the shared symbols.
Bounding it in the margin direction, with adjoint sensitivities and a spectral or sign-split bound on
Q, could recover cancellation of order √(#elements). This is a separate project. It needs a rigorous
upper bound on ‖D·G‖₂ for 7680 × 184k matrices (Hölder and Frobenius bounds give nothing back), and
is not attempted here.

**Soundness evidence** (`test_mamba_zonotope.py`, NumPy only, in CI):
- Every sampled point lies inside the enclosure. Shared ε and private η are pushed to vertices,
  state errors are taken at ±ε(1 − 2⁻³⁰) and at floor/ceil.
- This is checked for each primitive, the scan, a layer with purely private input, and full tiny
  3-layer models at ε from 2⁻⁷ to 2⁻²⁰.
- Two-pass results equal one-pass results for chunk sizes 1, 6 and 10⁶.
- Removing any one of these terms breaks a test: the Taylor remainder, the product remainder, the
  rounding box, the scan remainder, the exp curvature, (Ã − A)·d, δv·δB, C's private radius, the
  replayed generator sums, Δ's recorded sums, the lift, or the local box.
- Only the floating-point slack terms (TAU, and the float32 storage loss) survive mutation. They sit
  far below sampling resolution.

**Reproduce.** Zonotope accepts (France about 1 h and 5 GB; origami about 4 h and 7 GB):

```sh
python3 research/scripts/mamba_zonotope.py MODEL_DIR --ids 510 5347 273 6181 310 --target 275 --bits 24 --lift-xproj-input
python3 research/scripts/mamba_zonotope.py MODEL_DIR --ids 3980 304 7588 310 253 1445 273 --target 6153 --bits 27
```

Replay one witness (about 2.5 min):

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
| All-layer executables | `mamba_allayer_search.py` (witness search, first-order widths), `mamba_allayer_replay.py` (Arb ball replay, trusted for refutation), `mamba_zonotope.py` (zonotope accept) |
| All-layer tests | `test_mamba_zonotope.py`: enclosure of vertex-sampled points for every primitive, the scan, a private-input layer and tiny full models; two-pass = one-pass; every soundness term mutation-killed |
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
| All-layer rounding | refutation rigorous by Arb replay (France f ≤ 16, origami f ≤ 15, fib f ≤ 16); accept by zonotope propagation at f = 24 (France) and 27 (origami); fib (T = 10) exceeds memory |
| Per-step precision Pareto (obligation 5) | open; the semantics already allows a per-step fₜ |
| Softmax (obligation 6) | refused by construction |

## Boundary

A certificate covers the literal instance, the faithful-rounding relation and exact readout. It says nothing about a kernel whose rounding is not faithful (such as fused or reassociated accumulation with intermediate rounding), other inputs, or the real-valued model. Prior art (interval bound propagation, CROWN, DeepT) bounds real perturbations. The differentiators claimed here are exact lattice semantics, a sharp correlated width and a kernel-checked three-way decision. A literature comparison is still owed before any novelty claim.
