# Normalizing Fujimoto's approximations in a finite regime

**Question.** Fujimoto gives three kinds of approximation: the convergent method (漸近法), the side-division angles (辺分割法), and, newly, the fold chain. Each is a statement about a limit. A folder only ever makes finitely many folds. What does each method guarantee after exactly *N* folds, and how do the methods compare once they are measured on a common scale?

**Common scale.** We measure each method by its error after a given number of folds, and summarize it in **bits per fold**:

  β = −log₂(error ratio per round) / (folds per round)

## 1. Normal form

A *fold program* lays one end of the strip onto the newest mark, over and over. Write `A` for folding the 0-end and `B` for the 1-end.

**Theorem (`run_normal`).** A program `w` of length `L` acts as y ↦ (N_w + y)/2^L, where N_w < 2^L. Here N_w is the number whose binary digits are the folds read from last to first, with B = 1.

**Consequences, all proved.**

| Statement | Lean |
| --- | --- |
| L folds from an edge reach exactly the marks N/2^L | `exists_program`, `run_zero` |
| Repeating a cycle converges to N_w/(2^L − 1). The error is multiplied by 2^(−L) per cycle, so β = 1 exactly | `cycle_error` |
| Every p/q ∈ [0,1] with q odd is the limit of a cycle of length φ(q) (Euler's totient) | `odd_denominator_complete` |
| A cycle with limit p/q in lowest terms has q ∣ 2^L − 1, so L is a multiple of ord_q(2) | `cycle_length_dvd` |
| Fujimoto's thirds round is the binary cycle `AB` | `thirds_is_binary` |
| The binary fifths cycle `AABB` has limit 4/5 | `fifths_binary` |

### 1b. Midpoint programs (`MidpointFolds.lean`)

Now allow each crease to be the midpoint of *any* two marks: the ends, the guess, or earlier creases. Fujimoto's fifths round (p. 55) is such a program, since one of its folds lays a mark onto a mark. A construction is a tree of midpoints, and its **depth** is at most the number of folds made (`depth_le_card`).

| Statement | Lean |
| --- | --- |
| A mark of depth d is y ↦ (c·y + N)/2^d with c + N ≤ 2^d | `eval_normal` |
| Conversely, every such map is realized at depth ≤ d | `realize` |
| So c + N ≤ 2^d is exactly the constructibility condition | `midpoint_iff` |
| **Binary is optimal:** a guess-dependent round of depth d contracts the error by c/2^d ≥ 2^(−d), with equality iff c = 1 | `rate_ge`, `binary_mark` |
| **Rate/length trade-off:** every p/q with q < 2^d is the limit of a depth-d round with contraction 1 − q/2^d | `cycle_complete` |
| Fujimoto's fifths round is (3y + 4)/8: the case q = 5, d = 3 | `fujimotoFifths_eval`, `fujimotoFifths_eq_fifthsRound` |

So the finite regime has two extremes:
- **Binary cycles** contract at the optimal 1 bit per fold, but their length is forced to a multiple of ord_q(2).
- **Midpoint rounds** reach any denominator q < 2^d within depth d, at the slower rate 1 − q/2^d.

Fujimoto's fifths round sits on the second branch: 3 folds at 3/8 per round, against 4 folds at 1/16 for `AABB`. Over 12 folds the binary cycle is 81× sharper (`fifths_comparison`).

## 2. The fold chain: a Möbius regime

The division methods realise φ(a) = 1/(1+a). This map is Möbius, not affine, so it falls outside §1.

| Statement | Lean |
| --- | --- |
| φⁿ(0) = Fₙ/Fₙ₊₁ | `phi_iterate_zero` |
| φ(x) − g = −g(x − g)/(1 + x) with g = (√5−1)/2, so the marks alternate sides of g | `phi_sub_golden`, `phi_alternates` |
| \|φⁿ(x) − g\| ≤ gⁿ\|x − g\| for every x ≥ 0 | `phi_iterate_error` |
| \|Fₙ/Fₙ₊₁ − g\| ≤ gⁿ⁺¹ | `fib_ratio_error` |
| Convergence to g from every a₀ ≥ 0 | `phi_tendsto` |

The guaranteed rate is β ≥ −log₂ g ≈ 0.69 bits per chain step. This undercounts the paper cost, because one chain step is a whole division construction, not a single fold.

### 2b. The exact regime (`ExactRegime.lean`)

A single division construction on a mark a gives *both* coordinates of the crossing point, 1/(1+a) and a/(1+a) (`phiReach_step_is_innerPoint`). Starting from the full edge, these two moves form a binary tree, and its parent map is the subtractive Euclidean algorithm.

| Statement | Lean |
| --- | --- |
| Every reduced p/q ∈ (0,1] is reached **exactly** in at most q − 1 constructions | `phiReach_of_coprime` |
| Everything reached lies in (0,1] | `phiReach_mem` |
| 1 → 1/2 → 1/3: thirds in two constructions | `phiReach_third` |

Midpoint folds reach only dyadic marks exactly; division folds reach every rational. The cost of the three regimes for 1/q (computed):

| p/q | division constructions (exact) | binary cycle length L (limit; ratio 2^(−L) per cycle) | midpoint depth d (limit; ratio per round) |
| --- | --- | --- | --- |
| 1/3 | 2 | 2 | 2 (1/4) |
| 1/5 | 4 | 4 | 3 (3/8) |
| 1/6 | 5 | 2, then 1 halving | 3 (2/8) |
| 1/7 | 6 | 3 | 3 (1/8) |
| 1/9 | 8 | 6 | 4 (7/16) |
| 1/11 | 10 | 10 | 4 (5/16) |
| 1/13 | 12 | 12 | 4 (3/16) |

1/q is the worst case of the q − 1 bound. Mixing halving with division is much cheaper: 1/4 → 4/5 → 1/5 takes 2 halvings and 1 construction. That is Fujimoto's own usage on p. 53.

## 3. Angle approximations: a fixed-resolution regime

### Side division (pp. 45–46)

The side-division method spends k folds to reach the point f_k = ½ + 2^(−k). The angle it produces has tan = f_k/(1 − f_k). Each polygon uses one fixed k, so nothing converges. The finite-regime content is the size of the error at that k.

| Polygon | Folds | Fold angle | Ideal | Sign | Size |
| --- | --- | --- | --- | --- | --- |
| octagon | 1 | 45° | 45° | exact (`side_points`) | 0 |
| pentagon | 2 | arctan 3 ≈ 71.57° | 72° | under (`pentagon_angle`) | < 0.5° (`pentagon_error`) |
| hexagon | 3 | arctan 5/3 ≈ 59.04° | 60° | under (`hexagon_angle`) | < 1° (`hexagon_error`) |
| heptagon | 4 | arctan 9/7 ≈ 52.13° | 51.43° | over (`heptagon_angle`) | < 0.75° (`heptagon_error`) |

All of these are proved in ℝ with no trigonometric hypotheses. The minimal polynomials of cos 2π/5 and cos 2π/7 are derived inside the proofs. The sizes come from arctan T − arctan x = arctan((T − x)/(1 + Tx)), arctan u ≤ u, and π > 3.14.

### The 22.5°-line method (pp. 39–43; `LineMethod.lean`, `LineMethodSigns.lean`)

Lines through O at 22.5° steps, pivot ウ, fold イ onto line n to land at I' = (p, q). Then the half central angle is ∠DOC = arctan(p/q), the slope of the first crease (`line_method`).

| Line | Polygon | 2∠DOC | Ideal | Status |
| --- | --- | --- | --- | --- |
| 6 | hexagon | 60° | 60° | exact (`line_six`) |
| 8 | octagon | 45° | 45° | exact; lands on the octagon's corner cut (`line_eight`) |
| 5 | pentagon | ≈ 71.71° (Fujimoto: 35.85° × 2) | 72° | under (`line_five_under`) |
| 7 | heptagon | ≈ 51.80° | 51.43° | over (`line_seven_over`) |

The 22.5°-line method is more accurate than side division for the pentagon (0.29° against 0.43° off) and for the heptagon (0.37° against 0.70° off), and both methods are exact for the octagon.

## 4. The windmill questions (p. 4)

Figures 6–7 of the windmill are the line-6 construction. Figure 6 folds B onto the vertical centre line with the crease through C, and that crease meets BD at E. Figure 7 folds B onto E, creasing FG.

| Question | Answer | Lean |
| --- | --- | --- |
| (a) ∠ECB | 30° (tan = 1/√3) | `windmill_a` |
| (b) ∠EOG | 30°, with O, E, G, C on the circle with diameter EC (the hint) | `windmill_b` |
| (c) BG for side a | (√3 − 1)/2 · a ≈ 0.366a, the first vertex of the largest hexagon | `windmill_c`, `hex_inscribed` |

## 5. Open obligations

1. **Mixed exact cost.** Find the minimal number of constructions (halvings plus divisions) that reach p/q exactly.
   - *Conjecture:* it is governed by the continued fraction of p/q, with each halving shortcutting a run of identical partial quotients.
   - The pure-division count is the subtractive-Euclid length Σaᵢ − 1. Only the bound q − 1 is proved so far.
2. **Physical fold cost.** Assign each construction its paper folds (the 45°-line method takes about 3) to put §2b and §1 on one scale.
3. **Rectangle methods (pp. 48–51).** The 5-, 7-, 10- and 11-gons from rectangles, and the nonagon (p. 44, sin θ = 1/3).
4. **Degree bounds for the 22.5° line method.** The signs are proved; sizes in degrees would follow the §3 pattern.

## Reproducing

```sh
lake exe cache get && lake build
```

All statements above, except those in §5 and the values marked computed or ≈, are theorems in `FujimotoOrigami/`. None uses `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.
