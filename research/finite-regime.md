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

### 2c. The exact cost (`ExactCost.lean`)

| Statement | Lean |
| --- | --- |
| The number of division constructions that reach a mark is unique | `phiReach_unique` |
| It equals the subtractive-Euclid length of (p, q) | `phiReach_subLen`, `phiReach_count` |
| That length is Σaᵢ − 1, the sum of the partial quotients of q/p minus one | `subLen_add_one` |
| So 1/q costs exactly q − 1 division constructions | `phiReach_unit_iff` |
| With halving allowed, 1/q is reached in `chainCost q` steps: halve for each binary digit after the first, divide for each further 1 | `mixReach_unit` |
| `chainCost q ≤ 2k` when q < 2^(k+1) | `chainCost_le` |
| Any mixed construction in n steps has denominator ≤ 2ⁿ, so 1/q needs at least log₂ q steps | `mixReach_den`, `mixReach_unit_lower` |
| Paper cost with division = d folds and halving = h folds is at most h·⌊log₂ q⌋ + d·(popcount q − 1) | `costReach_unit`, `foldCost_one_one` |

So for 1/q, division alone costs exactly q − 1 constructions, while halving plus division costs between log₂ q and 2 log₂ q steps: an exponential gap. With Fujimoto's 45°-line method (d = 3), the paper cost of 1/q is at most ⌊log₂ q⌋ + 3(popcount q − 1) folds.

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

Sizes (`LineMethodDegrees.lean`): line 5 is off by less than 0.3° (`line_five_error`) and line 7 by less than 0.4° (`line_seven_error`), both in the central angle.

The 22.5°-line method is more accurate than side division for the pentagon (0.29° against 0.43° off) and for the heptagon (0.37° against 0.70° off), and both methods are exact for the octagon.

### Polygons from rectangles (pp. 48–51) and the nonagon (p. 44; `RectangleMethods.lean`)

Almost all of these end by folding the corner (0,0) onto a point (w, d) of the right edge. The angle at the crease's foot is then 2·arctan(d/w) (`corner_fold`), so each construction reduces to one value of d/w.

| Page | Polygon | Paper | Fold angle | Fujimoto | Ideal | Sign proved |
| --- | --- | --- | --- | --- | --- | --- |
| 48 | pentagon | 1:√2 | 2 arctan(½ − √2/8) | 35.82° | 36° | under (`pentagon_rect`) |
| 50 | heptagon | 2:1 | 2 arctan(√5 − 2) = arctan ½ | 26.57° | 25.71° | over (`heptagon_rect`) |
| 50 | nonagon | 1:√2 | 2 arctan(√2/8) | 20.05° | 20° | over (`nonagon_rect`) |
| 51 | decagon | 1:√2 | ½ arctan(1/√2) | 17.63° | 18° | under (`decagon_rect`) |
| 51 | 11-gon | 2:1 | 2 arctan(√3/12) | 16.43° | 16.36° | over (`hendecagon_rect`) |
| 44 | nonagon | square | (π − arcsin ⅓)/8 | 20.07° | 20° | over (`nonagon_square`) |
| 48 | pentagon | strip edge | arctan(1/√2) | 35.26° | 36° | under (`edge_pentagon_angle`) |
| 49 | hexagon | strip (centre or edge) | 60° | exact | 60° | exact (`strip_hexagon`) |

The strip-edge pentagon (p. 48, second method) folds B = (−√2, 1) onto the bottom edge, which lands it at (−√3, 0). The crease meets the centre line at D = (−(√2+√3)/2, ½). Folding ウ onto D creases through F = (−√3/2, 0), and from F the point D sits at (−√2/2, ½) (`edge_pentagon_D`, `edge_pentagon_F`). Its angle arctan(1/√2) is the same angle that the decagon on p. 51 halves.

On p. 44, Fujimoto's ∠DGE = 19.47° is exactly arcsin ⅓: G is the centre O, and sin∠DOE = ⅓ (`nonagon_square`).

## 4. The windmill questions (p. 4)

Figures 6–7 of the windmill are the line-6 construction. Figure 6 folds B onto the vertical centre line with the crease through C, and that crease meets BD at E. Figure 7 folds B onto E, creasing FG.

| Question | Answer | Lean |
| --- | --- | --- |
| (a) ∠ECB | 30° (tan = 1/√3) | `windmill_a` |
| (b) ∠EOG | 30°, with O, E, G, C on the circle with diameter EC (the hint) | `windmill_b` |
| (c) BG for side a | (√3 − 1)/2 · a ≈ 0.366a, the first vertex of the largest hexagon | `windmill_c`, `hex_inscribed` |

## 5. Open obligations

Every construction in the booklet's foundations chapters is now formalized. One question remains open.

**Exact mixed optimum.**
- *Conjecture:* the fewest halving and division steps that reach 1/q is exactly ⌊log₂ q⌋ + popcount(q) − 1 = `chainCost q`.
- Proved:
  - the upper bound `chainCost q` (`mixReach_unit`);
  - the lower bound log₂ q (`mixReach_unit_lower`);
  - the conjecture itself whenever q has at most two 1 bits (`mix_optimal_two_pow`, `mix_optimal_two_bits`).
- Checked: exhaustive backward search (`research/scripts/mixed_cost_check.py`) finds no counterexample for q ≤ 1024.

Structure of the problem, for a proof:
- Working backwards, a canonical mark a/b has two parents, 2a/b and a/(b − a).
- For odd b the first parent stays at denominator b and moves the numerator along the orbit a ↦ ±2a (mod b). So a path that avoids the binary strategy first walks that doubling orbit, then drops to the denominator b − a.
- A proof needs a lower bound that charges for this walk. Every potential of the form ℓ(b) − g(a) fails: the local inequalities have positive cycles. So the bound must depend on a and b jointly.

## 6. Next open questions

Each question below follows from a result above. Each lists the evidence so far and the statement a proof would target.

### A. Cost of fractions

**A1. Proof of the unit-fraction optimum.** Show that the fewest halving and division steps to 1/q is exactly `chainCost q`.
- *Evidence:* no counterexample for q ≤ 1024; proved when q has at most two 1 bits (§5).
- *Target:* `IsLeast {n | MixReach (1/q) n} (chainCost q)` for all q ≥ 1.
- *Obstacle:* backward paths that walk the doubling orbit a ↦ ±2a (mod q) before dropping the denominator. A proof needs a potential that depends on numerator and denominator jointly.

**A2. The worst numerator.** For a fixed denominator, 1/q is *not* the hardest fraction.
- *Evidence:* 2/(2^k + 1) costs exactly 2k − 1 for k = 2, …, 9, against k + 1 for 1/(2^k + 1).
- *Conjecture:* every reduced p/q is reached in at most 2⌊log₂ q⌋ mixed steps.
  - No counterexample for q < 300 (`mixed_cost_check.py --worst`).
  - The bound is attained for 64 of those q.
- *Target:* an O(log q) constructive algorithm for every p/q, with a matching lower bound. This would be a binary analogue of Euclid's algorithm.

**A3. Closed form for general p/q.** Find a formula for the exact mixed cost of p/q. A2 suggests it depends on p jointly with q, not on q alone.

### B. Folding under a budget

**B1. Approximation from a guess.**
- Starting from an eyeball guess with error ε, a binary cycle gains exactly one bit per fold (`cycle_error`), but only for cycle lengths L with q ∣ 2^L − 1 (`cycle_length_dvd`).
- Midpoint rounds of depth d < L converge more slowly: the error shrinks by a factor 1 − q/2^d per round (`cycle_complete`).
- *Question:* for target p/q, guess error ε and fold budget N, what is the smallest achievable final error, over programs mixing midpoint rounds and exact division steps?
- *Target:* a closed form, or a dynamic program whose optimality is proved.

**B2. Angles under a budget.** Every construction in §3 produces an angle 2·arctan(t), where t is some reachable fraction. By §2b every rational t is reachable exactly.
- *Question:* how fast can the error |2·arctan(t) − π/n| decay in the number of folds used to construct t?
- *Expectation:* geometric decay, as for fractions. The constant is open.

### C. Beyond affine maps

**C1. Other Möbius folds.** The division map φ(a) = 1/(1+a) is one Möbius map; Haga-type folds give others.
- *Question:* which subgroups of PGL₂(ℤ) do Fujimoto's and Haga's constructions generate?
- *Question:* which quadratic irrationals are attracting fixed points of fold chains, as the golden section is for φ?
- *Target:* a classification analogous to `odd_denominator_complete`.

### D. The twist folds themselves (`Twist.lean`)

The basic pattern (p. 6) is two concentric regular n-gons with radius ratio r (OB : OA). It has radial pleats B_kA_k and pleats B_kD_{k−1}, where D_k marks the outer edge at the same fraction r.

**Proved:**
- Every pleat is a parallelogram, for every r (`twist_parallelogram`).
- **Local flat-foldability (Kawasaki):** at every inner vertex, reflecting in the four creases in cyclic order returns every point to itself. This holds for every n ≥ 3 and every ratio r, since the crease directions are 1, ω − 1, ω̄ − 1 and ω̄ with |ω| = 1 (`twist_vertex_flat`, `twist_directions_scale`). For the hexagon the sector angles are 120°, 120°, 60°, 60° (`hexagon_twist_flat`).
  - This explains why Fujimoto's ½, ⅓ and ¼ patterns all fold: the ratio never enters the vertex condition.
- The ⅓ pattern's construction on p. 9 is exact: IE : Iア = 1 : 3 (`third_pattern`).

**Folded state, Maekawa and the shift law** (`TwistFolding.lean`):
- **Model.** A vertex is folded flat by laying its sectors alternately face up and face down along a line of directions. A layer order is valid when no crease passes through a layer covering its folded position. This is the standard cross-section model of a single flat-folded vertex.
- **Valid folded state for every n ≥ 3** (`twist_folded_state`). At an inner vertex the sectors are, in order:
  - the pleat parallelogram, π/2 + π/n;
  - the inner polygon, π − 2π/n;
  - the next pleat, π/2 − π/n;
  - the triangle, 2π/n.

  Stacking them inner polygon, next pleat, triangle, pleat (bottom to top) is a valid layer order (order A below). For the hexagon two creases share a folded position; validity includes that their layer pairs do not cross.
- **Mountain/valley and Maekawa** (`twist_mv`, `twist_maekawa`). The layer order forces the radial pleat and both inner-polygon edges to be mountains and the other pleat a valley. So #M − #V = 2; the mirror twist has the opposite chirality and gives −2.
- **Shift law** (`pleat_width`, with `twist_directions_scale`).
  - Every pleat is a strip of width r · sin(2π/n).
  - The folded state above does not depend on r at all.
  - So the ratio OB : OA only scales the centre polygon (radius r) and the pleat width. The folded geometry, including the rotation of the centre, is the same for ½, ⅓, ¼ and every other ratio.

**Every pleat direction: the ずれ variants** (`twist_vertex_flat_gen`, `TwistFolding.lean`). Fujimoto's "¼ ずれ" twist (p. 14; OF : Oア = 1 : 4) has pleats perpendicular to the outer edges and the inner hexagon turned against them. In the inner polygon's frame the pleat leaving B_k has some direction δ, and the one leaving B_{k+1} for the same pleat is ω̄δ rotated by ω, i.e. parallel (`pleat_parallel`). Let β = arg((ω − 1)/δ) be the sector angle between the pleat and the inner edge; the basic pattern is β = π/2 + π/n.
- **Kawasaki for every δ** (`twist_vertex_flat_gen`). The rotations (ω̄δ)/(ωδ̄) · δ̄/δ = ω̄² and ((ω − 1)/(ω̄ − 1))² = ω² cancel. Sector angles β, π − 2θ, π − β, 2θ (θ = π/n; `sector_angles`).
- **Three layer orders, each valid on an exact range** (`flat_A_iff`, `flat_B_iff`, `flat_C_iff`):

  | order (bottom → top) | valid iff | M/V on b, c, d, a | odd crease |
  |---|---|---|---|
  | A: polygon, pleat k−1, wedge, pleat k | β ≥ 2θ | M M V M | d |
  | B: polygon, pleat k, wedge, pleat k−1 | β ≤ π − 2θ | M M M V | a |
  | C: pleat k, polygon, pleat k−1, wedge | β ≥ π − 2θ | V M V V | c |

  B ∪ C covers every β, so **every twist vertex folds flat, for every n and every pleat angle** (`twist_flat_every_pleat`). The odd crease always bounds the smallest sector, in agreement with Hull's theorem on degree-4 vertices.
- **Classification of folded states** (`flat_classification`, `flat_D_iff`). With positive sector angles, the vertex folds flat **iff** the layer order is A, B, C or D, or one of their reversals (paper turned over), on that order's range. D (bottom → top: pleat k−1, polygon, pleat k, wedge) is valid iff β ≤ 2θ, with assignment M V V V (odd crease b). The proof checks all 24 orders in each of the nine regions cut out by β ≶ 2θ and β ≶ π − 2θ, matching the enumeration in `research/scripts/twist_layer_orders.py`.
- **Maekawa for every folded state** (`flat_maekawa`), now a corollary: each of the eight orders has a 3 : 1 assignment, so #M − #V = ±2.
- **Shift law, every δ** (`pleat_width_gen`). Pleat k is a strip with |δ| · width = r · Im(δ̄(ω − 1)), independent of k; the folded state depends on θ and β only. For pleats perpendicular to the outer edges, with the inner polygon turned by e^{iφ}, δ = −i(ω − 1)e^{−iφ}, so δ̄(ω − 1) = i e^{iφ} |ω − 1|²: β = π/2 + φ and width = r |ω − 1| cos φ (`perpendicular_pleat`).
- **Fujimoto's ずれ hexagon (p. 14) has the basic vertex** (`zure_radial`). In Fig. 1 the inner hexagon is pointy-top inside the flat-top outer one: turned by φ = π/6 = θ, its vertices facing the outer edge midpoints. With u² = ω, the perpendicular pleat direction is δ = −i(ω − 1)ū = 2 Im u > 0: radial, i.e. δ = 1 and β = π/2 + θ, the basic vertex. Width r |ω − 1| cos θ = r sin 2θ, the basic width. So the ずれ turns the outer polygon, not the vertex: the pleats meet the boundary at edge midpoints instead of corners. For the hexagon β = π/2 + θ = π − 2θ, the boundary where orders B and C meet and creases c, a share a folded position.

- **Gluing around the centre** (`TwistGluing.lean`). Neighbouring inner vertices share the inner edge B_kB_{k+1}: it is crease b at B_k and crease c at B_{k+1}, so a global state needs c(B_{k+1}) = b(B_k). The classification fixes (b, c) per order: A, B have b = c; C, D have b ≠ c.
  - For 2θ < β < π − 2θ only A, B occur: every inner-polygon edge has the same type (`edges_uniform`).
  - For π − 2θ < β < 2θ only C, D occur: the edge types alternate (`edges_alternate`).
  - **The vertices glue around an n-cycle iff not (π − 2θ < β < 2θ and n odd)** (`twist_gluable_iff`): uniform A, uniform B, or alternating C/C′ glue otherwise.
  - **Triangle-twist obstruction** (`triangle_twist_obstruction`). For n = 3 the alternating range is π/3 < β < 2π/3, so such triangle twists cannot fold flat (e.g. pleats perpendicular to the inner edges, β = π/2). There the inner triangle is the smallest sector at each vertex, so its two edges there must differ, and a triangle has an odd number of edges. For n ≥ 4 the range is empty and every β glues (`twist_gluable_of_le`). The enumeration (`twist_layer_orders.py`) agrees: only n = 3, β ∈ (60°, 120°) fails.

**Open:**
- **D1‴. Non-local overlaps.** Gluing settles every constraint between faces that meet at an inner vertex. A full global layer order must also order faces that overlap in the folded state without sharing a vertex. `research/scripts/twist_global.py` folds the whole crease pattern (P, n pleat strips, n wedges), then poses the standard layer constraints (transitivity, taco–tortilla, taco–taco) as SAT. **Computational evidence only, not yet formal:**
  - Basic pattern (outer polygon paper): satisfiable for n = 3, 4, 5, 6, 8 and r ∈ {0.2, 0.33, 0.5, 0.7}. The local orders found are mixtures of A/C (and B) with their reversals, as the gluing theorem allows.
  - Triangle, β = 90°: unsatisfiable, reproducing `triangle_twist_obstruction`.
  - **New, non-local:** hexagon on a disc of radius 1 is unsatisfiable for 60° < β < 120° when r ∈ {0.15, 0.3}, but satisfiable for r = 0.5 and at β = 60°, 120°. That range is exactly 2θ < β < π − 2θ, where all inner edges must share one type (`edges_uniform`); long pleats there appear to collide. Before stating this as a result: get an independent check (a second solver or explicit certificate), find the threshold in r/R, and explain the conflicting faces.
  - Robustness: GEOS's floating overlay can return an empty intersection for polygons sharing a vertex; the script snaps all overlays to a 1e-10 grid.
- **D3. Tessellation.** The [Spectre–Fujimoto extension](spectre-fujimoto.md) excludes the original single-port parallelogram topology and proves the abstract matching/period transfer. [D3.3b/D3.4](spectre-junctions.md) realizes the local ribbon/star geometry, finds the four-port transport obstruction, proves a neutral seven-port replacement, and independently checks local junctions and closed single-cell collar stacks. The symbolic tripod theorem excludes whole vertex layer blocks on a legal Γ–Θ(1) pair, even without monotone band ranks. Sector-interleaved or overlap-dependent intercell layering, filling the collar interiors, and complete-sheet foldability remain open. The D1‴ obligation above is not discharged by these results.

### E. Infrastructure

**E1. Rebase on Mathlib.** Restate `OnLine`, `d2` and `OnCrease` with Mathlib's `EuclideanGeometry`. Express each fold as a Huzita–Justin axiom application, and prove that every coordinate used lies in the field of origami-constructible numbers.

## Reproducing

```sh
lake exe cache get && lake build
```

All statements above, except the conjecture in §5 and the values marked computed or ≈, are theorems in `FujimotoOrigami/`. None uses `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.
