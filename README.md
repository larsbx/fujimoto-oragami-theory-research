# fujimoto-oragami-theory-research

Formal verification of the folding geometry in Shuzo Fujimoto's *Twist Origami I* (ねじり折り, reprinted 2007), in Lean 4 + Mathlib.

All results are stated over an arbitrary field of characteristic 0. Irrationals enter only as hypotheses `s ^ 2 = 2` / `s ^ 2 = 3`, so everything holds in ℝ and in any field that contains the relevant square root (e.g. the origami-constructible numbers).

## Contents

| Path | What |
| --- | --- |
| `FujimotoOrigami/TwistOrigami.lean` | The booklet's constructions: division methods, convergent method, √2 and √3 families, side division |
| `FujimotoOrigami/FoldChain.lean` | The fold chain: Fibonacci ratios, error law, and convergence to the golden section |
| `FujimotoOrigami/BinaryFolds.lean` | Finite-regime normal form of fold programs: reachability, cycle limits, odd-denominator completeness, cycle-length lower bound |
| `FujimotoOrigami/MidpointFolds.lean` | Midpoint folds: normal form, completeness, optimality of binary cycles, rate/length trade-off |
| `FujimotoOrigami/ExactRegime.lean` | Division folds reach every rational exactly, in at most q − 1 constructions |
| `FujimotoOrigami/ExactCost.lean` | Exact costs: division count = Σ partial quotients − 1; halving plus division costs Θ(log q) for 1/q |
| `FujimotoOrigami/ManufacturingCalibration.lean` | Conditional affine/midpoint perturbation envelopes and matched fifths budgets |
| `FujimotoOrigami/CalibrationBudget.lean` | Signed per-crease error profiles, unequal-allowance matched blocks, measurement uncertainty |
| `FujimotoOrigami/CalibrationProfiles.lean` | Sharp normalized residual boxes, physical-unit trajectory certificates and fixed-distance width floor |
| `FujimotoOrigami/CalibrationWidth.lean` | Exact correlated-width distance extrema and convergent fractional-target enclosures |
| `FujimotoOrigami/CalibrationWidthSpecial.lean` | Exact fractional maxima for the literal X5 and X7 programs |
| `FujimotoOrigami/CalibrationGeometry.lean` | Shared-mark sharpness, unequal-rectangle transfer and ideal angle bounds |
| `FujimotoOrigami/CalibrationSearch.lean` | Exact paid-indexed search semantics, flip involution, source evaluator equivalence and shortlex order |
| `FujimotoOrigami/CalibrationSearchCertificate.lean` | Kernel-checked catalogue closure, canonical witnesses, paid-layer recurrence, exact Pareto frontier and selection |
| `FujimotoOrigami/CalibrationSearchTolerance.lean` | Recheck selection under a changed tolerance without changing the proved state set or objectives |
| `FujimotoOrigami/CalibrationWidthRefinement.lean` | Nested attained-lower/universal-upper width enclosures and exact inverse-width sign subdivision |
| `FujimotoOrigami/CalibrationWidthActual.lean` | Real-valued attained objective semantics, exact-or-enclosed transfer, strict threshold convergence |
| `FujimotoOrigami/CalibrationWidthIntervalCatalogue.lean` | Interval cover completeness, exact retained Pareto frontier, robust optimal acceptance/refusal with unresolved competitors |
| `FujimotoOrigami/CalibrationWidthRefinementBinding.lean` | Lift the prior exact catalogue and safely rebind tolerance without re-enumeration |
| `FujimotoOrigami/ReferenceMarks.lean` | Source-bound mixed and paper-cost witnesses, legal division, rational certificates for real trajectories |
| `FujimotoOrigami/AngleErrors.lean` | The side-division angle errors proved in ℝ with no trigonometric hypotheses |
| `FujimotoOrigami/AngleDegrees.lean` | The same errors bounded in degrees |
| `FujimotoOrigami/LineMethod.lean` | The 22.5°-line method (pp. 39–43) and the windmill questions (p. 4) |
| `FujimotoOrigami/LineMethodSigns.lean` | Error signs of the 22.5°-line pentagon and heptagon |
| `FujimotoOrigami/LineMethodDegrees.lean` | The same errors bounded in degrees |
| `FujimotoOrigami/RectangleMethods.lean` | Polygons from rectangles (pp. 48–51) and the nonagon from a square (p. 44) |
| `FujimotoOrigami/StripMethods.lean` | The strip-edge pentagon (p. 48) and the strip hexagon (p. 49) |
| `FujimotoOrigami/Twist.lean` | The basic twist pattern (pp. 6–9): parallelogram pleats, local flat-foldability for every n and ratio, the exact ⅓ construction |
| `FujimotoOrigami/TwistFolding.lean` | The twist folded flat: classification of the layer orders at an inner vertex, Maekawa, and the shift law |
| `FujimotoOrigami/TwistGluing.lean` | Gluing the inner vertices along the inner-polygon edges; the triangle-twist obstruction |
| `FujimotoOrigami/TwistTessellation.lean` | Direct boundary matching and basic seam/junction obstructions |
| `FujimotoOrigami/SpectreHexagon.lean` | Nine marked hexagons, exact rational ports, intrinsic signature decoder, conditional period transfer |
| `FujimotoOrigami/SpectrePleatClosure.lean` | Single-port closure obstruction even for nonconcentric inner polygons |
| `FujimotoOrigami/SpectreBalancedPorts.lean` | Balanced multi-port directional signatures (abstract interface) |
| `FujimotoOrigami/SpectreSeam.lean` | Exact orthogonal ribbon affine maps and static layer checks |
| `FujimotoOrigami/SpectreCorner.lean` | Six-ray star geometry, local layers and M/V choices |
| `FujimotoOrigami/SpectreTransport.lean` | Closed-frame transport obstruction and neutral seven-port alphabet |
| `FujimotoOrigami/SpectreCollar.lean` | Neutral three-arm layer/terminal interface |
| `FujimotoOrigami/SpectreIntercell.lean` | Source-bound tripod obstruction to whole vertex layer blocks |
| `FujimotoOrigami/ContextCertificate.lean` | Faithful-rounding error transport (constant and time-varying transitions), sharp correlated width, kernel-checked accept/refuse for next-token decisions |
| `research/scripts/mixed_cost_check.py` | Exhaustive check of the mixed-cost conjecture and ideal minimum-count witness reconstruction |
| `research/scripts/calibration_selector.py` | Exact tolerance-aware bounded selector and Lean witness generation |
| `research/scripts/calibration_profiles.py` | Nonuniform width-aware bounded Pareto selector and ordinary Lean replay |
| `research/scripts/calibration_search_certificate.py` | Exact catalogue and Pareto proof export, independent full-map replay and modular ordinary Lean checking |
| `research/scripts/calibration_width.py` | Source-bound exact rational width reports, independent dimensional checking and Lean witnesses |
| `research/manufacturing-calibration-optimizer.md` | Continuation-preserving width-function catalogue, exact Pareto and rigorous unresolved enclosures |
| `research/scripts/calibration_width_refinement.py` | Adaptive rational enclosures and independently verified interval catalogue export |
| `research/manufacturing-calibration-refinement.md` | Certified adaptive maxima, interval-dominance coverage and three-way optimum decisions |
| `research/manufacturing-calibration-width.md` | Correlated-width extrema, geometric error transfer and sharper model comparison |
| `research/manufacturing-calibration-search.md` | Finite search completeness theorem and certificate/reproduction boundaries |
| `research/manufacturing-calibration-profiles.md` | Second calibration increment, dimension-aware selector and six-arm paper study |
| `research/manufacturing-calibration.md` | Conditional calibration results, exact replay and unexecuted matched paper experiment |
| `research/scripts/context_certificate.py` | Exact next-token certificate producer and Lean witness export; independent `check_context_certificate.py` |
| `research/scripts/context_certificate_ssm.py` | Diagonal selective-SSM certificate with sound float screen; `mamba_reference.py` extraction and independent `check_context_certificate_ssm.py` |
| `research/context-certificate/mamba-130m/` | Mamba-130m last-layer state reports: refuse at ≤ 7, unresolved at 8, accept at ≥ 9 fractional bits on three prompts; `allayer/`: all 24 layers rounded, rigorous Arb-replayed refutations up to 15–16 fractional bits and zonotope accepts at 24 (France) and 27 (origami) |
| `research/llm-context-certificate.md` | Quantised next-token certificate: semantics, ladder results and obligation ledger |
| `research/directions/llm-context-transport.md` | Research charter: origami error-transport results applied to context maps on finite tensor lattices |
| `research/spectre-fujimoto.md` | Spectre source contract, obstructions, abstract interface, verification and remaining geometry obligations |
| `research/spectre-junctions.md` | D3.3b/D3.4 exact neutral-port junctions, closed collar witnesses and intercell obstruction |
| `research/finite-regime.md` | Research scaffold: the approximations compared after finitely many folds, with open obligations |
| `lab/fold-lab.html` | Standalone interactive page: division methods, convergent method, fold chain, side-division angles |
| [`lab/mechanical-metamaterials.html`](lab/mechanical-metamaterials.html) | Offline 7-, 9-, 12-, 30-sided paper-motif sweep; printable layouts and local gluing witnesses (not whole-sheet fold certificates) |
| [`research/mechanical-metamaterials/`](research/mechanical-metamaterials/) | Source-bound sweep, reproducible reference cases, matched coupon protocol and unresolved global overlap/motion/thickness obligations |

No file uses `sorry`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Results

**1. One division map.** The inner-point (内分点法, p. 53), 45°-line (45°線法, pp. 53–54) and increasing (増加等分法, p. 54) methods all realise φ(a) = 1/(1+a); a fold at k/n gives the n/(n+k) point.
- `innerPoint`, `innerPoint_unique`, `fortyFive`, `increasing`, `fujimoto_ratio`
- `innerPoint_eq_fortyFive`: on a square, a half-turn carries method I onto method II (Fujimoto's "一つの方法になる").

**2. Convergent method (漸近法, p. 55).** Thirds and fifths are attracting fixed points of affine contractions with ratios 1/4 and 3/8.
- `iterate_affine` (general error law), `thirds_error`, `fifths_error`, `tendsto_affine`, `thirds_tendsto`, `fifths_tendsto`, `thirds_two_rounds`

**3. √2 family.**
- `oct_sides`, `oct_radii`, `oct_central`, `oct_fold`, `oct_bisector`: the octagon of p. 43 is regular, with central angle exactly 45°.
- `sqrt2_paper`: 1:√2 paper from a short rectangle (p. 52).
- `sqrt2_thirds`: on √2 paper, the perpendicular to the diagonal lands on the 1/3 point.

**4. √3 family.**
- `equilateral`: the largest equilateral triangle in a square (p. 47).
- `sixty`: the 60° fold.
- `hex_rot`, `hex_side`, `hex_inscribed`, `hex_touches`: the largest regular hexagon in a square (pp. 3–4), with BG = (√3 − 1)/2. Fujimoto calls this construction theoretically exact (p. 4).

**5. Side-division method (辺分割法, pp. 45–46).**
- `side_tan`, `side_points`: the fold angles have exact tangents 1, 3, 5/3, 9/7, matching Fujimoto's table.
- `pentagon_under`, `hexagon_under`: the signs of the approximation errors, given the ideal tangents as hypotheses.
- `pentagon_angle`, `hexagon_angle`, `heptagon_angle` (`AngleErrors.lean`): the same signs proved outright in ℝ.
  - arctan 3 < 2π/5, arctan(5/3) < π/3 and 2π/7 < arctan(9/7).
  - The minimal polynomials of cos 2π/5 and cos 2π/7 are derived inside the proofs.
- `pentagon_error`, `hexagon_error`, `heptagon_error` (`AngleDegrees.lean`): the errors are under 0.5°, 1° and 0.75°.

**6. Fold chain** (`FoldChain.lean`).
- `phi_iterate_zero`: chaining φ from an edge gives Fₙ/Fₙ₊₁.
- `phi_iterate_error`, `fib_ratio_error`: with g = (√5 − 1)/2, the error after n steps is at most gⁿ·|a₀ − g|, so |Fₙ/Fₙ₊₁ − g| ≤ gⁿ⁺¹.
- `phi_alternates`, `phi_tendsto`: the marks alternate sides of g and converge to it from every a₀ ≥ 0.

**7. Finite regime** (`BinaryFolds.lean`; see `research/finite-regime.md`).
- `run_normal`: a program of L end-onto-mark folds is the map y ↦ (N + y)/2^L. That is exactly one bit per fold.
- `exists_program`: L folds reach exactly the dyadic marks N/2^L.
- `cycle_error`: repeating a cycle converges to N/(2^L − 1), with the error multiplied by 2^(−L) per cycle.
- `odd_denominator_complete`: every p/q with q odd is the limit of a cycle of length φ(q).
- `cycle_length_dvd`: such a cycle needs q ∣ 2^L − 1.
- `thirds_is_binary`, `fifths_binary`, `fifths_comparison`: Fujimoto's thirds round is a binary cycle. His fifths round is not, and over 12 folds the binary fifths cycle is 81× sharper.

**8. Midpoint folds** (`MidpointFolds.lean`). Every crease may be the midpoint of any two existing marks, as in Fujimoto's own fifths round.
- `eval_normal`, `realize`, `midpoint_iff`: depth-d constructions are exactly the maps y ↦ (c·y + N)/2^d with c + N ≤ 2^d.
- `depth_le_card`: depth never exceeds the number of folds.
- `rate_ge`, `binary_mark`: no round of depth d contracts by more than 2^(−d). Binary cycles attain this.
- `cycle_complete`: every p/q with q < 2^d is the limit of a depth-d round with contraction 1 − q/2^d.
- `fujimotoFifths_eval`: Fujimoto's fifths round is (3y + 4)/8, the case q = 5, d = 3.

**9. Exact regime** (`ExactRegime.lean`).
- `phiReach_of_coprime`: one division construction on a mark a gives both 1/(1+a) and a/(1+a). From the edge these reach every reduced p/q ∈ (0,1] exactly, in at most q − 1 constructions; the parent map is the subtractive Euclidean algorithm.
- `phiReach_mem`, `phiReach_third`, `phiReach_step_is_innerPoint`.

**10. The 22.5°-line method (pp. 39–43) and the windmill (pp. 3–4)** (`LineMethod.lean`, `LineMethodSigns.lean`).
- `line_method`: for landing point I' = (p, q), the half central angle is ∠DOC = arctan(p/q).
- `line_six`, `line_eight`: lines 6 and 8 give the hexagon and octagon exactly.
- `line_five_under`, `line_seven_over`: line 5 undershoots 72° (Fujimoto's 35.85° × 2) and line 7 overshoots 360°/7.
- `windmill_a`, `windmill_b`, `windmill_c`, `windmill_construction`: the three questions on p. 4.
  - (a) ∠ECB = 30°.
  - (b) ∠EOG = 30°, with O, E, G, C concyclic.
  - (c) BG = (√3 − 1)/2 · a.

**11. Exact cost** (`ExactCost.lean`).
- `phiReach_unique`, `phiReach_count`, `subLen_add_one`: the division count is unique and equals Σaᵢ − 1, the sum of the partial quotients of q/p minus one.
- `phiReach_unit_iff`: in particular, 1/q costs exactly q − 1 constructions.
- `mixReach_unit`, `chainCost_le`, `mixReach_unit_lower`: with halving, 1/q costs between log₂ q and 2 log₂ q steps.
- `costReach_unit`: the paper cost with weighted folds.
- `mix_optimal_two_pow`, `mix_optimal_two_bits`: the optimum is exactly `chainCost q` when q has at most two 1 bits.

**12. Rectangles and the nonagon** (`RectangleMethods.lean`, `LineMethodDegrees.lean`).
- `corner_fold`: folding a corner onto the opposite edge makes an angle of 2·arctan(d/w).
- `pentagon_rect`, `heptagon_rect`, `nonagon_rect`, `decagon_rect`, `hendecagon_rect`, `nonagon_square`: the error signs of every polygon on pp. 44 and 48–51, matching Fujimoto's tables.
- `line_five_error`, `line_seven_error`: the 22.5°-line errors are under 0.3° and 0.4°.
- `edge_pentagon_D`, `edge_pentagon_F`, `edge_pentagon_angle` (`StripMethods.lean`): the strip-edge pentagon's angle is arctan(1/√2) ≈ 35.26°, under 36°.
- `strip_hexagon`: the strip hexagon on p. 49 is a row of exact equilateral triangles.

**13. Twist patterns** (`Twist.lean`).
- `twist_parallelogram`: in the concentric twist pattern every pleat is a parallelogram.
- `twist_vertex_flat`, `hexagon_twist_flat`: every inner vertex satisfies Kawasaki's condition, for every n ≥ 3 and every ratio OB : OA. Reflecting in the four creases in order is the identity.
- `third_pattern`: the ⅓ pattern is constructed exactly (p. 9).
- `twist_vertex_flat_gen`: Kawasaki for every pleat direction δ, covering Fujimoto's ずれ (shifted) twists.
- `twist_folded_state` (`TwistFolding.lean`): a valid layer order at every inner vertex, for every n ≥ 3.
- `flat_A_iff`, `flat_B_iff`, `flat_C_iff`, `twist_flat_every_pleat`: three layer orders, each valid on an exact range of the pleat angle β; together they fold every n and every β.
- `flat_classification`: a twist vertex folds flat iff its layer order is one of four orders (or their reversals) on that order's range of β; all 24 orders checked.
- `flat_maekawa`: hence every valid folded state has #M − #V = ±2.
- `zure_radial`: Fujimoto's ずれ hexagon (p. 14) has the basic vertex; the shift turns the outer polygon, not the pleats.
- `twist_gluable_iff` (`TwistGluing.lean`): the local folded states glue along the inner-polygon edges iff not (π − 2θ < β < 2θ and n odd).
- `triangle_twist_obstruction`: hence triangle twists with pleat angle in (π/3, 2π/3) cannot fold flat.
- `twist_mv`: the resulting mountain/valley assignment satisfies Maekawa, #M − #V = 2.
- `pleat_width`, `pleat_width_gen`, `perpendicular_pleat`: the shift law. Pleats are parallel strips of width proportional to r (r · sin(2π/n) in the basic pattern, r |ω − 1| cos φ for pleats perpendicular to the outer edges), and the folded state does not depend on r.

**14. Spectre–Fujimoto tessellation interface** (see [research/spectre-fujimoto.md](research/spectre-fujimoto.md)).
- The nine marked hexagons give 54 oriented states, 45 edge classes and 10 vertex classes; single-port and balanced-port matching and mirror rejection are checked by the Lean kernel.
- `reversed_edgeMark_iff`, `all_complements_iff_half`: direct exit matching on the triangular adjacency carrier forces all basic ratios to ½.
- `parallelogram_alphabet_collapses`: retaining a common complementary single-port alphabet and one parallelogram per edge forces every directional offset to vanish, even with arbitrary inner polygons.
- `aligned_exit_forbids_seam_rays`: the unchanged radial/seam junction cannot simply acquire seam creases.
- `port_legal_iff`, `encode_period_iff`, `port_aperiodic_of_marked`: exact abstract reconstruction and period transfer, conditional on the published marked-hexagon hierarchy. No physical flat-foldability or hierarchy proof is claimed.
- The earlier balanced four-port signatures fail the orthogonal ribbon/star frame closure on all 54 poses.
- The neutral seven-port directional alphabet preserves the midpoint, mean, marked matching and chirality while giving identity endpoint transport. Exact ribbon/star affine maps and local layer certificates are proved.
- Independent rational polygon replay certifies 37 distinct pairwise-legal three-arm junctions, all 15 two-ended profiles and the closed single-cell collars. This is a collar, not a filled hexagon or a folding motion.
- A literal legal Γ–Θ(1) pair excludes separated whole vertex layer blocks via a symbolic tripod theorem; arbitrary sector-interleaved or overlap-dependent layer order remains open. See [research/spectre-junctions.md](research/spectre-junctions.md).

## Reading of the source

- **Fifths, convergent method:** "fold in half" is read as halving the flap onto B₁. This is the only reading whose limit is 1/5.
- **Windmill figures 6–7 (p. 3):** figure 6 folds B onto the vertical centre line with the crease through C, and E is where that crease meets the diagonal BD. Figure 7 folds B onto E. This reading reproduces Fujimoto's hint that O, E, G, C are concyclic.
- **22.5°-line method:** line n is the ray from O at (n − 6)·22.5° from the vertical, with line 5 mirrored to the right of line 6 as in the footnote on p. 39. This reading reproduces Fujimoto's 35.85°.
- **Nonagon (p. 44):** step 5 is read as bisecting ∠COE at O. With this reading Fujimoto's ∠DGE = 19.47° is exactly arcsin ⅓ and his 20.07° follows.
- **Strip-edge pentagon (p. 48):** step 2 folds B onto the bottom edge about ウ. This reading reproduces Fujimoto's 35.26° exactly, as arctan(1/√2).

## Open

Every construction in the foundations chapters is formalized. One conjecture remains (`research/finite-regime.md` §5): 1/q costs exactly ⌊log₂ q⌋ + popcount(q) − 1 mixed steps.
- Both bounds are proved.
- Equality is proved when q has at most two 1 bits.
- Exhaustive search confirms it for every q ≤ 1024.

`research/finite-regime.md` §6 derives the next questions. Local flat-foldability, Maekawa and the shift law for the basic twist pattern are now proved (§6 D). The global layer order and physical tessellation remain open; the abstract Spectre interface and the basic-cell obstruction now give exact constraints for a new crease topology. It covers worst-case and general fraction costs, folding under a budget, other Möbius folds, the twist patterns themselves, and rebasing on Mathlib's Euclidean geometry.

## Build

```sh
lake exe cache get   # prebuilt Mathlib
lake build
```

The toolchain is pinned in `lean-toolchain` and Mathlib is pinned in `lakefile.toml`. CI builds every push and pull request.
