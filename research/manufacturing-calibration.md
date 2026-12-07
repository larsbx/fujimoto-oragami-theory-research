# Manufacturing calibration: bounded-error reference marks

**Increment, 2026-12-07.** Implements the first stage of [Fujimoto #9](https://github.com/larsbx/fujimoto-oragami-theory-research/pull/9)'s manufacturing-calibration charter. Reconstructed and independently reverified on `c9316a4bb7dc2941b71413ac5d5b50207bf2491b` (including the intervening mechanical-metamaterials merge). No empirical manufacturing accuracy or safety claim is made.

## Model and mathematical results

Positions are normalized to an exact strip `[0,1]` of positive length L. Endpoints are exact; additive residuals apply to the newly produced mark rather than to the fold angle. Errors can be correlated or adversarial. Halving/midpoint allowance εh and whole-division allowance εd are separate hypotheses; a three-fold division does not automatically have error 3εh. A free complement is an exact change of reading end/orientation, not an extra physical mark on an un-reoriented sheet. The model does not account for paper thickness, cutting, scale, skew, creep, inaccurate endpoints or reading-end changes.

`ManufacturingCalibration.lean` proves the time-varying affine residual inequality `|e_{k+1}| <= |a_k| |e_k| + ε_k` for the actual and ideal trajectories. `envelope_expand` proves the exact product-sum expression `E0·∏ρ_i + ∑ ε_j·∏_{i>j} ρ_i`. For constant gain ρ≠1, the envelope is `ρ^N E0 + ε(1-ρ^N)/(1-ρ)`; for ρ=1 it is `E0+Nε`. Empty programs and gain zero are included. `binary_program_bound` binds the result to literal `Fold.step` and `BinaryFolds.run` (last-fold-first), obtaining `2^-N E0+2ε(1-2^-N)`. `binary_signed_constant` gives the aligned-noise equality, subject to domain. `markPerturbed`/`mark_bound` follow the actual midpoint tree, reusing identical submarks and their errors; midpoint error is `(Ea+Eb)/2+ε`. Tree depth is not physical crease count.

### Matched fifths budgets

The binary chronological A,A,B,B round is `(y+12)/16`, injection `15ε/8`; Fujimoto's three-node `fujimotoFifths` is `(3y+4)/8`, injection `7ε/4` (the second crease reuses the original guess). Both fix 4/5. Repetition gives binary limiting allowance `2ε` and midpoint `14ε/5`. Exactly 12 folds are three binary or four midpoint rounds:

| Method | Ideal contraction | Error allowance |
| --- | --- | --- |
| Binary | 1/4096 | E0/4096 + 4095ε/2048 |
| Midpoint | 81/4096 | 81E0/4096 + 5621ε/2048 |

The difference is `5E0/256 + 763ε/1024`; all common complete 12-fold block comparisons are proved (`fifths_*_block_trajectory`, `fifths_matched_blocks`). The original factor 81 is an ideal gain comparison only. With L=150 mm, start B=1 (E0=30 mm), and assumed ε=0.10 mm:

| Folds | Binary bound mm | Midpoint bound mm |
| ---: | ---: | ---: |
| 0 | 30 | 30 |
| 12 | 0.207275390625 | 0.867724609375 |
| 24 | 0.200001776218 | 0.291622483730 |
| 36 | 0.200000000434 | 0.280229839156 |

`fifths_comparison` reports unused offered folds when a full round does not fit. Independent exact replay checks every one of 4,096 signed-error choices per method at 12 folds, all legal on these inputs, and attains the modeled envelopes. These are synthetic corners of the declared deterministic model, not physical observations.

### Nonlinear division and angle transfer

`ReferenceMarks.lean` binds near x/(1+x), far 1/(1+x) to `innerPoint`. Both have exact two-point absolute gain `|x-y|/((1+x)(1+y))`, bounded by `|x-y|/(1+l)^2` when x,y≥l≥0. `division_step_bound` includes additive whole-operation error. The nonexpansiveness at l=0 cannot be extrapolated to negative inputs (control at -1/2 and 0). The interval checker refuses every prefix leaving [0,1], including final; no clipping or local derivative approximation. Half/near map the ordered interval endpoints; far/flip reverse them. Each paid image expands by its declared allowance.

`corner_crease_angle_bound` additionally transfers a mark error to the ideal `corner_fold` angle: for exact width w>0 and both heights in [0,w), the angle gap is at most `2|Δheight|/w` radians. This does not bound independent errors in the final angular crease or width. General angle selection remains open.

## Exact selection and certificate replay

`evalProgram` is chronological (head first); `program_phiReach`, `mixReach_iff_program`, `costReach_iff_program`, `binary_A_eq_half`, `binary_B_eq_flip_half_flip` bind source grammar and separate construction and paper cost. Use weights d=3 for one 45-degree division and h=1 for one half. Flip is free; extra handling/folds must be recorded physically. `Interval.checked_sound` and `Interval.reference_certificate` establish containment for every trajectory satisfying the bounded residuals; `Interval.checked_toReal` and `Interval.rational_certificate_real` transfer the rational check to real trajectories, not just rational actual errors.

The producer reuses the original `mixed_cost_check.py` canonical inverse-parent optimizer, adding literal witness reconstruction. The unweighted oracle does not prune noisy alternatives. Enumerate all three paid operations and both orientations with full state `(ideal, lo, hi, paidCount, paperCost)`, deduplicating only equal states. Consecutive flips cancel (`flip_flip`, `Interval.step_flip_flip`), so one optional flip per gap suffices. Cap paid steps at 8 and paper budget at 24; no silent cutoff. This is a finite **sequential, legal-interval** model, not all origami or all physically possible paths.

Pareto dimensions: paper cost, paid count, ideal bias, model error from nominal, total interval deviation from target. Include exactness, prefixes, model/source identity, exact normalized and mm values, budgets and ranking. Accept inclusive total ≤ tolerance; choose by paper, count, total, ideal bias, model error and deterministic witness. The independent checker uses reduced integer-pair formulas and full set reconstruction; it checks source identity, every prefix, costs, tolerance, selection, inverse ideal oracle and completeness of the bounded objective set. It does not import the producer. Lean witnesses use `norm_num` and ordinary kernel proofs, never `native_decide`. Whole-search optimality in Lean remains open.

### Reproduced example

150 mm, target 4/5, εh=.10 mm and εd=.30 mm, weights (3,1), paper budget 12:

| Tolerance mm | Count cap | Chronological selection | Paid / paper | Exact worst bound mm |
| ---: | ---: | --- | --- | ---: |
| .50 | 7 | half, half, far | 3 / 5 | 4947/12490 = 0.396077 approx |
| .35 | 8 | half, half, far, half, half, flip | 5 / 7 | 12441/49960 = 0.249019 approx |
| .10 | 8 | no accepted witness | - | - |

Both successful nominal values equal 4/5. Default interval `[498749/625500,501249/624500]` has worst normalized error 1649/624500. Count levels 0..7 total 3,788 states and 12 nondominated objective vectors; cap 8 total 8,524 and 14. In the latter program the last two halves plus exact reading-end change implement `r(y)=1-y/4`, fixing 4/5. `fifths_polish_bound` gives `E/4+3εh/2`, improving when E>2εh. This explains why exact minimum-count construction may be less robust. The two-paid-step cycle is not a fixed-orientation binary cycle. No accepted witness is a bounded-model outcome, not global impossibility.

## Replay commands

From the repository root with its pinned Lean and Mathlib:

```sh
lake build
python3 -m unittest discover -s research/scripts -p test_calibration.py -v
python3 research/scripts/calibration_selector.py --output /tmp/reference.json --lean-output /tmp/reference.lean
python3 research/scripts/check_calibration_certificate.py /tmp/reference.json
lake env lean /tmp/reference.lean
lake env lean research/scripts/calibration_controls.lean
set -o pipefail
lake env lean research/scripts/calibration_axioms.lean | python3 research/scripts/check_spectre_axioms.py research/scripts/calibration_axioms.lean
# Optional reportlab dependency, as in the paper-motif research:
python3 research/scripts/calibration_specimens.py --output-dir /tmp/calibration-specimens
```

For the exact-preserving refinement add `--count-budget 8 --tolerance-mm 0.35`; for the no-witness control use 0.10. `--target`, `--length-mm`, `--half-error-mm`, `--division-error-mm`, `--paper-budget`, `--division-cost`, `--half-cost` make assumptions explicit; decimals are exact rational inputs. `--witness-only` on the checker omits frontier completeness. Existing CI checks are retained and calibration replay/audit appended.

## Desk-scale validation protocol (not executed)

Generate Letter and A4 packets, seven pages each: protocol, five blank 150×150 mm cutout coupons, and recording page. Print actual size (100%); verify 100 mm horizontal and 50 mm vertical bars, reprint if either differs by >0.5 mm or page scaled, then measure actual width and height. This QC threshold is not a folding accuracy guarantee; square geometry is an exact model hypothesis. Reject damage/out-of-square conditions under a predeclared rule or record separate geometric residual. Use no printed target guide.

B12 and M12 start from B and have 12 modeled folds each. X5 makes the quarter mark by two halves, rotates 180 degrees (A top, B bottom), transfers the depth a below top along the descending diagonal AF to E'=(a,1), creases from current lower-left B to E', then pinches horizontally through P. The height from B is 1/(1+a), by `fortyFive`/`innerPoint_eq_fortyFive`. Record extra handling and verify transfer/projection in pilot. R0 uses a construction ruler for the same 4/5 target, independently measured; K1 is one known midpoint fold with its own 1/2 target. Only B12/M12 are a matched 12-fold comparison. Optional separate X7 study: after X5, fold read-end B onto the mark twice, then read from A; predeclare as a sixth arm rather than adding it after seeing holdout results.

The seeded CSV (20261207) supplies 3 pilot + 10 holdout matched blocks, all 5 arms each (65 blank measurement records). Keep operator, stock, conditions and measurement setup matched within block; randomize order. Use an independent instrument/observer, record actual edge lengths, both mark intersections, paper mass/thickness, time, failures, and uncertainty; retain all outcomes. Method key can be separated, although crease patterns may reveal method. In pilot measure local midpoint residual `output-(input1+input2)/2`; conservative upper allowance includes `|residual|+u_out+(u_in1+u_in2)/2` and scale/skew allowances. Division residual is measured against the ideal source map on measured input; domain-bound gain contributes input uncertainty plus output and transfer/width uncertainty. Freeze allowances and target tolerance before holdout. Pilot sample maxima are not universal bounds.

Define signed error `d-tL_actual` (t=4/5 or t=1/2). Predeclare primary measurement, e.g. mean of edge intersections, and retain their difference. Use uncertainty `u_d+|t|u_L` plus uncounted alignment/calibration/skew. Within tolerance iff `|error|+u<=τ`, outside iff `|error|-u>τ`, otherwise inconclusive. Record failed/damaged specimens, report signed bias, median absolute error, max/range, tolerance counts incl. failure/ambiguous, matched B12−M12 differences and model violations. No observed accuracy is inferred without measurements. No structural/physical-foldability certification.

## Dated obligation ledger

| Charter obligation | Status on 2026-12-07 |
| --- | --- |
| Exact programs/cost | Bidirectional mixed/weighted Lean correspondence, pure division and binary bridge; executable witnesses |
| Perturbations | Generic affine and midpoint proofs, two-point division, legal interval/real theorem, angle transfer |
| Pareto | Exact bounded selector, independent state/frontier replay, Lean candidate soundness; global search/DAG optimization not Lean-proved |
| Validation | Printable coupons, dimension checks, blank randomized logs; pilot and holdout remain **unexecuted** |

[ReferenceFinder](https://langorigami.com/article/referencefinder/) already searches general origami reference points/lines, with rank and ideal error. The narrower proposed contribution is explicit conditional residual/cost semantics, source-bound certificate soundness, and matched experimental validation. No claim of general novel search, empirical precision or priority. Remaining: physical residual calibration, width uncertainty, nonuniform selector errors, general shared-mark/angle synthesis, and a Lean optimality proof for the finite search.

## Follow-up

[Nonuniform profiles and uncertain width](manufacturing-calibration-profiles.md) generalizes the selector and matched budgets; it retains the exact-square, additive-residual and physical-validation boundaries.
