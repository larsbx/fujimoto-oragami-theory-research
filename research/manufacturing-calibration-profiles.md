# Manufacturing calibration II: nonuniform profiles and unknown dimensions

**2026-12-07; source base `3d7762ff0ee83ca9cdfae310fd4b35374c6c2ada` (merged #12).**
This increment advances the charter of #9 without duplicating #12. All numeric
residuals are hypothetical. The paper study is not executed; no physical accuracy,
structural suitability or continuous-foldability result is asserted.

## Source-bound perturbation and matched budgets

The existing `envelope_expand` gives the weighted product-sum recurrence for
arbitrary nonnegative gains and allowances. `CalibrationBudget.lean` connects
a chronological, nonuniform residual profile to the literal last-fold-first binary
program and to the actual source midpoint tree. The signed identity holds before
taking absolute values. For binary folds the weight on error j in N folds is
2^(-(N-1-j)); for A,A,B,B over one fifths round it is (1/8,1/4,1/2,1).
For the three-crease shared midpoint round the weights are (1/4,1/2,1);
the second crease reuses the original guess and its error.

In 12 folds, binary has ideal gain 1/4096 and three midpoint tree-rounds would
not match the budget: the correct midpoint construction is four rounds with
gain 81/4096. Let B and M be the nonuniform weighted injections in one 12-fold
block. The binary bound is at most the midpoint bound iff B <= M + 5E0/256.
For uniform but separate allowances eB,eM this is
`4095*eB <= 40*E0 + 5621*eM`. Over multiple complete 12-fold blocks,
method-specific injections enter the original envelope recurrence; pointwise
binary injection <= midpoint injection is sufficient for envelope dominance.

At exact L=150 mm, starting from the full edge (E0=30 mm):

| Hypothesis | Binary bound mm | Midpoint bound mm |
| --- | ---: | ---: |
| both uniform .10/crease | 849/4096 | 17771/20480 |
| binary .50, midpoint .10 | 4125/4096 | 17771/20480 |

Thus the smaller ideal gain alone does not give a universal ordering of physical
error allowances. The second scenario reverses the envelope ordering. The
independent exact corner replay of heterogeneous profiles (B: .10,.12,.08,.14
repeated; M: .09,.11,.08 repeated) checks all 4096 sign choices per method and
all intermediate marks. At L=151 the bounds are 6263/25600 mm and 172899/204800 mm.
All modeled prefixes in that calibration are legal. These are synthetic
deterministic corners, not observations.

## Width-aware physical certificates

Use an unknown **fixed** positive common side L in [l,u], a normalized mark x,
and physical d=L*x. The source near/far/half/flip maps are unchanged. The
`PhysicalRuns` relation uses the actual scale and mm residuals, with exact
endpoints and exact free reading-end change. Each paid step has a nonnegative
whole-operation allowance; a flip has exactly zero. Whole division error is
separate from its modeled three-fold charge. The square assumption is explicit:
this does not model independent horizontal/vertical dimensions.

`CalibrationProfiles.lean` proves:
- Source-compatible uniform evaluation and soundness of checked nonuniform
  interval propagation; every prefix including final is required legal.
- Both extreme endpoints have real paths (also rational paths for rational
  inputs). `checked_edge_worst` attains the normalized worst bound within this
  declared residual box. No independence or probabilistic premise.
- `physical_runs_normalize` transports a physical trajectory to the normalized
  model. Using l for all allowances encloses the trajectory for every L>=l.
- Rational evaluation transfers to real physical trajectories.
  For a final normalized box [a,b], target tL has bound
  u * max(t-a,b-t); fixed dimensional d0 uses
  max(d0-l*a,u*b-d0). These are conservative when l<u, not claims of exact
  joint extrema at the same unknown L. At l=u the normalized enclosure is sharp.
- The scale-free ideal lower bound for a fixed-mm target d0>=0 is
  d0*(u-l)/(u+l), attained by x=2*d0/(u+l) when legal. The inequality follows
  by multiplying d0-l*x <= E by u and u*x-d0 <= E by l and adding.
  This is necessary even with zero residuals for a single ratio independent
  of L. It does not prohibit width-adaptive measurement-based constructions.

For L in [149,151] mm and a fixed 120 mm target, the floor is .8 mm. Therefore
.25 mm cannot be universally attained by any fixed ratio, even ideally.
For the *actual fraction* target 4L/5, the floor is zero.

## Selector and independent replay

The v2 producer reuses the #12 state exploration and exact source optimizer;
the only change to v1 is passing paid index to the allowance accessor.
Specify one half and one division allowance for every offered paid depth
(cap 8; paper cost cap 24). A flip never consumes either profile. The complete
finite state is (ideal, lo, hi, paid count, paper cost). Equal states alone
are deduplicated. Two successive exact flips cancel and preserve legality and
cost; optional flip closure gives every normalized paid-depth state.
The independently implemented checker uses reduced integer-pair maps,
independent transition ordering and reconstructs the entire frontier and
canonical witnesses. Candidate soundness and endpoint attainment are in Lean;
the bounded enumeration/optimality implementation was independently replayed
in #13. The subsequent [finite-search completeness increment](manufacturing-calibration-search.md)
adds a Lean theorem and exact catalogue certificate gate without replacing these
independent and physical-trajectory checks.

Default hypothesis: nominal 150, [149,151], target 4/5, cap 8, paper budget 12,
half profile .10,.10,.12,.06,.08,.10,.10,.10 and whole-division profile
.30,.30,.30,.36,.36,.36,.36,.36 mm, costs half=1, division=3.

| Program | Paper folds (modeled) | Target 4L/5 bound mm | Fixed 120 bound mm |
| --- | ---: | ---: | ---: |
| half, half, far | 5 | 1113021/2772890 (~.401394) | 3331333/2772890 (~1.201394) |
| half, half, far, half, half, flip | 7 | 11747347/55457800 (~.211825) | 14050467/13886800 (~1.011786) |

Both are nominally exact ratios. The latter is the least-cost certificate
at .25 mm for the actual fraction; the ideal-only minimum remains three paid
steps. At .25 mm for nominal distance there is no certificate (also the ideal
width floor obstruction). At 1.02 mm for nominal distance the seven-fold
candidate is accepted. Both kinds of accepted certificates are replayed in
Lean and match the physical mm trajectory relation.

Default enumeration: levels [2,2,8,32,128,416,1344,1856,4736], 8,524 total states;
14 nondominated objective vectors. The Pareto dimensions are paper cost,
paid count, ideal physical bound, residual physical bound and total physical
bound. Rank by paper, count, total, ideal, residual and shortest/lexical
witness. Acceptance is inclusive; all exact rational values and prefix
residuals are emitted. The upper bounds are for the conservative interval
model, not an optimality claim for correlated width/error or all origami.

## Validation protocol (draft, unexecuted)

Print either Letter or A4 at actual size, verify both scale bars, cut the six
150-mm nominal square coupons and independently measure length and width.
The proposed measurement tolerance is .25 mm. The hypothetical heterogeneous
B12/M12 profiles above are assigned separately, not calibrated. X5 uses the
whole division; X7 adds two cleanup halves and reads from the opposite end.
Only B12/M12 match 12 folds; X5/X7 compare different costs. R0 is a separate
construction ruler baseline; K1 targets half.

Seed 20261207; 3 pilot blocks + 10 holdout blocks × 6 arms = 78 blank records.
Record the actual mark at both edges, actual dimensions, time, fold count,
stock, damage and measurement uncertainty. A code-linked plan hash detects
substitution of the plan relative to rows; it is not a signature or proof of
pilot freeze. Retain the original draft and freeze any revised allowances before
holdout. Pilot sample maxima do not establish universal deterministic allowances.

The error is d-tL, measurement uncertainty U=ud+|t|uL (additional measurement
effects must be included). Lean proves signed-measurement error transfer and
the within/outside rules. Classify within iff |measured error|+U <= tolerance,
outside iff |measured error|-U > tolerance, otherwise inconclusive.
Compare model only when the measured length uncertainty interval lies inside
the declared band; compatibility is not physical validation. Squareness,
thickness, skew, creep, reading-end errors, physical transfer and material
behavior require separate validation. Retain missing, failed, damaged and
inconclusive samples. No safety-critical use is certified.

## Reproduction

Run from the repository root with the pinned Lean toolchain.

```sh
lake build
python3 -m unittest discover -s research/scripts -p 'test_calibration*.py' -v
python3 research/scripts/calibration_profiles.py --output /tmp/profile.json --lean-output /tmp/profile.lean
python3 research/scripts/check_calibration_profiles.py /tmp/profile.json
lake env lean /tmp/profile.lean
python3 research/scripts/calibration_profiles.py --target-kind nominal_distance --tolerance-mm 1.02 --output /tmp/nominal.json --lean-output /tmp/nominal.lean
python3 research/scripts/check_calibration_profiles.py /tmp/nominal.json
lake env lean /tmp/nominal.lean
lake env lean research/scripts/calibration_profiles_controls.lean
set -o pipefail
lake env lean research/scripts/calibration_profiles_axioms.lean | python3 research/scripts/check_spectre_axioms.py research/scripts/calibration_profiles_axioms.lean
# Optional reportlab and PyMuPDF; versions pinned in CI.
python3 research/scripts/calibration_profile_specimens.py --output-dir /tmp/specimens
python3 research/scripts/check_calibration_profile_specimens.py /tmp/specimens
python3 research/scripts/calibration_observations.py --plan /tmp/specimens/fujimoto-calibration-profile-plan.json --observations /tmp/specimens/fujimoto-calibration-profile-measurements.csv --output /tmp/checked.csv
```

All #12 checks remain. The closest prior art remains Lang's ReferenceFinder;
the narrower contribution is deterministic, source-bound error accounting,
cost-aware certificate replay and a predeclared matched study, not novelty of
reference-point search. Remaining research: exact correlated-width extrema,
general shared-mark/angle synthesis,
unequal-side geometry and empirical residual calibration.

**Subsequent proposed formal increments:** see [finite-search completeness](manufacturing-calibration-search.md) for the exact conservative-model catalogue proof and [correlated-width extrema](manufacturing-calibration-width.md) for sharper literal-program bounds and further geometry. Neither changes the study protocol or turns a supplied residual bound into empirical evidence.
