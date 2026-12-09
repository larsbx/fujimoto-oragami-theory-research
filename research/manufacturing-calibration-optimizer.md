# Manufacturing calibration V: continuation-preserving width optimizer

**Proposed 2026-12-09 increment, base merged #14
`9deb2dcbddc48ff45ddc0266e87daead6b32accd`.** This extends
[calibration IV](manufacturing-calibration-width.md) and preserves the
[conservative catalogue](manufacturing-calibration-search.md), source
grammar, budgets, uncertainty contract and unexecuted
[validation protocol](manufacturing-calibration-profiles.md).

**Follow-on:** [calibration VI](manufacturing-calibration-refinement.md)
retains this exact-only checker as a valid special case, but no longer
requires exactness of dominated rows. It adds nested rational refinement,
real objective semantics, covered outer frontiers, and separately checked
robust choice/refusal even when some objective bounds remain unresolved.

## 1. The complete width-function state

A search still has a fixed query, beginning at normalized mark 1.
For actual positive width L put q=1/L. In addition to the prior full
lower-width state (ideal mark, exact normalized interval, paid index,
paper charge), store **two** homogeneous polynomial pairs
(P_low(q),D_low(q)) and (P_high(q),D_high(q)) in rational coefficients.
The normalized endpoints at every width are their quotients. Use a
single list of coefficient pairs for each endpoint, in ascending powers
of q. Do not cancel common polynomial factors or identify functions
based on samples. This is a sufficient continuation quotient, not a
minimal extensional rational-function quotient.

On either endpoint, before the output residual is added, the exact
source transformation is:

| Op | New numerator | New denominator |
|---|---|---|
| half | P/2 | D |
| near | P | P+D |
| far | D | P+D |
| flip | D-P | D |

Far and flip reverse endpoint orientation. After a paid step replace
P' by P' ± ε q D', with the sign selected for the output endpoint
and ε the actual indexed mm allowance. Pad both coefficient lists
with one new position; flip instead is a noiseless involution and
does not consume any profile entry or polynomial degree.

`CalibrationWidthState.lean` proves:

- The full key injects into the stored state. Equal keys imply equal
  subsequent state and legality for **any literal suffix**. Adjacent
  free flips cancel at the exact symbolic level; a flip never changes
  either charge.
- Projection of run/advance to the old Search state is exact in both
  directions. In particular, a source-legal bounded word always lifts.
  No clipping, extra budget or additional legality condition is imposed.
- At every width at or above the lower width, the evaluated interval is
  the original checked profile with the **same** mm allowances. Denominators
  are strictly positive: the initial denominator is 1, half/flip retain
  it, and near/far replace it by P+D with P≥0 at a legal input. The proof
  uses #14's larger-width legality theorem and the original rational-to-real
  bridge. A zero denominator cannot exploit totalized division.
- `CalibrationWidthComparison.lean` proves that both coefficient lists have
  length paid+1, so at the declared cap of eight there are at most nine
  coefficient pairs per endpoint.

Retaining unreduced polynomial pairs can split even equivalent functions
(e.g. half and near from the full edge with zero error and equal charges).
In that control the old two layers have 2,3 states and the new ones 2,4.
The default nonuniform profile happens to split *none* of the 8,524 old
keys in the independent complete reconstruction. That observation is
not used as a general quotient theorem. A separate synthetic state
control gives equal lower-width intervals and different width functions
that remain distinct after the same paid continuation. This is an
algebraic substitution control, not a claim those specific arrays are
reachable.

## 2. Exact maxima and rigorous enclosures

For a target fraction t (also t equal to the word's ideal mark when
computing residual error), take m as the maximum of the two exact
endpoint-width worst errors. Both endpoint errors have actual
attainers in the declared model. For positive denominators, m is an
upper bound throughout the width band iff both polynomial inequalities

- m q D_low - t D_low + P_low ≥ 0,
- m q D_high + t D_high - P_high ≥ 0

hold on q∈[1/u,1/l]. To check a sufficient certificate for each
inequality on [a,b], expand the polynomial at q=a+x or q=b-x.
For a polynomial with ascending coefficients c₀,c₁,..., define the
recursive lower bound at 0≤x≤h=b-a by

    lower([]) = 0
    lower(c :: rest) = c + min(0, h * lower(rest)).

Both shifted expansions are exact. If either lower bound is nonnegative
the polynomial is nonnegative throughout the closed interval. This
does not assume the monomial coefficients are individually positive,
nor that a maximum always occurs at a width endpoint. If **both**
polynomial signs check, the exact fractional error is m. The optimized
single-pass affine composition in `CalibrationWidthFastCheck.lean` is
proved equal to the original composition. Its exact-value checker is
proved to imply the original value checker; ordinary kernel computation
checks it, with fallback to the original checker if necessary.

If a sign test does not close, the output is [m, min(C,
m+t(1-t)(u-l))], where C is the unchanged conservative bound.
The soundness and actual attainment of the lower endpoint are proved
in `CalibrationWidthObjective.lean` using #14's one-cell theorem.
One may refine a literal unresolved program using #14's dyadic mesh;
the optimizer does not claim finite refinement always decides equality.
For a fixed dimensional target D, the total objective is always the
exact max(D-l*A(l), u*B(u)-D), where A,B denote normalized intervals
evaluated at the indicated widths.

The vector is (paper charge, paid depth, ideal bias, residual worst,
total worst). Bias is the unchanged exact ideal-width worst;
residual worst is the correlated maximum about the ideal fraction;
total worst is evaluated for the actual specified target kind. These
maxima may be attained at different widths/residuals. They are **not**
added together. `objective_no_worse` proves componentwise weak improvement
of the new upper vector over the conservative vector for the same
admitted word, including unresolved enclosures. `ideal_bias_exact`
proves the unchanged ideal bias bound and its attainment.

The lower and upper objectives determine three cases:
upper ≤ tolerance (accepted); lower > tolerance (refused with a model
counterexample trajectory); otherwise unresolved. When the vector is
exact, `exact_acceptance` proves equivalence with the universal declared
physical-run robustness predicate. If even one vector is unresolved,
the Python result withholds an exact Pareto frontier/optimality claim;
it may include a safely accepted but **not certified optimal** candidate.
The wide-band control [1,10000] mm with target 3/8, word
half, far, far, near and the listed synthetic profiles has an attained
lower 1753551/7042760 mm and upper 132052573233/56342080 mm.
At tolerance 1/4 mm it remains unresolved by this particular sign/cell
test. This example does not assert that an interior maximum exists.

## 3. Checked catalogue, Pareto and rank

`CalibrationWidthCatalogue.lean` follows #14's proof-carrying binary
book pattern on the **new full state**:

1. Every row has a checked parent or the exact initial witness.
   Parent word length decreases, proving reachability.
2. For every row and all four operations, admission decisions and
   destinations are checked with the full symbolic state, and a
   no-worse shortlex witness. Strict full-key ordering excludes
   duplicate state rows, with paid-depth labels and seam checks.
3. Completeness inducts on *all* chronological words, including
   arbitrarily many free flips. Canonical shortlex words have no flip
   pair, length≤2·paid+1, and the exact paid-layer recurrence follows.
   The source coverage theorem lifts the original checked literal
   profile with both source program charges.
4. Every row's claimed objective equals **both** ends of its rigorous
   enclosure. Coverage by an exact frontier antichain is required
   with shortlex ties. No unresolved vector can certify an exact
   Pareto result. The proof gives exactly all nondominated vectors,
   canonical witnesses, and minimum rank among accepted programs
   (paper, paid, total, bias, residual, length, lexical word).
5. `selected_robust_optimal` / `nothing_robust` transfer acceptance
   or refusal over every admitted word into the real physical-run
   predicate. `every_word_exact` gives exactness for every legal
   word from closure, not just for listed Pareto recipes. Rebinding
   only tolerance rechecks selection on the same certified book.

No native_decide, admitted axioms, unverified hash identity, or
floating-point ranking is used. The independent Python checker
uses all-edge shortlex heap traversal rather than the producer's
paid-level recurrence, separate numerator/denominator operations,
literal dimensional replay at l,u and an interior width, binomial
rather than recursive affine expansion, and full independent
conservative projection and canonical witness checks.
The exporter binds an externally supplied query, recomputes every
successor and cover, and exports all state rows with exact objective
vectors. The generated Main requires every leaf check and seam and
audits its theorem axioms. SHA256 binds the particular reports and
sources for replay; it is not a signature.

## 4. Default bounded arithmetic results

Same #14 hypothesis: 150 mm nominal, L∈[149,151] mm; 4/5 actual
fraction or fixed 120 mm; cap 8 paid steps, cap 12 modeled folds;
the exact nonuniform half/division profiles and costs 1,3 remain
unchanged. Both independent searches yield paid layers
[2,2,8,32,128,416,1344,1856,4736] (8,524 full states); the complete
polynomial sign check closes both fractional objectives throughout
this catalogue. Each target kind has 14 exact nondominated vectors.
The selected X7 remains half, half, far, half, half, flip, but the
least charge can change at tighter tolerances.

| Actual-fraction tol (mm) | Old folds | New folds | New worst error (mm) |
|---:|---:|---:|---:|
| .25 | 7 | 7 | 77797/372200 |
| .21 | 9 | 7 | 77797/372200 |
| .208 | 9 | 9 | 301117/1488800 |
| .203 | none | 9 | 301117/1488800 |
| .2021 | none | 12 | 224025013/1109006400 |
| .202 | none | none | — |

| Fixed-distance tol (mm) | Old folds | New folds | New worst error (mm) |
|---:|---:|---:|---:|
| 1.02 | 7 | 7 | 375557/372200 |
| 1.01 | 9 | 7 | 375557/372200 |
| 1.003 | none | 9 | 756101/754400 |
| 1.0021 | none | 12 | 4565104727/4555969600 |
| 1.002 | none | none | — |
| .25 | none | none | — |

The independent literal Lean controls also certify exact acceptance and attainment
for each new 7-, 9- and 12-fold recipe in both target kinds. They are
not alone proofs of global optimality.

The nine-fold recipe is X7 followed by half, half, flip. The 12-fold
best-error recipe is half, far, near, half, flip, half, half, flip,
half, half, flip (8 paid operations). It gives the smallest attainable
total error within the stated grammar/budgets, about .202005158 mm
fractional and 1.002005090 mm fixed-distance. The fixed-target ideal
width floor remains .8 mm. "None" on the old side means no
conservative certificate, not mathematical refusal of a truly
width-correlated program. On the exact side a fully replayed
certificate gives actual model refusal. The verification report for
the proposed tree distinguishes independent arithmetic from completed
kernel replay.

## 5. Reproduce before review

Run on the manifest-pinned Lean/mathlib versions. The original gates are
retained, including the conservative catalogue, special X5/X7, geometry,
specimen and observation checks.

```sh
lake build
python3 -m unittest discover -s research/scripts -p 'test_calibration*.py' -v
set -o pipefail
for inv in calibration_width_optimizer_controls calibration_width_optimizer_axioms calibration_width_optimizer_literals; do
  lake env lean "research/scripts/$inv.lean" |
    python3 research/scripts/check_spectre_axioms.py "research/scripts/$inv.lean"
done
tmp=$(mktemp -d)
for case in fraction-tight nominal-tight; do
  python3 research/scripts/calibration_width_optimizer.py --case "$case" \
    --output "$tmp/$case.json" --proof-dir "$tmp/$case-proof" --replay --jobs 1
done
```

One job is the safe default on memory-constrained machines. A fresh
proof directory is required; emitted data and check modules are
partitioned to avoid materializing a single huge elaboration job.
Other queries require independently supplied `--expected-settings`.
Use `--check-report` to check an existing report against the externally
bound question. Unresolved reports cannot be exported as exact Pareto
proofs. The test suite covers omission, substitution, bad references,
flip pairs, charge exhaustion, same-sample/different-function
substitution, exact ties, and genuine inconclusive sign checks.

## Claim boundary

**No manufactured measurements, material behavior, structural safety,
or physical accuracy are established.** All residuals remain
hypothetical deterministic worst allowances; the modeled charges
are not observed fold counts. Width is a single unknown fixed positive
common side of a square; no independent unequal sides, width-adaptive
measurement, independent transfer/read-end residual, thickness, layer,
continuous-foldability or unrestricted shared-mark/angle synthesis
claim is added. The 78-record pilot/holdout protocol stays blank and
unchanged. The exact ranking is for the bounded source grammar and
declared assumptions, not a theorem about all origami constructions.
