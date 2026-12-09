# Manufacturing calibration IV: correlated width and geometric error transfer

**2026-12-08 proposed increment**, source base: merged #13
(`7c0213f520af701ffee6d8a360f6414a651d25e7`).
Incorporates the separate [finite-search completeness proposal](manufacturing-calibration-search.md).
The previous conditional bounds, selectors, experiments and refusal modes
are retained rather than silently changing their objectives.

## 1. Exact joint width/error bounds for a literal program

The normalized source operation maps are half, near, far and exact
read-end flip. In dimensional coordinates, at a *single fixed width*
$L>0$, the maps are respectively

$$
d/2,\quad Ld/(L+d),\quad L-Ld/(L+d),\quad L-d.
$$

After each paid operation an arbitrary signed residual $r_i$ satisfies
$|r_i|\le\epsilon_i$ in absolute physical units. The paid-indexed allowance
is the same at every possible width. The initial mark is $L$, flips
are noiseless, and every residual interval prefix must fit in $[0,L]$.
No interval is clipped or conditioned on a successful measurement.

For $0<l\le u$ suppose inputs $a,b$ at these widths satisfy
$0\le a$ and $0\le b-a\le u-l$. For the near map the dimensional difference is

$$
\frac{ub}{u+b}-\frac{la}{l+a}
 =\frac{ul(b-a)+ba(u-l)}{(u+b)(l+a)}.
$$

It lies between $0$ and $u-l$. The result also holds for half, and
complementation gives far and flip. Applying this order-preserving
width comparison to both interval endpoints (swapping input endpoints
on decreasing operations), with the same signed extreme residual at
each width, proves the pair invariant. In particular, legality at
the lower width implies legality at every larger admissible width.

Write $[A(L),B(L)]$ for the exact *dimensional* final interval, calculated
separately at width $L$ from the same supplied residual profile.
For $l\le L\le u$, each endpoint is increasing in the weak sense and
1-Lipschitz in width. The normalized interval at $L$ is contained in
the normalized interval at $l$.

### Fixed physical target

The exact global extrema are $A(l)$ and $B(u)$; both are attainable by
legal trajectories. For a constant target distance $D$ the exact worst
absolute error is

$$ E_D=\max(D-A(l),\ B(u)-D). $$

It never exceeds the old conservative bound. The proof does not assert
that all interior values between the global endpoints are attained.

### Target fraction of actual width

For $0\le t\le1$ put
$G(L)=\max(tL-A(L),\ B(L)-tL)$.
This function is 1-Lipschitz on the legal width band; its maximum is
attained, by compactness and exact interval endpoint attainability.
The worst fractional-target error need not be estimated by mixing an
interval at one width and a scale factor at another.

For a width cell $[a,b]$ let $W=\max(G(a),G(b))$. The one-sided slope
bounds for each of the two deviations imply

$$
W\le\max_{L\in[a,b]}G(L)\le W+t(1-t)(b-a).
$$

The lower endpoint here really is attained somewhere in that cell.
For the complete dyadic mesh of depth $n$, summing neither residuals
nor errors across hypothetical widths, the maximum of the sampled
values and the maximum of the cell upper bounds enclose the exact
global worst value. Their difference is at most

$$
t(1-t)(u-l)/2^n \le (u-l)/(4\cdot2^n).
$$

There are two distinct conclusions about tolerance. An upper bound
at or below tolerance certifies acceptance; an attained lower bound
strictly above tolerance certifies refusal. In the unresolved interval,
increase depth. The exact logical robustness predicate is equivalent
to *every* dyadic lower bound being at or below tolerance. This is
not a claim of terminating finite refinement at equality for every
possible program, nor an assertion that the two band endpoints
always suffice.

`CalibrationWidth.lean` proves these results for generic ordered fields
where appropriate, and real trajectories for attainment and the
all-depth equivalence. Its rational-to-real bridge binds numerical
endpoint/mesh checks to the physical-run relation in
`CalibrationProfiles.lean`.

## 2. Exact X5/X7 analytical maxima

For the literal program X5 = half, half, far, let $a,b,c\ge0$ be its
absolute residual allowances and put $E=a/2+b$. Assume the lower
width prefix is legal and $E/l\le1/4$. The two half operations produce
the symmetric interval $[L/4-E,L/4+E]$. The decreasing far operation
makes the upper deviation from $4L/5$ the larger deviation, giving

$$
G_5(L)=\frac{E}{(5/4)(5/4-E/L)}+c.
$$

X7 appends half, half, exact flip, with additional half allowances
$d,e\ge0$. Then

$$ G_7(L)=G_5(L)/4+d/2+e. $$

Both functions are nonincreasing in $L$, so the exact robust
fractional-target maximum is attained at $l$. These claims are proved
in `CalibrationWidthSpecial.lean` for the literal recipes and stated
domain assumptions, including rational-to-real certificates. They do
not depend on the general dyadic approximation.

### Default #13 parameters (model values, mm)

Nominal width 150, actual width in [149,151], target 4/5 or fixed 120,
with the unchanged nonuniform whole-operation allowances.

| Program | Paid operations | Modeled paper folds | Old fractional bound | Exact fractional worst | Old fixed bound | Exact fixed worst |
|---|---:|---:|---:|---:|---:|---:|
| X5 | 3 | 5 | 0.401394 | 7371/18610 ≈ 0.396077 | 1.201394 | 11279/9430 ≈ 1.196076 |
| X7 | 5 | 7 | 0.211825 | 77797/372200 ≈ 0.209019 | 1.011786 | 375557/372200 ≈ 1.009019 |

The depth-8 mesh upper bounds are 591541/1488800 and 313049/1488800 mm;
both have an enclosure gap of exactly 1/800 mm. The exact analytic
maxima eliminate that gap. X7 passes the actual-fraction tolerance
1/4 mm in this model. Moreover, for this *literal* X7 program, the exact
fractional bound certifies 0.21 mm where the old conservative bound could
not; the exact fixed-distance bound likewise certifies 1.01 mm. These
are conditional acceptances of a recipe, not optimality results.
The earlier uncertainty floor for fixed 120 mm
(4/5 mm even without residuals for a common ideal ratio) remains.

The catalogue proof concerns the original conservative objective
vectors. This increment checks literal programs using the sharper
bounds, and **does not rerank the complete catalogue using them**.
An old key containing a single normalized interval is not yet proved
to preserve width-dependent continuations. A future width-aware
optimizer must bind the full required width dependence (or prove
an adequate quotient), establish closure and canonicality for the
new key, and include the changed objective in its Pareto certificate.

## 3. Further geometric foundations

`CalibrationGeometry.lean` adds three results without changing
the fold grammar or claiming that an arbitrary physical template
is executable.

- **Shared midpoint marks.** In the existing structural `Mark` model,
  the exact signed error is the same linear recursion as the envelope,
  with signed starting difference and shared signed node residuals.
  If all those errors align positively, the nonnegative envelope is
  attained, including repeated occurrences of the same shared node.
  Checking the ideal mark plus/minus its envelope at every literal
  crease suffices for normalized crease legality. Attainment is
  physically conditional on that legality; tree depth is not a
  count of distinct folds. A complete optimizer for independently
  named crease occurrences or unrestricted reusable marks is not
  established by this theorem.

- **Unequal rectangles.** For coordinates (0,h), (w,0) and copied
  physical depth d, the two literal lines joining (0,h) to (w,0)
  and (0,0) to (d,h) intersect at
  $(wd/(w+d),hw/(w+d))$, and the intersection is unique. The line
  $x+y=h$ is also proved to be the exact crease for copying positive
  depth from $(0,h-d)$ to $(d,h)$. With positive side lengths and nonnegative
  depth this lies in the rectangle; for the intended equal-distance
  45-degree transfer, require the depth to fit both edges.
  The resulting far coordinate is $h/(1+d/w)$, not $h/(1+d/h)$
  in general. At positive depth the two ratios agree exactly when
  $w=h$. For independently bounded dimensions and copied depth,
  the coordinate is enclosed by its exact corner extrema
  $h_{lo}/(1+d_{hi}/w_{lo})$ and $h_{hi}/(1+d_{lo}/w_{hi})$.
  This calculation assumes the specified transfer geometry; it does
  not model an extra residual in making that transfer.

- **Ideal corner angle.** If $v\ge l>0$, $w>0$, $d\ge0$, then
  $$|e/v-d/w|\le (|e-d|+(d/w)|v-w|)/l.$$
  With $0\le d<w$ and $0\le e<v$, the existing literal
  corner-fold geometry and arctangent bound multiply this expression
  by 2 to bound the angle error in radians. This is not a bound on
  independent execution errors in the final angular crease.

The controls include a repeated structural mark, an unequal-rectangle
square-map substitution refusal, a nonzero angular-uncertainty
instance, a degenerate width band, and an illegal prefix rejected
without clipping. They supplement rather than replace existing tests.

## 4. Source binding and replay

The width report uses an independent exact dimensional implementation
to check the normalized computation, including all rational cell
endpoints, exact extrema, literal program, original source base,
settings, budget counters, residual indices and parent certificate
digest. Coherently altered program, depth, target/settings, omitted
mesh sample, or altered bound is refused by exact reconstruction.
The supplied query must be independent of the candidate answer.
The generated Lean witness also checks the specific indexed program
against the already-defined `Search.Settings` and original evaluator.
Python arithmetic alone is not a Lean proof.

The report's `fraction_exact_mm` is non-null only for the two
special recipes and target fraction under their proved domain
hypotheses. For other cases use the rigorous lower/upper
enclosure, not the last sample or an assumed endpoint maximum.

```sh
lake build
python3 -m unittest discover -s research/scripts -p 'test_calibration*.py' -v
lake env lean research/scripts/calibration_width_controls.lean
set -o pipefail
lake env lean research/scripts/calibration_width_axioms.lean | \
  python3 research/scripts/check_spectre_axioms.py research/scripts/calibration_width_axioms.lean

tmp=$(mktemp -d)
python3 research/scripts/calibration_profiles.py --output "$tmp/fraction.json"
python3 research/scripts/calibration_width.py "$tmp/fraction.json" --case fraction \
  --output "$tmp/x7.json" --lean-output "$tmp/x7.lean"
python3 research/scripts/calibration_width.py "$tmp/fraction.json" --case fraction \
  --program half half far --output "$tmp/x5.json" --lean-output "$tmp/x5.lean"
for name in x5 x7; do
  lake env lean "$tmp/$name.lean" | \
    python3 research/scripts/check_spectre_axioms.py "$tmp/$name.lean"
done
```

For other queries use an independently supplied `--expected-settings`
object. The CLI bounds the depth at 8 to keep certificate generation
and ordinary kernel replay bounded; the mathematical theorem is for
all finite depths. Reproduction of the previous complete paid-depth
catalogue is described in [calibration III](manufacturing-calibration-search.md).

No paper observations have been collected by this increment. The
printed six-arm validation protocol, scale checks, pilot/holdout
separation and measurement uncertainty boundaries remain those of
[calibration II](manufacturing-calibration-profiles.md). Supplied
residual limits and modeled paper-fold charges are assumptions to
validate experimentally, not demonstrated manufacturing accuracy.
General shared-mark/angle or unequal-rectangle program synthesis,
exact width-dependent selector optimality, execution/thickness/
layer interactions and empirical calibration remain separate obligations.

**Subsequent proposed optimizer:** [calibration V](manufacturing-calibration-optimizer.md)
develops a full polynomial-pair width state and exact-or-enclosed
reranking. The scope and verification record of this historical #14
increment remain as stated above.
