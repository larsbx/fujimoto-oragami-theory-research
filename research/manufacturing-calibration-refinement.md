# Manufacturing calibration VI: interval-aware Pareto certificates

This increment follows the [width-function optimizer](manufacturing-calibration-optimizer.md)
on merged #14 (`9deb2dcbddc48ff45ddc0266e87daead6b32accd`).
Its predecessor's exact-only catalogue is retained and lifts into the new
checker. The state includes the complete lower-width legality/charge record
and both padded homogeneous rational polynomial pairs in inverse width.
Neither the grammar, allowed residual profiles, paid-index accounting, nor
the key equivalence is changed by objective refinement.

## 1. Adaptive, rigorously nested enclosures

Write `[l,u]` for the positive width band, `t` for the target fraction, and
`M_t` for the attained true worst absolute physical error on that band.
For the same admitted word, let the refinement of depth `n` return `[a_n,b_n]`.

- At depth zero, use the preceding two endpoint samples, whole-band sign
  check, and conservative/cell upper bound.
- At the next depth, evaluate a dyadic **physical-width** mesh for the
  same symbolic state and same chronological residual profile. Its lower
  bound is attained by one actual model trajectory. Intersect with the
  previous enclosure (max of lowers, min of uppers).
- Try the two polynomial signs at the resulting attained lower. Split
  the inverse-width interval by arithmetic bisection, equivalently
  split physical width at the harmonic midpoint `2*l*u/(l+u)`.
  Verify both signs on every covering subinterval (early success is
  permitted). Positive denominators and source legality follow from the
  original admitted state, not from an unvalidated re-normalization.
- A successful sign check closes the enclosure exactly; failure retains
  a rigorous interval. An exact enclosure is never widened.

`CalibrationWidthRefinement.lean` proves soundness and
`refinedFraction_nested`, `refinedFraction_gap`:

```text
a_n ≤ a_(n+1) ≤ M_t ≤ b_(n+1) ≤ b_n
b_n - a_n ≤ t (1-t) (u-l) / 2^n
```

It also proves `refinedUpper_no_worse`: each upper vector is no worse
than the conservative selector's vector for the same admitted word.
For nominal-distance targets, the exact endpoint total remains unchanged;
the residual objective may still need fractional refinement. The CLI's
maximum depth 8 is a resource cap, **not** a premise or a claimed bound
on the depth needed for a proof.

## 2. The semantic objective and checked interval coverage

`CalibrationWidthActual.lean` defines `Actual` using attained **real**
maxima, not a rational value assumed to equal an unresolved maximum.
It proves existence for every reached state and uniqueness independent
of the chronological word reaching that full state. The ideal bias and
the two charge components are exact; residual and total maxima are
separate (their attaining trajectories need not coincide).

`actual_refined` and `actual_sampled_lower` relate the rational
enclosures and sample lower vectors to the actual vector componentwise.
`actual_robust_iff` characterizes robustness by the attained real total
being at most tolerance. `total_accuracy`, `strict_acceptance_finite`
and `strict_refusal_finite` prove that a strict margin to a threshold
eventually has finite evidence. This does not imply finite sign closure
at equality, or finite resolution of all ties or global rank comparisons.

The interval catalogue's rows need only a checked **sampled lower**
objective vector. Every retained witness supplies a checked universal
upper. A retained candidate covers a row only when

1. the full state is identical and the candidate has a no-worse
   shortlex witness, or
2. its upper vector is componentwise at most the row's attained sample
   lower vector, with no-worse shortlex when the vectors are equal.

Equality of endpoint samples is not an identification of states. A
same-state cover remains valid with a nondegenerate enclosure because
the true objective is state-determined. An upper/lower overlap alone
is not a dominance certificate.

`CalibrationWidthIntervalCatalogue.lean` checks the root, every row's
parent, all four outgoing operations (including final-depth free flips),
paid-depth labels, strict key ordering and every tree seam, every sample
lower, and a cover pointer for every row. It proves exact reachability,
canonical shortlex representatives, unique rows and exact layer counts.
The source coverage theorem transfers the source checked literal
program with the declared paid and paper budgets.

`outer_cover` and `outer_contains_nondominated` prove that every
actual reachable objective is covered, including a no-worse canonical
witness in the equality case. The retained list need not be an antichain.
The additional exact-front gate requires exactness **only of retained
witnesses** and pairwise Pareto incomparability. With that gate, the
`exact_frontier` and `exact_front_canonical` theorems characterize
exactly all true nondominated vectors and their canonical recipes.

## 3. Three-way robust decision

Order by paper charge, paid count, true total, ideal bias, true residual,
then word length and literal lexicographic word. The decision check is
separate from the exact-front gate.

| Outcome | Required checked evidence |
| --- | --- |
| Chosen | Chosen upper total within inclusive tolerance and every retained competitor either strictly refused or rank-separated from the chosen upper (or same state and no better shortlex). |
| Refused | Every retained sampled lower total strictly exceeds tolerance. |
| Unresolved | No minimum-rank or universal-refusal claim. A separately checked safe candidate may still be given. |

`selected_robust_optimal` proves universal conditional robustness and
minimal real rank among *all* admitted robust words. `refused_all`
proves no admitted word is robust; `retained_robust` gives feasibility
without an optimality claim. These conclusions use coverage and the
actual real objective semantics, not a requirement that dominated rows
be exact or that the retained list be an exact antichain.

`CalibrationWidthRefinementBinding.lean` lifts the old exact certificate
and exact gate at depth 0, and permits rebinding only the tolerance while
keeping the same checked catalogue. Recheck the decision at the new
threshold. Inclusive equality is explicitly tested.

## 4. Bounded synthetic controls

All widths, charges and profiles below are hypothetical. The original
broad case uses `L ∈ [1,10000]` mm, nominal 20 mm, target 3/8,
tolerance 1/4 mm, four paid steps, paper cap 10, half/division cost
1/3, and paid-indexed allowance lists (mm)
`[1/20,3/50,2/25,11/100]` and `[1/5,19/100,6/25,1/10]`.

| Query | Depth | States | Unresolved rows | Retained | Exact frontier | Decision |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| broad | 0 | 78 | 2 | 4 | yes | chosen |
| broad | 1 | 78 | 0 | 4 | yes | chosen |
| broad-cheap | 0 | 80 | 4 | 13 | no | unresolved, safe witness |
| broad-cheap | 1 | 80 | 0 | 13 | yes | chosen |
| broad-cheap-select | 0 | 80 | 4 | 10 | no | chosen |
| broad-cheap-refused | 0 | 80 | 4 | 14 | no | refused |

For `broad-cheap` the alternate modeled charges are half 3, division 1,
paper cap 12. The selection control is half 2, division 1, cap 10. The
refusal control uses the cheap charges and target 3/7. Nothing in these
controls changes any physical error bound or asserts these weights are
measured fold costs.

In the original broad case the word `half far far near` has depth-zero
total enclosure

```text
[1753551/7042760, 132052573233/56342080] mm
```

The single reciprocal split at `20000/10001` mm closes both signs,
yielding exact error `1753551/7042760` mm (about 0.248986335).
The depth-zero exact frontier already excludes this unresolved vector
by rigorous coverage; the selected word is `half half flip half` with
total `49/400` mm. At depth one the number accepted increases from
two to three, without changing the frontier or the chosen recipe.
The cheap-charge variant cannot establish minimum rank at depth zero:
the safe word `far half flip half` costs 7 and has error `4/25` mm,
but the cheaper uncertain competitor prevents an optimality claim.
At depth one `half far far near` costs 6 and is selected, with the exact
error above. With half cost 2 the safe word costs 5 and is certified
optimal even with unresolved retained vectors. The conservative
lower-width selector certifies none of these broad-band queries.

### Default catalogue regression

For the original narrow-width nonuniform profile, both target kinds
retain the exact depth-zero paid layers
`[2,2,8,32,128,416,1344,1856,4736]` (8,524 states),
14 exact nondominated vectors, and the same canonical X7 witness.
At 0.21 mm (actual fraction) and 1.01 mm (fixed nominal distance), the
old conservative charge is 9 whereas the correlated charge is 7.
The exact totals are respectively `77797/372200` and
`375557/372200` mm. The preceding exact certificate and threshold
comparisons remain available; no new improvement in these already
exact default results is asserted.

## 5. Reproduction and trust boundary

Use the manifest-pinned Lean/mathlib versions. Run:

```sh
lake build
python3 -m unittest discover -s research/scripts -p 'test_calibration*.py' -v
set -euo pipefail
for inv in calibration_width_refinement_controls calibration_width_refinement_axioms; do
  lake env lean "research/scripts/$inv.lean" |
    python3 research/scripts/check_spectre_axioms.py "research/scripts/$inv.lean"
done
tmp=$(mktemp -d)
for spec in 'broad 0' 'broad 1' 'broad-cheap 0' 'broad-cheap 1' 'broad-cheap-select 0' 'broad-cheap-refused 0' 'fraction-tight 0' 'nominal-tight 0'; do
  read -r case depth <<< "$spec"
  tag="$case-$depth"
  python3 research/scripts/calibration_width_refinement.py --case "$case" --depth "$depth" \
    --output "$tmp/$tag.json" --proof-dir "$tmp/$tag-proof" --replay --jobs 1
done
```

The exact rational producer uses paid-level full-state enumeration.
The independent checker uses an all-edge shortlex heap, separate
polynomial implementation and binomial sign shifts, exact dimensional
replay at mesh widths, conservative-key projection, all cover pointers,
and all decision gates. A report is checked against separate expected
settings and refinement depth, not its self-asserted query. JSON digests
bind evidence to generated source; hashes are not signatures.
Generated ordinary Lean leaf checks and all seams validate every
reachable row. The composed Main proves coverage, reported bounds,
and only the authorized exact/selected/refusal conclusions. Each
reported unresolved vector receives a separate literal enclosure
theorem; the independently computed full-report counts are not
substituted for the kernel checks. No `native_decide`, admitted
axiom or float-based certification is used. All existing calibration
verification and specimen jobs remain in CI.

## 6. Boundaries and remaining obligations

The model fixes one unknown width per trajectory, exact endpoints and
read-end flips, nonnegative paid-indexed residual bounds, and legal
prefixes; no clipping or width resampling per operation. It is not a
physical foldability or thickness theorem, an unrestricted shared-mark
synthesis theorem, a probabilistic tolerance claim, or a validated
fabrication result. The 78-record paper validation protocol remains
unexecuted and observations remain missing. Nothing here establishes
a general endpoint-extremum theorem or guarantees exact algebraic
maxima or equal-rank comparisons are finitely decided. Further work:
exact algebraic stationary-point isolation for genuine unresolved
fractional maxima and stronger interval separation for equal-component
Pareto ties, with independently replayable certificates and continued
empirical separation.
