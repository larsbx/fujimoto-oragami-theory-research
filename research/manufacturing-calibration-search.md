# Manufacturing calibration III: exact finite-search completeness

**2026-12-08 proposed increment on merged #13**
(`7c0213f520af701ffee6d8a360f6414a651d25e7`; tree
`7e4d5efa6a2817de0ce78a6af30b097211621670`). The source grammar,
residual hypotheses, width band, costs and physical experiment from #12–13
remain unchanged. This increment concerns *completeness and optimality in the
declared finite conservative model*, not unrestricted folding or manufacture.

## Exact state and recurrence

A state is $x=(v,[a,b],n,p)$: the ideal rational mark, normalized closed
residual interval, paid count and paper charge. The initial state is
$(1,[1,1],0,0)$. In a fixed valid query the half and whole-division
allowances are indexed by the number of **preceding paid operations**; free
read-end changes have zero residual and consume neither budget. Legal steps
are exactly the previously defined source interval maps with valid prefixes,
ideal containment and final charges inside the declared budgets. There is
no clipping of invalid intervals. All settings, including both exact
profiles, are explicit.

The flip is

$$
F(v,[a,b],n,p)=(1-v,[1-b,1-a],n,p).
$$

It is legal on every valid state and $F^2=\mathrm{id}$.
Cancelling an adjacent flip pair leaves the state and every continuation
unchanged. Equal full state keys determine the same next steps, legality,
residual index, budget and objectives; equality only of the nominal ratio is
insufficient.

For the exact paid-depth layers,

$$
R_0=\{x_0,F(x_0)\},\qquad
R_{n+1}=\bigcup_{x\in R_n,\ a\in\{\text{half, near, far}\}}
   \{y,F(y)\ :\ \operatorname{advance}(x,a)=y\}.
$$

Illegal transitions contribute nothing. The second equality is proved in
both directions by `layer_succ` (with `layer_zero` for the base). No paid
transition is legal beyond the cap. Even the last layer must contain the
free reorientation.

## Proof-carrying catalogue

The Python producer still uses its existing optional-flip paid-layer
deduplication and streaming Pareto selection. The independent checker
retains its own reduced-integer-pair maps and ordering; it now also exposes
each complete layer with its canonical word. The exporter requires exact
agreement of all state keys and words between those implementations.
Neither implementation is an axiom of the Lean result.

A catalogue consists of ordered leaf blocks, each labeled by its paid
depth. Every entry is a complete exact rational state and its chronological
word, with the following local obligations:

1. **Soundness/provenance:** either the initial state and empty word, or a
   checked parent reference, exact transition, and word equal to the parent
   word followed by that operation. Parent word length strictly decreases;
   induction proves every listed state reachable, including any last-depth
   and zero-budget states. No unreachable cycle can manufacture a state.
2. **Closure and optimal representatives:** for every entry, recompute all
   four decisions (half, near, far, flip). Every admitted successor must
   resolve to a listed *equal full state*, with no worse shortlex word than
   appending the operation to the source witness. An illegal transition
   must have no reference. The canonical word key is length followed by
   operation digits in the Python lexical order `far < flip < half < near`.
   Prefix replacement preserves this order after a common continuation.
   Induction on arbitrary chronological words (not normalized ones alone)
   proves closure and a no-worse representative. Exact strict state-key
   ordering inside leaves and across tree seams excludes duplicate keys.
3. **Paid-depth partition:** the checked leaf depths yield exactly the
   filtered state counts. Canonical witnesses cannot contain adjacent free
   flips, because cancellation would strictly shorten them. Thus every
   canonical witness has length at most $2n+1$. This also proves the
   literal optional-flip recurrence.
4. **Source correspondence:** `run_spec` and `run_of_checked` prove both
   directions between the search evaluator and `Profile.checked` with
   the exact indexed profile and both source `programCharge` budgets.
   `original_program_covered` states completeness in those original terms.

The checker makes no assumption about dictionary hashes, producer
iteration order, claimed counts, or the order in which candidates were
pruned. The exact state key has an injectivity theorem. Pointers are
ordinary checked tree paths and list indices, not unverified identity
tokens. Leaf checks are ordinary kernel reductions in separate modules;
the final certificate composes **all** leaf proofs and seam comparisons.
No `native_decide` or new axiom is required.

## Pareto proof and selection

Let $O(x)=(p,n,B,E,T)$ be the exact paper charge, paid count, ideal
physical bound, residual physical bound, and total physical bound. All
components are minimized. Strict dominance is componentwise weak
inequality with unequal objective vectors. Every catalogue row names a
frontier member whose vector weakly dominates it; for equal vectors the
frontier member's shortlex word must be no worse. The frontier itself
has reachable witnesses, pairwise incomparable vectors (including
refusal of equal-vector duplicates), and strict producer rank order.

Combining coverage with closure yields coverage of **every** legal word.
If a listed frontier vector were strictly dominated, its dominator's
covering vector would compare weakly with the listed vector, contradicting
the antichain unless equal; antisymmetry then rules out strict dominance.
Conversely, the covering vector for any nondominated attainable objective
must be equal to it. Tie comparisons establish the canonical witness
across all legal words with that vector. These are
`frontier_exact`, `frontier_canonical` and `frontier_distinct`.

The rank is lexicographic in ($(p,n,T,B,E,\text{length},\text{word})$).
Weak coverage implies no worse rank and preserves inclusive acceptance
$T\le\text{tolerance}$. The selected witness is checked accepted and
no worse than every accepted frontier witness, so it is minimal over **all**
accepted legal programs. If none is reported, `nothing_accepted` proves
there is no accepted legal program in this model. Only tolerance can be
rebound through `certificate_tolerance`: states, profiles, objective
vectors and proofs stay fixed, but acceptance and selection are rechecked.

## Default exact instances

The #13 query is 150 mm nominal, width [149,151] mm, target 4/5,
count cap 8, paper cap 12, half charge 1, division charge 3, and the
unchanged nonuniform profiles in [calibration II](manufacturing-calibration-profiles.md).
Both target kinds use exactly the same state layers:

| Paid depth | Distinct states |
| ---: | ---: |
| 0 | 2 |
| 1 | 2 |
| 2 | 8 |
| 3 | 32 |
| 4 | 128 |
| 5 | 416 |
| 6 | 1,344 |
| 7 | 1,856 |
| 8 | 4,736 |
| **Total** | **8,524** |

Each target kind has 14 distinct nondominated objective vectors. Their
canonical frontier words coincide for these settings; the objective
vectors and dominance assignments are nevertheless checked separately.
The least-rank accepted actual-fraction certificate at 1/4 mm and the
least-rank accepted fixed-distance certificate at 51/50 mm both use
`half, half, far, half, half, flip` (5 paid steps, 7 modeled paper folds).
Their total bounds are respectively `11747347/55457800` mm and
`14050467/13886800` mm. At fixed-distance tolerance 1/4 mm there is
no accepted certificate, also consistent with the ideal dimensional floor
4/5 mm. The generator checks the reported level counts, all 14 vectors,
acceptance flags, exact selection and alternative tolerance rather than
merely asserting these numbers.

## Evidence and refusal boundaries

The new Lean certificate is tied to an independently supplied expected
settings object (or one named baseline case), not to settings silently
accepted from a producer's answer. Canonical JSON and generated module
SHA256 digests identify exact replay inputs; they are not signatures.
The original v2 source/model/schema, trace/objective, source binding and
independent full reconstruction checks remain; original v1 and v2
physical witness controls are unchanged. Synthetic negative controls
exercise omission of free and paid states, bad successor/parent references,
forged depths, duplicate keys, longer and lexically worse reachable
witnesses, same-nominal but different-interval substitution, missing or
duplicate Pareto vectors, altered residual profile, and selection
substitution. The Python controls also check coherent question substitution
and exhaustively compare unnormalized short words including flip pairs.

The [correlated-width increment](manufacturing-calibration-width.md) separately proves sharper per-program bounds. The finite catalogue and its Pareto theorem here still use the original conservative objectives; the old state key has not been proved continuation-complete for the sharper objective.

The physical link `accepted_physical` is conditional on the supplied
whole-operation mm residual allowances, exact endpoints/read-end flips,
and a single fixed positive $L$ inside the width band. The normalized
residual box is sharp for its own model; combining lower- and upper-width
bounds is conservative for joint width/error uncertainty. Paper charges
are modeled counts, not measured folds, time or physical accuracy. No
pilot or holdout observation is inferred, no allowance is empirically
calibrated, no general shared-mark/angle or adaptive-width synthesis is
claimed, and no unequal-side, thickness, structural-safety, continuous
foldability or unrestricted arithmetic-optimality result follows.

## Reproduction

Run on the manifest-pinned Lean toolchain, from the repository root.
The module directory must be fresh. For constrained machines use one
job; the proof modules can be checked independently with bounded
parallelism (CI uses two jobs). The generated main theorem binds all
leaf proofs and is audited transitively.

```sh
lake build
python3 -m unittest discover -s research/scripts -p 'test_calibration*.py' -v
lake env lean research/scripts/calibration_search_controls.lean
set -o pipefail
lake env lean research/scripts/calibration_search_axioms.lean | \
  python3 research/scripts/check_spectre_axioms.py research/scripts/calibration_search_axioms.lean

tmp=$(mktemp -d)
python3 research/scripts/calibration_profiles.py --output "$tmp/fraction.json"
python3 research/scripts/calibration_profiles.py --target-kind nominal_distance --tolerance-mm 1.02 --output "$tmp/nominal.json"
python3 research/scripts/calibration_profiles.py --target-kind nominal_distance --output "$tmp/nominal-refused.json"
python3 research/scripts/calibration_search_certificate.py "$tmp/fraction.json" --case fraction \
  --output-dir "$tmp/fraction-proof" --replay --jobs 2
python3 research/scripts/calibration_search_certificate.py "$tmp/nominal.json" --case nominal \
  --alternate-file "$tmp/nominal-refused.json" --alternate-case nominal-refused \
  --output-dir "$tmp/nominal-proof" --replay --jobs 2
```

For other bounded queries use an independently prepared
`--expected-settings` JSON object in place of `--case`. The exporter does
not authorize increasing the existing count/paper caps. A proved
certificate implies the finite results; a failed compilation, incomplete
inventory, or missing certificate is **not** a proof of completeness.
The earlier physical, specimen and Spectre gates remain independent.
