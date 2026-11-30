# fujimoto-oragami-theory-research

Formal verification of the folding geometry in Shuzo Fujimoto's *Twist Origami I* (ねじり折り, reprinted 2007), in Lean 4 + Mathlib.

All results are stated over an arbitrary field of characteristic 0. Irrationals enter only as hypotheses `s ^ 2 = 2` / `s ^ 2 = 3`, so everything holds in ℝ and in any field that contains the relevant square root (e.g. the origami-constructible numbers).

## Contents

| Path | What |
| --- | --- |
| `FujimotoOrigami/TwistOrigami.lean` | The booklet's constructions: division methods, convergent method, √2 and √3 families, side division |
| `FujimotoOrigami/FoldChain.lean` | The fold chain: Fibonacci ratios, error law, and convergence to the golden section |
| `FujimotoOrigami/BinaryFolds.lean` | Finite-regime normal form of fold programs: reachability, cycle limits, odd-denominator completeness, cycle-length lower bound |
| `FujimotoOrigami/AngleErrors.lean` | The side-division angle errors proved in ℝ with no trigonometric hypotheses |
| `research/finite-regime.md` | Research scaffold: the approximations compared after finitely many folds, with open obligations |
| `lab/fold-lab.html` | Standalone interactive page: division methods, convergent method, fold chain, side-division angles |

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
- `hex_rot`, `hex_side`, `hex_inscribed`, `hex_touches`: the largest regular hexagon in a square (pp. 3–4), with BG = (√3 − 1)/2.

**5. Side-division method (辺分割法, pp. 45–46).**
- `side_tan`, `side_points`: the fold angles have exact tangents 1, 3, 5/3, 9/7, matching Fujimoto's table.
- `pentagon_under`, `hexagon_under`: the signs of the approximation errors, given the ideal tangents as hypotheses.
- `pentagon_angle`, `hexagon_angle`, `heptagon_angle` (`AngleErrors.lean`): the same signs proved outright in ℝ.
  - arctan 3 < 2π/5, arctan(5/3) < π/3 and 2π/7 < arctan(9/7).
  - The minimal polynomials of cos 2π/5 and cos 2π/7 are derived inside the proofs.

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

## Reading of the source

- **Fifths, convergent method:** "fold in half" is read as halving the flap onto B₁. This is the only reading whose limit is 1/5.
- **Not formalized:**
  - Hexagon questions (a) and (b) on p. 4: the figures are too ambiguous to state.
  - The pentagon/heptagon/nonagon/decagon approximations on pp. 39–51.

## Open

The open obligations are listed in `research/finite-regime.md` §4:
- the normal form for general midpoint programs, which would make "binary is optimal" a theorem;
- the exact fold cost of p/q;
- angle errors bounded in degrees;
- the figure-dependent methods on pp. 4 and 39–51.

## Build

```sh
lake exe cache get   # prebuilt Mathlib
lake build
```

The toolchain is pinned in `lean-toolchain` and Mathlib is pinned in `lakefile.toml`. CI builds every push and pull request.
