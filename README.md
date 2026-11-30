# fujimoto-oragami-theory-research

Formal verification of the folding geometry in Shuzo Fujimoto's *Twist Origami I* (ねじり折り, reprinted 2007), in Lean 4 + Mathlib.

All results are stated over an arbitrary field of characteristic 0. Irrationals enter only as hypotheses `s ^ 2 = 2` / `s ^ 2 = 3`, so everything holds in ℝ and in any field that contains the relevant square root (e.g. the origami-constructible numbers).

## Contents

| Path | What |
| --- | --- |
| `FujimotoOrigami/TwistOrigami.lean` | Definitions and theorems (no `sorry`; axioms: `propext`, `Classical.choice`, `Quot.sound`) |
| `lab/fold-lab.html` | Standalone interactive page: division methods, convergent method, fold chain, side-division angles |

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
- `pentagon_under`, `hexagon_under`: the signs of the approximation errors.

## Reading of the source

- **Fifths, convergent method:** "fold in half" is read as halving the flap onto B₁. This is the only reading whose limit is 1/5.
- **Not formalized:**
  - Hexagon questions (a) and (b) on p. 4: the figures are too ambiguous to state.
  - The pentagon/heptagon/nonagon/decagon approximations on pp. 39–51.

## Open (exploration)

φ is the Möbius map `[[0,1],[1,1]]`. Chaining the division from an edge therefore gives Fₙ/Fₙ₊₁ and converges to the golden section (√5 − 1)/2. This is not yet formalized.

## Build

```sh
lake exe cache get   # prebuilt Mathlib
lake build
```

The toolchain is pinned in `lean-toolchain` and Mathlib is pinned in `lakefile.toml`. CI builds every push and pull request.
