module

public import FujimotoOrigami.RectangleMethods

/-!
# Polygons on the edge of a strip (pp. 48–49)

## Pentagon on the paper's edge (p. 48, second method)
Strip of height `1`, `ウ = (0,0)`, `エ = (0,1)`, `イ` far to the left.
1. Lay `ウエ` onto `アエ`: the 45° crease from `エ` hits the bottom at `A = (−1, 0)`.
   Lay `Aイ` onto `Aエ`: the bisector at `A` meets the top edge at `B = (−√2, 1)`.
2. With `ウ` as pivot fold `B` onto the bottom edge, at `B' = (−√3, 0)`. The crease
   meets the centre line `y = ½` at `D = (−(√2 + √3)/2, ½)`.
3. Fold `ウ` onto `D`: the crease meets the bottom at `F = (−√3/2, 0)`, and
   `∠ウFG = ∠DFG` has `tan = 1/√2`, i.e. `arctan (1/√2) ≈ 35.26°` (Fujimoto: 35.26°),
   under the ideal `36°`.

The same angle `arctan (1/√2)` is the decagon's, doubled (`decagon_rect`, p. 51).

## Hexagon from a strip (p. 49)
Fold the corner `ア = (0,1)` onto the centre line about `イ = (0,0)`; the crease meets the
top at `A = (e, 1)` with `3e² = 1`. Laying `Aエ` onto `Aイ` and repeating along the strip
gives `B = (2e, 0)`, `C = (3e, 1)`, `D = (4e, 0)`: a row of **exact** equilateral
triangles, whose common vertex `B` is the hexagon's centre.
-/

@[expose] public section

namespace Fujimoto

open Real

section EdgePentagon
variable {r t : ℝ} (hr : r ^ 2 = 2) (ht : t ^ 2 = 3)
include hr ht

omit ht in
/-- **Step 1.** `B = (−√2, 1)` is equidistant from the bottom edge and the 45° line
`y = x + 1` through `A = (−1, 0)`: it lies on the bisector at `A`. -/
theorem edge_pentagon_B : (1 : ℝ) ^ 2 * 2 = (-r - 1 + 1) ^ 2 := by
  linear_combination -hr

/-- **Step 2.** Folding `B` onto the bottom edge about `ウ` lands at `B' = (−√3, 0)`, and
`D = (−(√2 + √3)/2, ½)` is on that crease. -/
theorem edge_pentagon_D :
    d2 (0, 0) (-r, (1 : ℝ)) = d2 (0, 0) (-t, 0) ∧
      OnCrease (-r, (1 : ℝ)) (-t, 0) (-(r + t) / 2, 1 / 2) := by
  constructor
  · simp only [d2]; linear_combination hr - ht
  · simp only [OnCrease, d2]; ring

/-- **Step 3.** Folding `ウ` onto `D` creases through `F = (−√3/2, 0)`, and from `F` the
point `D` sits at `(−√2/2, ½)`: `tan ∠DFG = 1/√2`. -/
theorem edge_pentagon_F :
    OnCrease (0, 0) (-(r + t) / 2, (1 : ℝ) / 2) (-t / 2, 0) ∧
      (-(r + t) / 2 - -t / 2, (1 : ℝ) / 2 - 0) = (-r / 2, 1 / 2) := by
  constructor
  · simp only [OnCrease, d2]; linear_combination (-1 / 4 : ℝ) * hr + (1 / 4 : ℝ) * ht
  · ext <;> ring

end EdgePentagon

/-- **The edge pentagon undershoots.** `∠ウFG = arctan (1/√2) ≈ 35.26° < 36°`. -/
theorem edge_pentagon_angle : arctan (√2 / 2) < π / 5 := by
  have := decagon_rect; linarith

section Hexagon
variable {e : ℝ} (he : 3 * e ^ 2 = 1)
include he

/-- **Hexagon from a strip (p. 49).** `A = (e, 1)` is on the crease that folds `ア = (0,1)`
onto the centre line at `(3e/2, ½)` about `イ = (0,0)`; and `イ, A, B, C, D` form a row of
equilateral triangles of side `2e`. -/
theorem strip_hexagon :
    OnCrease (0, 1) (3 * e / 2, 1 / 2) (0, 0) ∧ OnCrease (0, 1) (3 * e / 2, 1 / 2) (e, 1) ∧
      d2 (0, 0) (e, 1) = 4 * e ^ 2 ∧ d2 (e, 1) (2 * e, 0) = 4 * e ^ 2 ∧
      d2 (0, 0) (2 * e, 0) = 4 * e ^ 2 ∧ d2 (2 * e, 0) (3 * e, 1) = 4 * e ^ 2 ∧
      d2 (e, 1) (3 * e, 1) = 4 * e ^ 2 ∧ d2 (3 * e, 1) (4 * e, 0) = 4 * e ^ 2 ∧
      d2 (2 * e, 0) (4 * e, 0) = 4 * e ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [OnCrease, d2] <;>
    first | ring1 | linear_combination (-3 / 4 : ℝ) * he | linear_combination (1 / 4 : ℝ) * he |
      linear_combination (-1 : ℝ) * he

end Hexagon

end Fujimoto

end
