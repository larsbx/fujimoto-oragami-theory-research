module

public import FujimotoOrigami.LineMethod
public import FujimotoOrigami.AngleErrors

/-!
# The 22.5°-line method: signs of the pentagon and heptagon errors

`LineMethod` shows that lines 6 and 8 give the hexagon and octagon exactly, and that in
general `∠DOC = arctan (p/q)` for the landing point `I' = (p, q)`. Lines 5 and 7 make
22.5° with line 6, so their slope is `±cot 22.5° = ±(1 + √2)`. This file proves:

* `line_five_under` : `arctan (p/q) < π/5` — the pentagon's `2∠DOC ≈ 71.71°` undershoots
  `72°` (Fujimoto: `35.85° × 2`);
* `line_seven_over` : `π/7 < arctan (p/q)` — the heptagon's `2∠DOC ≈ 51.80°` overshoots
  `51.43°`.

Each reduces, through `p² + q² = 2p` (the landing circle about `ウ`), to a polynomial
inequality in `√2`, `√5` and `cos (π/7)`.
-/

@[expose] public section

namespace Fujimoto

open Real

/-- `1 + (p/q)² = 2p/q²` on the landing circle `p² + q² = 2p`. -/
theorem one_add_ratio_sq {p q : ℝ} (hq : q ≠ 0) (hc : p ^ 2 + q ^ 2 = 2 * p) :
    1 + (p / q) ^ 2 = 2 * p / q ^ 2 := by
  field_simp; linear_combination hc

/-- **Line 5: the pentagon undershoots.** `I' = (p, q)` on the circle about `ウ`, on the
line through `O` with slope `1 + √2`, right of the centre line. -/
theorem line_five_under {p q : ℝ} (hcirc : (p - 1) ^ 2 + q ^ 2 = 1)
    (hline : q - 1 / 2 = (1 + √2) * (p - 1 / 2)) (hp : 1 / 2 < p) :
    arctan (p / q) < π / 5 := by
  set r := √2
  have hr : r ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 14143 / 10000 := by nlinarith
  have hr2 : 14142 / 10000 < r := by nlinarith
  set u := p - 1 / 2 with hu
  have hquad : (4 + 2 * r) * u ^ 2 + r * u - 1 / 2 = 0 := by
    have hq' : q = 1 / 2 + (1 + r) * u := by linarith
    rw [hq'] at hcirc
    linear_combination hcirc - u ^ 2 * hr
  have hu0 : 0 < u := by linarith
  have hu19 : u < 19 / 100 := by nlinarith
  have hq : 0 < q := by nlinarith
  have hc2 : p ^ 2 + q ^ 2 = 2 * p := by linear_combination hcirc
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 : 0 ≤ √5 := sqrt_nonneg 5
  have h5u : √5 < 22361 / 10000 := by nlinarith
  apply arctan_lt_of_cos_lt (by positivity) (by linarith [pi_pos])
  rw [cos_pi_div_five]
  apply lt_cos_arctan
  rw [one_add_ratio_sq hq.ne' hc2, ← mul_div_assoc, div_lt_one (by positivity)]
  nlinarith

/-- `cos (2π/7) > 0.62`. -/
theorem cos_two_pi_div_seven_gt' : (62 / 100 : ℝ) < cos (2 * π / 7) := by
  have hp := cos_two_pi_div_seven_poly
  set c := cos (2 * π / 7)
  have hc0 : 0 < c := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [pi_pos]
  by_contra hle
  replace hle := not_lt.mp hle
  nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg c), sq_nonneg c, mul_pos hc0 hc0]

/-- `cos (π/7) > 0.9`, from `cos (2π/7) = 2 cos² (π/7) − 1`. -/
theorem cos_pi_div_seven_gt : (9 / 10 : ℝ) < cos (π / 7) := by
  have h2 : cos (2 * π / 7) = 2 * cos (π / 7) ^ 2 - 1 := by
    rw [show 2 * π / 7 = 2 * (π / 7) by ring, cos_two_mul]
  have hlb := cos_two_pi_div_seven_gt'
  have hc0 : 0 < cos (π / 7) := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [pi_pos]
  nlinarith

/-- **Line 7: the heptagon overshoots.** `I' = (p, q)` on the circle about `ウ`, on the
line through `O` with slope `−(1 + √2)`, left of the centre line. -/
theorem line_seven_over {p q : ℝ} (hcirc : (p - 1) ^ 2 + q ^ 2 = 1)
    (hline : q - 1 / 2 = -(1 + √2) * (p - 1 / 2)) (hp : p < 1 / 2) :
    π / 7 < arctan (p / q) := by
  set r := √2
  have hr : r ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 141422 / 100000 := by nlinarith
  have hr2 : 141421 / 100000 < r := by nlinarith
  set u := p - 1 / 2 with hu
  have hquad : (4 + 2 * r) * u ^ 2 - (2 + r) * u - 1 / 2 = 0 := by
    have hq' : q = 1 / 2 - (1 + r) * u := by linarith
    rw [hq'] at hcirc
    linear_combination hcirc - u ^ 2 * hr
  have hu0 : u < 0 := by linarith
  -- the quadratic is decreasing for `u < 0`; it changes sign on `(−0.1185, −0.1183)`
  have hlo : -1185 / 10000 < u := by nlinarith
  have hhi : u < -1183 / 10000 := by nlinarith
  have hq : 0 < q := by nlinarith
  have hp0 : 0 < p := by linarith
  have hc2 : p ^ 2 + q ^ 2 = 2 * p := by linear_combination hcirc
  apply lt_arctan_of_lt_cos (by positivity) (by positivity) (by linarith [pi_pos])
  calc cos (arctan (p / q)) < 9 / 10 := by
        apply cos_arctan_lt (by norm_num)
        rw [one_add_ratio_sq hq.ne' hc2, ← mul_div_assoc, one_lt_div (by positivity)]
        nlinarith
    _ < cos (π / 7) := cos_pi_div_seven_gt

end Fujimoto

end
