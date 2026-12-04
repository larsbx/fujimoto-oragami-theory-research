module

public import FujimotoOrigami.LineMethodSigns
public import FujimotoOrigami.AngleDegrees

/-!
# The 22.5°-line method: errors bounded in degrees

`LineMethodSigns` proves that line 5 undershoots and line 7 overshoots. Here the size:

| line | polygon  | `2∠DOC` | ideal    | error (true) | proved bound |
|------|----------|---------|----------|--------------|--------------|
| 5    | pentagon | 71.71°  | 72°      | 0.29°        | `< 0.3°`     |
| 7    | heptagon | 51.80°  | 51.43°   | 0.37°        | `< 0.4°`     |

Both use `arctan T − arctan x = arctan ((T − x)/(1 + Tx))` and `arctan u ≤ u`
(`angle_sub_arctan_le`, `arctan_sub_angle_le`), then interval bounds on `√2`, `√5`,
`cos (π/7)` and the landing point.
-/

@[expose] public section

namespace Fujimoto

open Real

/-- Clear the inner fraction: `(s − (p/q) c)/(c + (p/q) s) = (s q − c p)/(c q + s p)`. -/
theorem ratio_clear {s c p q : ℝ} (hq : 0 < q) :
    (s - p / q * c) / (c + p / q * s) = (s * q - c * p) / (c * q + s * p) := by
  have h1 : c + p / q * s = (c * q + s * p) / q := by field_simp
  rw [h1]
  field_simp

theorem ratio_clear' {s c p q : ℝ} (hq : 0 < q) :
    (p / q * c - s) / (c + p / q * s) = (c * p - s * q) / (c * q + s * p) := by
  have h1 : c + p / q * s = (c * q + s * p) / q := by field_simp
  rw [h1]
  field_simp

/-- A positive root of `A u² + B u = C` (`A, B ≥ 0`) lies above any `a` where the
left side is still below `C`. -/
theorem root_gt {A B C u a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u)
    (hroot : A * u ^ 2 + B * u = C) (hval : A * a ^ 2 + B * a < C) : a < u := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : A * u ^ 2 ≤ A * a ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h 2) hA
  have h2 : B * u ≤ B * a := mul_le_mul_of_nonneg_left h hB
  linarith

/-- …and below any `b ≥ 0` where the left side already exceeds `C`. -/
theorem root_lt {A B C u b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hroot : A * u ^ 2 + B * u = C) (hval : C < A * b ^ 2 + B * b) : u < b := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : A * b ^ 2 ≤ A * u ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h 2) hA
  have h2 : B * b ≤ B * u := mul_le_mul_of_nonneg_left h hB
  linarith

/-- **Line 5: `0 < 72° − 2∠DOC < 0.3°`.** -/
theorem line_five_error {p q : ℝ} (hcirc : (p - 1) ^ 2 + q ^ 2 = 1)
    (hline : q - 1 / 2 = (1 + √2) * (p - 1 / 2)) (hp : 1 / 2 < p) :
    0 < π / 5 - arctan (p / q) ∧ π / 5 - arctan (p / q) < π / 1200 := by
  have hunder := line_five_under hcirc hline hp
  refine ⟨by linarith, ?_⟩
  set r := √2
  have hr : r ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1414214 / 1000000 := by nlinarith
  have hr2 : 1414213 / 1000000 < r := by nlinarith
  set u := p - 1 / 2 with hu
  have hq' : q = 1 / 2 + (1 + r) * u := by linarith
  have hquad : (4 + 2 * r) * u ^ 2 + r * u - 1 / 2 = 0 := by
    rw [hq'] at hcirc; linear_combination hcirc - u ^ 2 * hr
  have hu0 : 0 < u := by linarith
  have hroot : (4 + 2 * r) * u ^ 2 + r * u = 1 / 2 := by linarith
  have hul : 18618 / 100000 < u :=
    root_gt (by linarith) hr0.le hu0.le hroot (by nlinarith)
  have huu : u < 18619 / 100000 :=
    root_lt (by linarith) hr0.le (by norm_num) hroot (by nlinarith)
  have hwl : (1 + 1414213 / 1000000) * (18618 / 100000) < (1 + r) * u :=
    mul_lt_mul'' (by linarith) hul (by norm_num) (by norm_num)
  have hwu : (1 + r) * u < (1 + 1414214 / 1000000) * (18619 / 100000) :=
    mul_lt_mul'' (by linarith) huu (by linarith) hu0.le
  have hq : 0 < q := by linarith
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 : 0 ≤ √5 := sqrt_nonneg 5
  have h5l : 2236067 / 1000000 < √5 := by nlinarith
  have h5u : √5 < 2236068 / 1000000 := by nlinarith
  set θ := π / 5 with hθ
  have h0 : 0 < θ := by positivity
  have hπ : θ < π / 2 := by linarith [pi_pos]
  have hc : cos θ = (1 + √5) / 4 := cos_pi_div_five
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hsc : sin θ ^ 2 = (5 - √5) / 8 := by
    have := sin_sq_add_cos_sq θ; rw [hc] at this; linear_combination this - (1 / 16 : ℝ) * h5
  have hc2 : ((1 + √5) / 4) ^ 2 = (3 + √5) / 8 := by linear_combination (1 / 16 : ℝ) * h5
  have hgap := angle_sub_arctan_le (div_nonneg (by linarith) hq.le) h0 hπ hunder.le
  rw [ratio_clear hq] at hgap
  set k : ℝ := 314 / 120000
  have hk : k < π / 1200 := by simp only [k]; linarith [pi_gt_d2]
  -- `s (q − k p) < c (p + k q)`, through squares and interval bounds
  have hA0 : 0 < q - k * p := by simp only [k]; linarith
  have hAu : q - k * p < 94771 / 100000 := by simp only [k]; linarith
  have hBl : 68866 / 100000 < p + k * q := by simp only [k]; linarith
  have hsq : (sin θ * (q - k * p)) ^ 2 < (cos θ * (p + k * q)) ^ 2 := by
    rw [mul_pow, mul_pow, hsc, hc, hc2]
    calc (5 - √5) / 8 * (q - k * p) ^ 2
        ≤ (5 - 2236067 / 1000000) / 8 * (94771 / 100000) ^ 2 := by
          apply mul_le_mul (by linarith) (pow_le_pow_left₀ hA0.le hAu.le 2) (by positivity)
            (by norm_num)
      _ < (3 + 2236067 / 1000000) / 8 * (68866 / 100000) ^ 2 := by norm_num
      _ ≤ (3 + √5) / 8 * (p + k * q) ^ 2 := by
          apply mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) hBl.le 2)
            (by positivity) (by positivity)
  have hlin : sin θ * (q - k * p) < cos θ * (p + k * q) :=
    lt_of_pow_lt_pow_left₀ 2 (by rw [hc]; nlinarith) hsq
  have hratio : (sin θ * q - cos θ * p) / (cos θ * q + sin θ * p) < k := by
    rw [div_lt_iff₀ (by rw [hc]; positivity)]; nlinarith [hlin]
  linarith

/-- `cos (π/7)` is a root of `8c³ − 4c² − 4c + 1`, from `cos 4θ = −cos 3θ` (`7θ = π`). -/
theorem cos_pi_div_seven_poly :
    8 * cos (π / 7) ^ 3 - 4 * cos (π / 7) ^ 2 - 4 * cos (π / 7) + 1 = 0 := by
  set θ := π / 7 with hθ
  set c := cos θ
  have h43 : cos (4 * θ) = -cos (3 * θ) := by
    have : 4 * θ = π - 3 * θ := by rw [hθ]; ring
    rw [this, cos_pi_sub]
  have h4 : cos (4 * θ) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, cos_two_mul, cos_two_mul]
  rw [h4, cos_three_mul] at h43
  have hc0 : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hprod : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
    linear_combination h43
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · exact h

/-- `cos (π/7) < 0.901`. -/
theorem cos_pi_div_seven_lt : cos (π / 7) < 901 / 1000 := by
  have hp := cos_pi_div_seven_poly
  have hlb := cos_pi_div_seven_gt
  set c := cos (π / 7)
  by_contra hle
  replace hle := not_lt.mp hle
  nlinarith [mul_le_mul hle hle (by norm_num) (by linarith), sq_nonneg (c - 901 / 1000)]

/-- **Line 7: `0 < 2∠DOC − 360°/7 < 0.4°`.** -/
theorem line_seven_error {p q : ℝ} (hcirc : (p - 1) ^ 2 + q ^ 2 = 1)
    (hline : q - 1 / 2 = -(1 + √2) * (p - 1 / 2)) (hp : p < 1 / 2) :
    0 < arctan (p / q) - π / 7 ∧ arctan (p / q) - π / 7 < π / 900 := by
  have hover := line_seven_over hcirc hline hp
  refine ⟨by linarith, ?_⟩
  set r := √2
  have hr : r ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1414214 / 1000000 := by nlinarith
  have hr2 : 1414213 / 1000000 < r := by nlinarith
  set u := p - 1 / 2 with hu
  have hq' : q = 1 / 2 - (1 + r) * u := by linarith
  have hquad : (4 + 2 * r) * u ^ 2 - (2 + r) * u - 1 / 2 = 0 := by
    rw [hq'] at hcirc; linear_combination hcirc - u ^ 2 * hr
  have hu0 : u < 0 := by linarith
  have hroot : (4 + 2 * r) * (-u) ^ 2 + (2 + r) * (-u) = 1 / 2 := by linear_combination hquad
  have hvl : 118406 / 1000000 < -u :=
    root_gt (by linarith) (by linarith) (by linarith) hroot (by nlinarith)
  have hvu : -u < 118407 / 1000000 :=
    root_lt (by linarith) (by linarith) (by norm_num) hroot (by nlinarith)
  have hwl : (1 + 1414213 / 1000000) * (118406 / 1000000) < (1 + r) * (-u) :=
    mul_lt_mul'' (by linarith) hvl (by norm_num) (by norm_num)
  have hwu : (1 + r) * (-u) < (1 + 1414214 / 1000000) * (118407 / 1000000) :=
    mul_lt_mul'' (by linarith) hvu (by linarith) (by linarith)
  have hq : 0 < q := by nlinarith
  have hp0 : 0 < p := by linarith
  set θ := π / 7 with hθ
  have h0 : 0 < θ := by positivity
  have hπ : θ < π / 2 := by linarith [pi_pos]
  have hcl : 9 / 10 < cos θ := cos_pi_div_seven_gt
  have hcu : cos θ < 901 / 1000 := cos_pi_div_seven_lt
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hsc : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hsl : 4338 / 10000 < sin θ := by nlinarith
  have hgap := arctan_sub_angle_le (div_nonneg hp0.le hq.le) h0 hπ hover.le
  rw [ratio_clear' hq] at hgap
  set k : ℝ := 314 / 90000
  have hk : k < π / 900 := by simp only [k]; linarith [pi_gt_d2]
  -- `c (p − k q) < s (q + k p)`, from the interval bounds
  have hA0 : 0 < p - k * q := by simp only [k]; nlinarith
  have hAu : p - k * q < 378857 / 1000000 := by simp only [k]; nlinarith
  have hBl : 787185 / 1000000 < q + k * p := by simp only [k]; nlinarith
  have hlin : cos θ * (p - k * q) < sin θ * (q + k * p) := by
    calc cos θ * (p - k * q) < 901 / 1000 * (378857 / 1000000) := by
          apply mul_lt_mul'' hcu hAu (by linarith) hA0.le
      _ < 4338 / 10000 * (787185 / 1000000) := by norm_num
      _ < sin θ * (q + k * p) := by
          apply mul_lt_mul'' hsl hBl (by norm_num) (by norm_num)
  have hratio : (cos θ * p - sin θ * q) / (cos θ * q + sin θ * p) < k := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [hlin]
  linarith

end Fujimoto

end
