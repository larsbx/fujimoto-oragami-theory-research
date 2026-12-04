module

public import FujimotoOrigami.AngleErrors
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Side-division angle errors, bounded in degrees

`AngleErrors` proves the *sign* of each approximation error in Fujimoto's table (p. 46).
Here we bound the *size*, in degrees:

| polygon  | fold angle      | ideal     | error (true) | proved bound |
|----------|-----------------|-----------|--------------|--------------|
| pentagon | `arctan 3`      | `72°`     | `0.43°`      | `< 0.5°`     |
| hexagon  | `arctan (5/3)`  | `60°`     | `0.96°`      | `< 1°`       |
| heptagon | `arctan (9/7)`  | `51.43°`  | `0.70°`      | `< 0.75°`    |

Method: `arctan T − arctan x = arctan ((T − x)/(1 + T x))` (`arctan_add`) and
`arctan u ≤ u` turn each gap into `(sin θ − x cos θ)/(cos θ + x sin θ)`, which is algebraic
in `cos θ`; then `π > 3.14`.
-/

@[expose] public section

namespace Fujimoto

open Real

/-- Gap between an angle `θ ∈ (0, π/2)` and an arctangent below it. -/
theorem angle_sub_arctan_le {θ x : ℝ} (hx : 0 ≤ x) (h0 : 0 < θ) (hπ : θ < π / 2)
    (hle : arctan x ≤ θ) :
    θ - arctan x ≤ (sin θ - x * cos θ) / (cos θ + x * sin θ) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hTdef : tan θ = sin θ / cos θ := tan_eq_sin_div_cos θ
  have hθ : arctan (tan θ) = θ := arctan_tan (by linarith) hπ
  have hT0 : 0 ≤ tan θ := by rw [hTdef]; positivity
  have hxT : x ≤ tan θ := arctan_strictMono.le_iff_le.mp (hle.trans hθ.ge)
  have hadd := arctan_add (x := tan θ) (y := -x) (by nlinarith)
  rw [arctan_neg] at hadd
  have hu0 : 0 ≤ (tan θ + -x) / (1 - tan θ * -x) := by
    apply div_nonneg <;> nlinarith
  calc θ - arctan x = arctan ((tan θ + -x) / (1 - tan θ * -x)) := by
        rw [← hadd, hθ]; ring
    _ ≤ (tan θ + -x) / (1 - tan θ * -x) := arctan_le_self hu0
    _ = (sin θ - x * cos θ) / (cos θ + x * sin θ) := by
        have e1 : tan θ + -x = (sin θ - x * cos θ) / cos θ := by
          rw [hTdef]; field_simp; ring
        have e2 : 1 - tan θ * -x = (cos θ + x * sin θ) / cos θ := by
          rw [hTdef]; field_simp; ring
        rw [e1, e2, div_div_div_cancel_right₀ hc.ne']

/-- Gap between an arctangent and an angle `θ ∈ (0, π/2)` below it. -/
theorem arctan_sub_angle_le {θ x : ℝ} (hx : 0 ≤ x) (h0 : 0 < θ) (hπ : θ < π / 2)
    (hle : θ ≤ arctan x) :
    arctan x - θ ≤ (x * cos θ - sin θ) / (cos θ + x * sin θ) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hTdef : tan θ = sin θ / cos θ := tan_eq_sin_div_cos θ
  have hθ : arctan (tan θ) = θ := arctan_tan (by linarith) hπ
  have hT0 : 0 ≤ tan θ := by rw [hTdef]; positivity
  have hxT : tan θ ≤ x := arctan_strictMono.le_iff_le.mp (hθ.le.trans hle)
  have hadd := arctan_add (x := x) (y := -tan θ) (by nlinarith)
  rw [arctan_neg] at hadd
  have hu0 : 0 ≤ (x + -tan θ) / (1 - x * -tan θ) := by
    apply div_nonneg <;> nlinarith
  calc arctan x - θ = arctan ((x + -tan θ) / (1 - x * -tan θ)) := by
        rw [← hadd, hθ]; ring
    _ ≤ (x + -tan θ) / (1 - x * -tan θ) := arctan_le_self hu0
    _ = (x * cos θ - sin θ) / (cos θ + x * sin θ) := by
        have e1 : x + -tan θ = (x * cos θ - sin θ) / cos θ := by
          rw [hTdef]; field_simp; ring
        have e2 : 1 - x * -tan θ = (cos θ + x * sin θ) / cos θ := by
          rw [hTdef]; field_simp; ring
        rw [e1, e2, div_div_div_cancel_right₀ hc.ne']

/-- **Pentagon.** `0 < 72° − arctan 3 < 0.5°`. -/
theorem pentagon_error : 0 < 2 * π / 5 - arctan 3 ∧ 2 * π / 5 - arctan 3 < π / 360 := by
  refine ⟨by linarith [pentagon_angle], ?_⟩
  set θ := 2 * π / 5 with hθ
  have h0 : 0 < θ := by positivity
  have hπ : θ < π / 2 := by linarith [pi_pos]
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsc : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hcv : cos θ = (√5 - 1) / 4 := cos_two_pi_div_five
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 : 0 ≤ √5 := sqrt_nonneg 5
  have ha : (2236 / 1000 : ℝ) < √5 := by nlinarith
  have hc_lb : (309 / 1000 : ℝ) < cos θ := by rw [hcv]; linarith
  have hgap := angle_sub_arctan_le (by norm_num : (0 : ℝ) ≤ 3) h0 hπ pentagon_angle.le
  set k : ℝ := 314 / 36000
  -- `s (1 − 3k) < c (3 + k)`, compared through squares
  have hsq : (sin θ * (1 - 3 * k)) ^ 2 < (cos θ * (3 + k)) ^ 2 := by
    simp only [k]; nlinarith
  have hlin : sin θ * (1 - 3 * k) < cos θ * (3 + k) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hratio : (sin θ - 3 * cos θ) / (cos θ + 3 * sin θ) < k := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hk : k < π / 360 := by simp only [k]; linarith [pi_gt_d2]
  linarith

/-- **Hexagon.** `0 < 60° − arctan (5/3) < 1°`. -/
theorem hexagon_error :
    0 < π / 3 - arctan (5 / 3) ∧ π / 3 - arctan (5 / 3) < π / 180 := by
  refine ⟨by linarith [hexagon_angle], ?_⟩
  have h0 : 0 < π / 3 := by positivity
  have hπ : π / 3 < π / 2 := by linarith [pi_pos]
  have hgap := angle_sub_arctan_le (by norm_num : (0 : ℝ) ≤ 5 / 3) h0 hπ hexagon_angle.le
  rw [cos_pi_div_three, sin_pi_div_three] at hgap
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := sqrt_nonneg 3
  have hb : √3 < 17321 / 10000 := by nlinarith
  set k : ℝ := 314 / 18000
  have hratio : (√3 / 2 - 5 / 3 * (1 / 2)) / (1 / 2 + 5 / 3 * (√3 / 2)) < k := by
    rw [div_lt_iff₀ (by positivity)]; simp only [k]; nlinarith
  have hk : k < π / 180 := by simp only [k]; linarith [pi_gt_d2]
  linarith

/-- `cos (2π/7) < 0.6236`: the cubic `8c³ + 4c² − 4c − 1` is increasing past `0.614`. -/
theorem cos_two_pi_div_seven_lt : cos (2 * π / 7) < 6236 / 10000 := by
  have hp := cos_two_pi_div_seven_poly
  have hlb := cos_two_pi_div_seven_gt
  set c := cos (2 * π / 7)
  by_contra hle
  replace hle := not_lt.mp hle
  nlinarith [mul_le_mul hle hle (by norm_num) (by linarith), sq_nonneg (c - 6236 / 10000)]

/-- **Heptagon.** `0 < arctan (9/7) − 360°/7 < 0.75°`. -/
theorem heptagon_error :
    0 < arctan (9 / 7) - 2 * π / 7 ∧ arctan (9 / 7) - 2 * π / 7 < π / 240 := by
  refine ⟨by linarith [heptagon_angle], ?_⟩
  set θ := 2 * π / 7 with hθ
  have h0 : 0 < θ := by positivity
  have hπ : θ < π / 2 := by linarith [pi_pos]
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsc : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hub : cos θ < 6236 / 10000 := cos_two_pi_div_seven_lt
  have hgap := arctan_sub_angle_le (by norm_num : (0 : ℝ) ≤ 9 / 7) h0 hπ heptagon_angle.le
  set k : ℝ := 314 / 24000
  -- `c (9 − 7k) < s (7 + 9k)`, compared through squares
  have hsq : (cos θ * (9 - 7 * k)) ^ 2 < (sin θ * (7 + 9 * k)) ^ 2 := by
    simp only [k]; nlinarith
  have hlin : cos θ * (9 - 7 * k) < sin θ * (7 + 9 * k) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hratio : (9 / 7 * cos θ - sin θ) / (cos θ + 9 / 7 * sin θ) < k := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [hlin]
  have hk : k < π / 240 := by simp only [k]; linarith [pi_gt_d2]
  linarith

end Fujimoto

end
