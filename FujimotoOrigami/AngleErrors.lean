module

public import FujimotoOrigami.TwistOrigami
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Side-division angle errors, with the trigonometry discharged

`TwistOrigami.side_points` shows that the side-division method (辺分割法, pp. 45–46) folds
angles with exact tangents `3`, `5/3`, `9/7`. `pentagon_under` and `hexagon_under` there
compare them with the ideal central angles only through the hypotheses
`tan 72° = √(5 + 2√5)` and `tan 60° = √3`. This file removes those hypotheses and proves
the three signs in Fujimoto's table directly in ℝ:

* `pentagon_angle` : `arctan 3 < 2π/5`   (71.57° < 72°)
* `hexagon_angle`  : `arctan (5/3) < π/3` (59.04° < 60°)
* `heptagon_angle` : `2π/7 < arctan (9/7)` (51.43° < 52.13°)

The comparison is made through `cos`, which is strictly decreasing on `[0, π]`.
`cos (arctan x) = 1/√(1 + x²)` and the cosines of `2π/5` and `2π/7` are pinned down by
their minimal polynomials, derived from `cos 3θ = cos 2θ` (`5θ = 2π`) and
`cos 4θ = cos 3θ` (`7θ = 2π`).
-/

@[expose] public section

namespace Fujimoto

open Real Set

/-- `arctan x < θ` once `cos θ < cos (arctan x)`, for `θ ∈ [0, π]`. -/
theorem arctan_lt_of_cos_lt {x θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π)
    (h : cos θ < cos (arctan x)) : arctan x < θ := by
  by_contra hle
  replace hle := not_lt.mp hle
  have ha0 : 0 ≤ arctan x := h0.trans hle
  have haπ : arctan x ≤ π := (arctan_lt_pi_div_two x).le.trans (by linarith [pi_pos])
  have := strictAntiOn_cos.antitoneOn ⟨h0, hπ⟩ ⟨ha0, haπ⟩ hle
  linarith

/-- `θ < arctan x` once `cos (arctan x) < cos θ`, for `x ≥ 0`, `θ ∈ [0, π]`. -/
theorem lt_arctan_of_lt_cos {x θ : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ θ) (hπ : θ ≤ π)
    (h : cos (arctan x) < cos θ) : θ < arctan x := by
  by_contra hle
  replace hle := not_lt.mp hle
  have ha0 : 0 ≤ arctan x := arctan_nonneg.mpr hx
  have := strictAntiOn_cos.antitoneOn ⟨ha0, hle.trans hπ⟩ ⟨h0, hπ⟩ hle
  linarith

/-- `c < cos (arctan x)` from the squared inequality `c² (1 + x²) < 1`. -/
theorem lt_cos_arctan {c x : ℝ} (h : c ^ 2 * (1 + x ^ 2) < 1) :
    c < cos (arctan x) := by
  rw [cos_arctan]
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt hp.le
  have hs0 : 0 < √(1 + x ^ 2) := sqrt_pos.mpr hp
  rw [lt_div_iff₀ hs0]
  rcases le_or_gt c 0 with hc | hc
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hs0.le]
  · nlinarith [mul_pos hc hs0]

/-- `cos (arctan x) < c` from the squared inequality `1 < c² (1 + x²)`. -/
theorem cos_arctan_lt {c x : ℝ} (hc : 0 ≤ c) (h : 1 < c ^ 2 * (1 + x ^ 2)) :
    cos (arctan x) < c := by
  rw [cos_arctan]
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt hp.le
  have hs0 : 0 < √(1 + x ^ 2) := sqrt_pos.mpr hp
  rw [div_lt_iff₀ hs0]
  nlinarith [mul_nonneg hc hs0.le]

/-- `cos (2π/5) = (√5 − 1)/4`. -/
theorem cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  rw [h, cos_two_mul, cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * h5

/-- **Pentagon (p. 46).** The fold angle `arctan 3 ≈ 71.57°` undershoots `72°`. -/
theorem pentagon_angle : arctan 3 < 2 * π / 5 := by
  apply arctan_lt_of_cos_lt (by positivity) (by linarith [pi_pos])
  rw [cos_two_pi_div_five]
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 : 0 ≤ √5 := sqrt_nonneg 5
  have hgt : 2 < √5 := by nlinarith
  apply lt_cos_arctan
  nlinarith

/-- **Hexagon (p. 46).** The fold angle `arctan (5/3) ≈ 59.04°` undershoots `60°`. -/
theorem hexagon_angle : arctan (5 / 3) < π / 3 := by
  apply arctan_lt_of_cos_lt (by positivity) (by linarith [pi_pos])
  rw [cos_pi_div_three]
  exact lt_cos_arctan (by norm_num)

/-- `c = cos (2π/7)` is a root of `8c³ + 4c² − 4c − 1`. -/
theorem cos_two_pi_div_seven_poly :
    8 * cos (2 * π / 7) ^ 3 + 4 * cos (2 * π / 7) ^ 2 - 4 * cos (2 * π / 7) - 1 = 0 := by
  set θ := 2 * π / 7 with hθ
  set c := cos θ
  -- `cos 4θ = cos 3θ` because `4θ = 2π − 3θ`
  have h43 : cos (4 * θ) = cos (3 * θ) := by
    have : 4 * θ = 2 * π - 3 * θ := by rw [hθ]; ring
    rw [this, cos_two_pi_sub]
  have h4 : cos (4 * θ) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    have : 4 * θ = 2 * (2 * θ) := by ring
    rw [this, cos_two_mul, cos_two_mul]
  rw [h4, cos_three_mul] at h43
  -- `(c − 1) (8c³ + 4c² − 4c − 1) = 0`, and `c ≠ 1`
  have hc1 : c < 1 := by
    have hθ0 : 0 < θ := by rw [hθ]; positivity
    have hθπ : θ ≤ π := by rw [hθ]; linarith [pi_pos]
    have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hθ0.le, hθπ⟩ hθ0
    simpa using this
  have hprod : (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 := by
    linear_combination h43
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) hc1.ne
  · exact h

/-- `307/500 < cos (2π/7)`. -/
theorem cos_two_pi_div_seven_gt : (307 / 500 : ℝ) < cos (2 * π / 7) := by
  have hp := cos_two_pi_div_seven_poly
  set c := cos (2 * π / 7)
  have hc0 : 0 < c := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [pi_pos]
  by_contra hle
  replace hle := not_lt.mp hle
  -- on `(0, 307/500]` the cubic is negative: it is below the convex quadratic
  -- `(8 · 307/500 + 4) c² − 4c − 1`, which is negative at both ends.
  nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg c), sq_nonneg c,
    mul_pos hc0 hc0]

/-- **Heptagon (p. 46).** The fold angle `arctan (9/7) ≈ 52.13°` overshoots `360°/7`. -/
theorem heptagon_angle : 2 * π / 7 < arctan (9 / 7) := by
  apply lt_arctan_of_lt_cos (by norm_num) (by positivity) (by linarith [pi_pos])
  calc cos (arctan (9 / 7)) < 307 / 500 := cos_arctan_lt (by norm_num) (by norm_num)
    _ < cos (2 * π / 7) := cos_two_pi_div_seven_gt

end Fujimoto

end
