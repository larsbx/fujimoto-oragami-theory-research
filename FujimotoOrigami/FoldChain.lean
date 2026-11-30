module

public import FujimotoOrigami.TwistOrigami
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Chaining the division map — Fibonacci ratios and the golden section

Every division method in `TwistOrigami` realises `φ(a) = 1/(1+a)`. Feeding the new
division back in as the next `a` is a *fold chain*. This file proves:

* `phi_iterate_zero` — from an edge (`a = 0`) the chain is exactly `Fₙ / Fₙ₊₁`;
* `phi_sub_golden`, `phi_iterate_error` — finite-regime law: with `g² + g = 1`, `g > 0`
  (so `g = (√5 − 1)/2`), each fold multiplies the error by at most `g ≈ 0.618`, and the
  marks alternate sides of `g`;
* `fib_ratio_error` — hence `|Fₙ/Fₙ₊₁ − g| ≤ gⁿ⁺¹` for every `n`;
* `phi_tendsto` — over ℝ the chain converges to `g` from every `a₀ ≥ 0`.
-/

@[expose] public section

namespace Fujimoto

open Filter Topology

/-- The Fujimoto division map. -/
def phi {K : Type*} [Field K] (a : K) : K := 1 / (1 + a)

section Chain
variable {K : Type*} [Field K] [CharZero K]

/-- From an edge, the fold chain runs through consecutive Fibonacci ratios. -/
theorem phi_iterate_zero (n : ℕ) : phi^[n] (0 : K) = Nat.fib n / Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : (Nat.fib (n + 1) : K) ≠ 0 := by
      exact_mod_cast (Nat.fib_pos.mpr (show 0 < n + 1 by omega)).ne'
    have h2 : (Nat.fib n : K) + Nat.fib (n + 1) ≠ 0 := by
      have : (Nat.fib n + Nat.fib (n + 1) : ℕ) ≠ 0 := by
        have := Nat.fib_pos.mpr (show 0 < n + 1 by omega); omega
      exact_mod_cast this
    have h3 : (Nat.fib (n + 2) : K) = Nat.fib n + Nat.fib (n + 1) := by
      exact_mod_cast Nat.fib_add_two
    rw [h3, phi, one_add_div h1, one_div_div, add_comm (Nat.fib (n + 1) : K)]

end Chain

section Order
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem phi_nonneg {x : K} (hx : 0 ≤ x) : 0 ≤ phi x := by
  unfold phi; positivity

theorem phi_iterate_nonneg {x : K} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ phi^[n] x := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact phi_nonneg ih

end Order

section Golden
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {g : K} (hg : g ^ 2 + g = 1) (hg0 : 0 < g)
include hg hg0

omit hg0 in
/-- Exact one-step error: `φ(x) − g = −g (x − g) / (1 + x)`. -/
theorem phi_sub_golden {x : K} (hx : 0 ≤ x) : phi x - g = -g * (x - g) / (1 + x) := by
  have : (1 + x) ≠ 0 := by positivity
  unfold phi
  field_simp
  linear_combination -hg

/-- The marks alternate sides of the golden section. -/
theorem phi_alternates {x : K} (hx : 0 ≤ x) : (phi x - g) * (x - g) ≤ 0 := by
  rw [phi_sub_golden hg hx]
  have h1 : 0 < 1 + x := by positivity
  rw [div_mul_eq_mul_div, div_nonpos_iff]
  right
  exact ⟨by nlinarith [sq_nonneg (x - g)], h1.le⟩

theorem phi_error_le {x : K} (hx : 0 ≤ x) : |phi x - g| ≤ g * |x - g| := by
  rw [phi_sub_golden hg hx, abs_div, abs_mul, abs_neg, abs_of_pos hg0,
    abs_of_pos (by positivity : (0 : K) < 1 + x)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (x - g), mul_nonneg hg0.le (abs_nonneg (x - g))]

/-- **Finite-regime law.** After `n` folds the error is at most `gⁿ` times the start. -/
theorem phi_iterate_error {x : K} (hx : 0 ≤ x) (n : ℕ) :
    |phi^[n] x - g| ≤ g ^ n * |x - g| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ phi^[n] x := phi_iterate_nonneg hx n
    rw [Function.iterate_succ_apply']
    calc |phi (phi^[n] x) - g| ≤ g * |phi^[n] x - g| := phi_error_le hg hg0 hn
      _ ≤ g * (g ^ n * |x - g|) := by gcongr
      _ = g ^ (n + 1) * |x - g| := by ring

/-- The Fibonacci ratios approach the golden section at rate `gⁿ⁺¹`. -/
theorem fib_ratio_error [CharZero K] (n : ℕ) :
    |(Nat.fib n : K) / Nat.fib (n + 1) - g| ≤ g ^ (n + 1) := by
  rw [← phi_iterate_zero]
  calc |phi^[n] (0 : K) - g| ≤ g ^ n * |0 - g| := phi_iterate_error hg hg0 le_rfl n
    _ = g ^ (n + 1) := by rw [zero_sub, abs_neg, abs_of_pos hg0]; ring

end Golden

/-- Over ℝ the chain converges to the golden section from every `a₀ ≥ 0`. -/
theorem phi_tendsto {g x : ℝ} (hg : g ^ 2 + g = 1) (hg0 : 0 < g) (hx : 0 ≤ x) :
    Tendsto (fun n => phi^[n] x) atTop (𝓝 g) := by
  have hg1 : g < 1 := by nlinarith
  have hlim : Tendsto (fun n : ℕ => g ^ n * |x - g|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hg0.le hg1).mul_const |x - g|
  have hlo : Tendsto (fun n : ℕ => g - g ^ n * |x - g|) atTop (𝓝 g) := by
    simpa using (tendsto_const_nhds (x := g)).sub hlim
  have hhi : Tendsto (fun n : ℕ => g + g ^ n * |x - g|) atTop (𝓝 g) := by
    simpa using (tendsto_const_nhds (x := g)).add hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_) <;>
  · have := abs_le.mp ((phi_iterate_error hg hg0 hx n).trans le_rfl)
    dsimp only
    linarith [this.1, this.2]

end Fujimoto

end
