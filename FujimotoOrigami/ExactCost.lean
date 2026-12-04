module

public import FujimotoOrigami.ExactRegime

/-!
# The exact cost of a fraction

`ExactRegime` shows that division constructions reach every reduced `p/q ∈ (0,1]`
exactly, in at most `q − 1` steps. This file pins the cost down.

## Pure division (`PhiReach`)
* `phiReach_unique` — the number of constructions that reach a mark is unique;
* `phiReach_subLen` — it is `subLen p q`, the length of the subtractive Euclidean
  algorithm on `(p, q)`;
* `subLen_add_one` — `subLen p q + 1 = cfSum p q`, the sum of the partial quotients
  of `q/p`. So the cost is `Σ aᵢ − 1`;
* `phiReach_unit_iff` — in particular `1/q` costs exactly `q − 1`.

## Mixed: halving and division (`MixReach`)
Halving a mark (`x ↦ x/2`) is one fold, and measuring from the other end (`x ↦ 1 − x`)
is free.
* `mixReach_unit` — `1/q` is reached in `chainCost q` steps, the binary addition-chain
  cost (`1/m ↦ 1/2m` by halving, `1/m ↦ 1/(m+1)` by division);
* `chainCost_le` — `chainCost q ≤ 2k` whenever `q < 2^(k+1)`;
* `mixReach_den` — every mixed construction of `n` steps lands on some `a/b` with
  `b ≤ 2ⁿ`, so `1/q` needs at least `log₂ q` steps (`mixReach_unit_lower`).

So mixing halving with division costs between `log₂ q` and `2 log₂ q` for `1/q`, against
exactly `q − 1` for division alone: an exponential gap.
-/

@[expose] public section

namespace Fujimoto

/-! ### Uniqueness of the division count -/

theorem phiReach_iff {x : ℚ} {n : ℕ} :
    PhiReach x n ↔ (x = 1 ∧ n = 0) ∨
      (∃ y k, PhiReach y k ∧ x = y / (1 + y) ∧ n = k + 1) ∨
      (∃ y k, PhiReach y k ∧ x = 1 / (1 + y) ∧ n = k + 1) := by
  constructor
  · intro h
    cases h with
    | edge => exact Or.inl ⟨rfl, rfl⟩
    | near h => exact Or.inr (Or.inl ⟨_, _, h, rfl, rfl⟩)
    | far h => exact Or.inr (Or.inr ⟨_, _, h, rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨y, k, h, rfl, rfl⟩ | ⟨y, k, h, rfl, rfl⟩)
    · exact .edge
    · exact h.near
    · exact h.far

theorem near_lt_one {y : ℚ} (hy : 0 < y) : y / (1 + y) < 1 := by
  rw [div_lt_one (by positivity)]; linarith

theorem near_le_half {y : ℚ} (hy : 0 < y) (h1 : y ≤ 1) : y / (1 + y) ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem half_le_far {y : ℚ} (hy : 0 < y) (h1 : y ≤ 1) : 1 / 2 ≤ 1 / (1 + y) := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

theorem near_inj {y z : ℚ} (hy : 0 < y) (hz : 0 < z) (h : y / (1 + y) = z / (1 + z)) :
    y = z := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at h; linarith

theorem far_inj {y z : ℚ} (hy : 0 < y) (hz : 0 < z) (h : 1 / (1 + y) = 1 / (1 + z)) :
    y = z := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at h; linarith

/-- **The division count is unique.** -/
theorem phiReach_unique {x : ℚ} {n m : ℕ} (h : PhiReach x n) (h' : PhiReach x m) : n = m := by
  induction h generalizing m with
  | edge =>
    rcases phiReach_iff.mp h' with ⟨-, rfl⟩ | ⟨z, k, hz, hx, rfl⟩ | ⟨z, k, hz, hx, rfl⟩
    · rfl
    · exact absurd hx.symm (near_lt_one (phiReach_mem hz).1).ne
    · have := (phiReach_mem hz).1
      rw [eq_div_iff (by positivity)] at hx
      linarith
  | @near y k hy ih =>
    have ⟨hy0, hy1⟩ := phiReach_mem hy
    rcases phiReach_iff.mp h' with ⟨hx, rfl⟩ | ⟨z, j, hz, hx, rfl⟩ | ⟨z, j, hz, hx, rfl⟩
    · exact absurd hx (near_lt_one hy0).ne
    · have := near_inj hy0 (phiReach_mem hz).1 hx
      subst this
      rw [ih hz]
    · -- both sides equal 1/2, so `y = z = 1`
      have ⟨hz0, hz1⟩ := phiReach_mem hz
      have h1 := near_le_half hy0 hy1
      have h2 := half_le_far hz0 hz1
      have hyy : y / (1 + y) = 1 / 2 := by linarith [hx ▸ h2]
      have hy1' : y = 1 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)] at hyy; linarith
      have hz1' : z = 1 := by
        rw [hx, div_eq_div_iff (by positivity) (by norm_num)] at hyy; linarith
      subst hy1'; subst hz1'
      rw [ih hz]
  | @far y k hy ih =>
    have ⟨hy0, hy1⟩ := phiReach_mem hy
    rcases phiReach_iff.mp h' with ⟨hx, rfl⟩ | ⟨z, j, hz, hx, rfl⟩ | ⟨z, j, hz, hx, rfl⟩
    · rw [div_eq_iff (by positivity)] at hx; linarith
    · have ⟨hz0, hz1⟩ := phiReach_mem hz
      have h1 := near_le_half hz0 hz1
      have h2 := half_le_far hy0 hy1
      have hzz : z / (1 + z) = 1 / 2 := by linarith [hx ▸ h2]
      have hz1' : z = 1 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)] at hzz; linarith
      have hy1' : y = 1 := by
        rw [← hx, div_eq_div_iff (by positivity) (by norm_num)] at hzz; linarith
      subst hy1'; subst hz1'
      rw [ih hz]
    · have := far_inj hy0 (phiReach_mem hz).1 hx
      subst this
      rw [ih hz]

/-! ### The count is the subtractive-Euclid length -/

/-- Steps of the subtractive Euclidean algorithm on `(a, b)`, `a ≤ b`, down to `a = b`. -/
def subLen (a b : ℕ) : ℕ :=
  if _h : a = 0 ∨ b ≤ a then 0 else subLen (min a (b - a)) (max a (b - a)) + 1
termination_by a + b
decreasing_by omega

theorem subLen_step {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    subLen a b = subLen (min a (b - a)) (max a (b - a)) + 1 := by
  rw [subLen]; split_ifs with h
  · omega
  · rfl

theorem subLen_self (a : ℕ) : subLen a a = 0 := by
  rw [subLen]; simp

/-- **Exact division count.** A reduced `p/q` with `0 < p ≤ q` is reached in exactly
`subLen p q` constructions. -/
theorem phiReach_subLen : ∀ q p : ℕ, 0 < p → p ≤ q → Nat.Coprime p q →
    PhiReach ((p : ℚ) / q) (subLen p q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro p hp hpq hcop
    by_cases hpq' : p = q
    · subst hpq'
      have h1 : p = 1 := by simpa using hcop
      subst h1
      simpa [subLen_self] using PhiReach.edge
    have hlt : p < q := lt_of_le_of_ne hpq hpq'
    rw [subLen_step hp hlt]
    by_cases h2 : 2 * p ≤ q
    · rw [min_eq_left (by omega), max_eq_right (by omega)]
      have hc : Nat.Coprime p (q - p) := (Nat.coprime_sub_self_right hpq).mpr hcop
      have hr := ih (q - p) (by omega) p hp (by omega) hc
      have hval : ((p : ℚ) / ((q - p : ℕ) : ℚ)) / (1 + (p : ℚ) / ((q - p : ℕ) : ℚ)) =
          (p : ℚ) / q := by
        have hqp : ((q - p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : q - p ≠ 0)
        rw [Nat.cast_sub hpq] at hqp ⊢
        have hq : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        field_simp
        simp [hq]
      rw [← hval]
      exact hr.near
    · rw [min_eq_right (by omega), max_eq_left (by omega)]
      have hc : Nat.Coprime (q - p) p :=
        (Nat.coprime_sub_self_left hpq).mpr (Nat.Coprime.symm hcop)
      have hr := ih p hlt (q - p) (by omega) (by omega) hc
      have hval : 1 / (1 + ((q - p : ℕ) : ℚ) / (p : ℚ)) = (p : ℚ) / q := by
        have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
        rw [Nat.cast_sub hpq]
        have hq : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        field_simp
        simp [hq]
      rw [← hval]
      exact hr.far

/-- Every construction of `p/q` uses exactly `subLen p q` steps. -/
theorem phiReach_count {p q n : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hcop : Nat.Coprime p q)
    (h : PhiReach ((p : ℚ) / q) n) : n = subLen p q :=
  phiReach_unique h (phiReach_subLen q p hp hpq hcop)

/-- Sum of the partial quotients of `b/a` (Euclid's algorithm). -/
def cfSum (a b : ℕ) : ℕ :=
  if _h : a = 0 then 0 else b / a + cfSum (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

theorem subLen_mul_add {a r : ℕ} (hr : 0 < r) (hra : r < a) :
    ∀ k : ℕ, 0 < k → subLen a (k * a + r) = k + subLen r a
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by
    rw [subLen_step (by omega) (by omega), one_mul, min_eq_right (by omega),
      max_eq_left (by omega), Nat.add_sub_cancel_left]
    ring
  | k + 2, _ => by
    have e : (k + 2) * a + r - a = (k + 1) * a + r := by
      rw [add_mul, add_mul]; omega
    rw [subLen_step (by omega) (by nlinarith), e, min_eq_left (by nlinarith),
      max_eq_right (by nlinarith), subLen_mul_add hr hra (k + 1) (by omega)]
    ring

theorem subLen_one : ∀ k : ℕ, 0 < k → subLen 1 k = k - 1
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => subLen_self 1
  | k + 2, _ => by
    rw [subLen_step (by omega) (by omega), min_eq_left (by omega), max_eq_right (by omega),
      show k + 2 - 1 = k + 1 by omega, subLen_one (k + 1) (by omega)]
    omega

/-- **The count is `Σ aᵢ − 1`.** For coprime `0 < a ≤ b`, the subtractive-Euclid length
plus one is the sum of the partial quotients of `b/a`. -/
theorem subLen_add_one : ∀ a b : ℕ, 0 < a → a ≤ b → Nat.Coprime a b →
    subLen a b + 1 = cfSum a b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b ha hab hcop
    rw [cfSum]
    split_ifs with h0
    · omega
    by_cases hr : b % a = 0
    · -- `a ∣ b` and `gcd a b = 1`, so `a = 1`
      have ha1 : a = 1 := by
        have : a ∣ b := Nat.dvd_of_mod_eq_zero hr
        have := Nat.Coprime.eq_one_of_dvd hcop this
        exact this
      subst ha1
      rw [hr, cfSum, subLen_one b (by omega)]
      simp
      omega
    · have hr0 : 0 < b % a := Nat.pos_of_ne_zero hr
      have hra : b % a < a := Nat.mod_lt _ ha
      have hk : 0 < b / a := Nat.div_pos hab ha
      have hb : b = b / a * a + b % a := by rw [mul_comm]; exact (Nat.div_add_mod b a).symm
      have hc : Nat.Coprime (b % a) a := by
        rw [Nat.Coprime, ← Nat.gcd_rec]; exact hcop
      rw [hb, subLen_mul_add hr0 hra _ hk, ← hb, add_assoc,
        ih (b % a) hra a hr0 hra.le hc]

/-- `1/q` costs exactly `q − 1` division constructions. -/
theorem phiReach_unit_iff {q n : ℕ} (hq : 0 < q) :
    PhiReach ((1 : ℚ) / q) n ↔ n = q - 1 := by
  have hr := phiReach_subLen q 1 one_pos hq (Nat.coprime_one_left q)
  rw [subLen_one q hq] at hr
  push_cast at hr
  exact ⟨fun h => phiReach_unique h hr, fun h => h ▸ hr⟩

/-! ### Mixed constructions: halving and division -/

/-- `MixReach x n`: `x` is reached in `n` steps of halving or division; reading a mark
from the other end is free. -/
inductive MixReach : ℚ → ℕ → Prop
  | edge : MixReach 1 0
  | near {x n} : MixReach x n → MixReach (x / (1 + x)) (n + 1)
  | far {x n} : MixReach x n → MixReach (1 / (1 + x)) (n + 1)
  | half {x n} : MixReach x n → MixReach (x / 2) (n + 1)
  | flip {x n} : MixReach x n → MixReach (1 - x) n

/-- The binary addition-chain cost: double for a `0` bit, double-and-add for a `1`. -/
def chainCost : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => if (n + 2) % 2 = 0 then chainCost ((n + 2) / 2) + 1 else chainCost (n + 1) + 1
decreasing_by all_goals omega

theorem chainCost_even {m : ℕ} (hm : 0 < m) : chainCost (2 * m) = chainCost m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, chainCost]
  split_ifs with h
  · congr 2; omega
  · omega

theorem chainCost_odd {m : ℕ} (hm : 0 < m) : chainCost (2 * m + 1) = chainCost (2 * m) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, chainCost]
  split_ifs with h
  · omega
  · congr 2

/-- **Upper bound.** `1/q` is reached in `chainCost q` mixed steps. -/
theorem mixReach_unit : ∀ q : ℕ, 0 < q → MixReach ((1 : ℚ) / q) (chainCost q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      rw [chainCost_even hm]
      have h := (ih m (by omega) hm).half
      have : (1 : ℚ) / (m : ℚ) / 2 = 1 / ((2 * m : ℕ) : ℚ) := by push_cast; ring
      rwa [this] at h
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa [chainCost] using MixReach.edge
      rw [chainCost_odd hm]
      have h := (ih (2 * m) (by omega) (by omega)).near
      have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      have : (1 : ℚ) / ((2 * m : ℕ) : ℚ) / (1 + 1 / ((2 * m : ℕ) : ℚ)) =
          1 / ((2 * m + 1 : ℕ) : ℚ) := by
        push_cast; field_simp
      rwa [this] at h

/-- `chainCost q ≤ 2k` whenever `q < 2^(k+1)`, i.e. at most twice `log₂ q`. -/
theorem chainCost_le : ∀ q k : ℕ, 0 < q → q < 2 ^ (k + 1) → chainCost q ≤ 2 * k := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k hq hqk
    rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      rcases k with _ | k
      · simp at hqk; omega
      rw [chainCost_even hm]
      have := ih m (by omega) k hm (by rw [pow_succ] at hqk; omega)
      omega
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [chainCost]
      rcases k with _ | k
      · simp at hqk; omega
      rw [chainCost_odd hm, chainCost_even hm]
      have := ih m (by omega) k hm (by rw [pow_succ] at hqk; omega)
      omega

/-- **Lower bound.** A mixed construction of `n` steps lands on some `a/b` with
`a ≤ b ≤ 2ⁿ`. -/
theorem mixReach_den {x : ℚ} {n : ℕ} (h : MixReach x n) :
    ∃ a b : ℕ, 0 < b ∧ a ≤ b ∧ b ≤ 2 ^ n ∧ x = a / b := by
  induction h with
  | edge => exact ⟨1, 1, one_pos, le_rfl, by simp, by simp⟩
  | @near x n _ ih =>
    obtain ⟨a, b, hb, hab, hbn, rfl⟩ := ih
    refine ⟨a, a + b, by omega, by omega, by rw [pow_succ]; omega, ?_⟩
    have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have : ((a + b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : a + b ≠ 0)
    push_cast at this ⊢
    field_simp
    ring
  | @far x n _ ih =>
    obtain ⟨a, b, hb, hab, hbn, rfl⟩ := ih
    refine ⟨b, a + b, by omega, by omega, by rw [pow_succ]; omega, ?_⟩
    have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have : ((a + b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : a + b ≠ 0)
    push_cast at this ⊢
    field_simp
    ring
  | @half x n _ ih =>
    obtain ⟨a, b, hb, hab, hbn, rfl⟩ := ih
    refine ⟨a, 2 * b, by omega, by omega, by rw [pow_succ]; omega, ?_⟩
    push_cast; ring
  | @flip x n _ ih =>
    obtain ⟨a, b, hb, hab, hbn, rfl⟩ := ih
    refine ⟨b - a, b, hb, by omega, hbn, ?_⟩
    have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [Nat.cast_sub hab]
    field_simp

/-- `1/q` needs at least `log₂ q` mixed steps: `q ≤ 2ⁿ`. -/
theorem mixReach_unit_lower {q n : ℕ} (hq : 0 < q) (h : MixReach ((1 : ℚ) / q) n) :
    q ≤ 2 ^ n := by
  obtain ⟨a, b, hb, -, hbn, hx⟩ := mixReach_den h
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_eq_div_iff hqQ hbQ, one_mul] at hx
  have hx' : b = a * q := by exact_mod_cast hx
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp at hx'; omega
    · exact ha
  calc q ≤ a * q := Nat.le_mul_of_pos_left q ha
    _ = b := hx'.symm
    _ ≤ 2 ^ n := hbn

/-! ### Where the mixed optimum is known

`chainCost q` is an upper bound and `log₂ q` a lower bound. They meet when `q` has at most
two `1` bits, so for those `q` the optimum is settled. (For every `q ≤ 1024` an exhaustive
search confirms that `chainCost q` is optimal; the general case is open.) -/

theorem chainCost_two_pow : ∀ k : ℕ, chainCost (2 ^ k) = k
  | 0 => by rw [pow_zero, chainCost]
  | k + 1 => by
    rw [pow_succ, mul_comm, chainCost_even (by positivity), chainCost_two_pow k]

theorem chainCost_two_pow_add : ∀ j k : ℕ, j < k → chainCost (2 ^ k + 2 ^ j) = k + 1
  | 0, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_zero, pow_succ, mul_comm, chainCost_odd (by positivity), chainCost_even
      (by positivity), chainCost_two_pow]
  | j + 1, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 2 ^ (k + 1) + 2 ^ (j + 1) = 2 * (2 ^ k + 2 ^ j) by ring,
      chainCost_even (by positivity), chainCost_two_pow_add j k (by omega)]

/-- **Optimal for powers of two:** `1/2^k` needs exactly `k` mixed steps. -/
theorem mix_optimal_two_pow (k : ℕ) :
    IsLeast {n | MixReach ((1 : ℚ) / ((2 ^ k : ℕ) : ℚ)) n} k := by
  refine ⟨?_, fun n hn => ?_⟩
  · have h := mixReach_unit (2 ^ k) (by positivity)
    rwa [chainCost_two_pow] at h
  · have := mixReach_unit_lower (by positivity) hn
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

/-- **Optimal for two bits:** `1/(2^k + 2^j)`, `j < k`, needs exactly `k + 1` mixed steps.
So the conjecture `cost (1/q) = chainCost q` holds whenever `q` has at most two `1` bits. -/
theorem mix_optimal_two_bits {j k : ℕ} (hjk : j < k) :
    IsLeast {n | MixReach ((1 : ℚ) / ((2 ^ k + 2 ^ j : ℕ) : ℚ)) n} (k + 1) := by
  refine ⟨?_, fun n hn => ?_⟩
  · have h := mixReach_unit (2 ^ k + 2 ^ j) (by positivity)
    rwa [chainCost_two_pow_add j k hjk] at h
  · have h := mixReach_unit_lower (by positivity) hn
    have hlt : 2 ^ k < 2 ^ n := lt_of_lt_of_le (by have := Nat.one_le_two_pow (n := j); omega) h
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt


/-! ### Paper cost

A physical cost model: a halving is one fold; a division construction by the 45°-line
method is three (carry the mark along the 45° line, crease `BE'`, pinch through `P`). -/

/-- `CostReach d h x n`: `x` is reached at paper cost `n`, with division costing `d`
folds and halving `h`. -/
inductive CostReach (d h : ℕ) : ℚ → ℕ → Prop
  | edge : CostReach d h 1 0
  | near {x n} : CostReach d h x n → CostReach d h (x / (1 + x)) (n + d)
  | far {x n} : CostReach d h x n → CostReach d h (1 / (1 + x)) (n + d)
  | half {x n} : CostReach d h x n → CostReach d h (x / 2) (n + h)
  | flip {x n} : CostReach d h x n → CostReach d h (1 - x) n

/-- The weighted addition-chain cost: `h` per binary digit after the first, plus `d` per
`1` after the leading one. -/
def foldCost (d h : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => if (n + 2) % 2 = 0 then foldCost d h ((n + 2) / 2) + h
      else foldCost d h (n + 1) + d
decreasing_by all_goals omega

theorem foldCost_even (d h : ℕ) {m : ℕ} (hm : 0 < m) :
    foldCost d h (2 * m) = foldCost d h m + h := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, foldCost]
  split_ifs with hh
  · congr 2; omega
  · omega

theorem foldCost_odd (d h : ℕ) {m : ℕ} (hm : 0 < m) :
    foldCost d h (2 * m + 1) = foldCost d h (2 * m) + d := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, foldCost]
  split_ifs with hh
  · omega
  · congr 2

/-- **Paper cost of `1/q`.** With division costing `d` folds and halving `h`, `1/q` is
reached at cost `foldCost d h q`: `h·(⌊log₂ q⌋) + d·(popcount q − 1)`. -/
theorem costReach_unit (d h : ℕ) : ∀ q : ℕ, 0 < q → CostReach d h ((1 : ℚ) / q) (foldCost d h q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      rw [foldCost_even d h hm]
      have hr := (ih m (by omega) hm).half
      have : (1 : ℚ) / (m : ℚ) / 2 = 1 / ((2 * m : ℕ) : ℚ) := by push_cast; ring
      rwa [this] at hr
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa [foldCost] using CostReach.edge (d := d) (h := h)
      rw [foldCost_odd d h hm]
      have hr := (ih (2 * m) (by omega) (by omega)).near
      have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      have : (1 : ℚ) / ((2 * m : ℕ) : ℚ) / (1 + 1 / ((2 * m : ℕ) : ℚ)) =
          1 / ((2 * m + 1 : ℕ) : ℚ) := by
        push_cast; field_simp
      rwa [this] at hr

/-- With unit costs the paper cost is the step count of `mixReach_unit`. -/
theorem foldCost_one_one : ∀ q, foldCost 1 1 q = chainCost q
  | 0 => by rw [foldCost, chainCost]
  | 1 => by rw [foldCost, chainCost]
  | n + 2 => by
    rw [foldCost, chainCost]
    split_ifs
    · rw [foldCost_one_one ((n + 2) / 2)]
    · rw [foldCost_one_one (n + 1)]

end Fujimoto

end
