module

public import FujimotoOrigami.TwistOrigami

/-!
# The exact regime: division folds reach every rational

Midpoint folds (`BinaryFolds`, `MidpointFolds`) reach only dyadic marks exactly; every
other fraction is a *limit*. The division methods of `TwistOrigami` (inner point, 45° line,
increasing) are different: one construction on a mark `a` yields **both** coordinates of
the crossing point, `1/(1+a)` and `a/(1+a)` (`innerPoint` with `w = h = 1`).

Starting from the full edge `1`, these two moves generate a binary tree. Its parent map
is the subtractive Euclidean algorithm on `(p, q)`. Hence:

* `phiReach_of_coprime` — **every** reduced `p/q ∈ (0,1]` is reached exactly, after at
  most `q − 1` division constructions;
* `phiReach_mem` — everything reached lies in `(0, 1]`;
* `phiReach_third` — e.g. `1 → 1/2 → 1/3` takes two constructions, while no finite
  midpoint program reaches `1/3` exactly.
-/

@[expose] public section

namespace Fujimoto

/-- `PhiReach x n`: the mark `x` is reached from the full edge by `n` division
constructions, each taking a mark `a` to `a/(1+a)` or `1/(1+a)`. -/
inductive PhiReach : ℚ → ℕ → Prop
  | edge : PhiReach 1 0
  | near {x n} : PhiReach x n → PhiReach (x / (1 + x)) (n + 1)
  | far {x n} : PhiReach x n → PhiReach (1 / (1 + x)) (n + 1)

/-- Both moves are read off a single inner-point construction on the unit square. -/
theorem phiReach_step_is_innerPoint (a : ℚ) (ha : 1 + a ≠ 0) :
    OnLine ((0 : ℚ), 1) (1, 0) (1 / (1 + a), 1 * a / (1 + a)) ∧
    OnLine ((1 - a) * 1, (0 : ℚ)) (1, 1) (1 / (1 + a), 1 * a / (1 + a)) := by
  have := innerPoint (1 : ℚ) 1 a ha
  simpa using this

theorem phiReach_mem {x : ℚ} {n : ℕ} (h : PhiReach x n) : 0 < x ∧ x ≤ 1 := by
  induction h with
  | edge => norm_num
  | near _ ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; linarith
  | far _ ih =>
    obtain ⟨h0, _⟩ := ih
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; linarith

/-- **Exact completeness.** Every reduced `p/q` with `0 < p ≤ q` is reached by at most
`q − 1` division constructions. The proof runs the subtractive Euclidean algorithm
backwards: the parent of `p/q` is `p/(q−p)` when `2p ≤ q`, and `(q−p)/p` otherwise. -/
theorem phiReach_of_coprime : ∀ q p : ℕ, 0 < p → p ≤ q → Nat.Coprime p q →
    ∃ n ≤ q - 1, PhiReach ((p : ℚ) / q) n := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro p hp hpq hcop
    by_cases hpq' : p = q
    · subst hpq'
      have h1 : p = 1 := by simpa using hcop
      subst h1
      exact ⟨0, Nat.zero_le _, by simpa using PhiReach.edge⟩
    have hlt : p < q := lt_of_le_of_ne hpq hpq'
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    by_cases h2 : 2 * p ≤ q
    · -- parent `p/(q − p)`, then the `near` move
      have hc : Nat.Coprime p (q - p) := (Nat.coprime_sub_self_right hpq).mpr hcop
      obtain ⟨n, hn, hr⟩ := ih (q - p) (by omega) p hp (by omega) hc
      refine ⟨n + 1, by omega, ?_⟩
      have hqp : ((q - p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : q - p ≠ 0)
      have hval : ((p : ℚ) / ((q - p : ℕ) : ℚ)) / (1 + (p : ℚ) / ((q - p : ℕ) : ℚ)) =
          (p : ℚ) / q := by
        rw [Nat.cast_sub hpq] at hqp ⊢
        have hq : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        field_simp
        simp [hq]
      rw [← hval]
      exact hr.near
    · -- parent `(q − p)/p`, then the `far` move
      have hc : Nat.Coprime (q - p) p :=
        (Nat.coprime_sub_self_left hpq).mpr (Nat.Coprime.symm hcop)
      obtain ⟨n, hn, hr⟩ := ih p hlt (q - p) (by omega) (by omega) hc
      refine ⟨n + 1, by omega, ?_⟩
      have hval : 1 / (1 + ((q - p : ℕ) : ℚ) / (p : ℚ)) = (p : ℚ) / q := by
        rw [Nat.cast_sub hpq]
        have hq : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        field_simp
        simp [hq]
      rw [← hval]
      exact hr.far

/-- Thirds exactly in two constructions: `1 → 1/2 → 1/3`. -/
theorem phiReach_third : PhiReach (1 / 3) 2 := by
  have h := (PhiReach.edge.far).near
  norm_num at h
  exact h

end Fujimoto

end
