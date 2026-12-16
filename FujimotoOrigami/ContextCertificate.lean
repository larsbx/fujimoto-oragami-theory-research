module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic

/-! Next-token decision certificates for a rounded affine context recurrence
`h (t+1) = R (A h t + b t)` on fixed-point lattices `ε t ℤ`, where `R` is any
faithful rounding (floor or ceiling, per coordinate). A faithful trajectory is
the unrounded one plus propagated errors (`run_split`, `run_errors`), so each
logit margin is bounded below by the nominal margin minus a correlated width
(`margin_lower`), which is exact over the error box (`width_attained`).
`accept_of_check` turns one kernel-decided inequality per competitor into a
statement about every faithful trajectory; `refuse_of_replay` turns one replayed
floor/ceiling choice into a literal faithful counterexample. See
`research/llm-context-certificate.md`. -/

@[expose] public section
namespace Fujimoto.ContextCertificate

open Finset Matrix

variable {d V : ℕ}

/-- `y` is a faithful rounding of `x` onto `ε ℤ`: each coordinate is the floor or the ceiling. -/
def Faithful (ε : ℚ) (x y : Fin d → ℚ) : Prop :=
  ∀ i, y i = ε * ⌊x i / ε⌋ ∨ y i = ε * ⌈x i / ε⌉

theorem faithful_error {ε : ℚ} (hε : 0 < ε) {x y : Fin d → ℚ} (h : Faithful ε x y) (i : Fin d) :
    |y i - x i| ≤ ε := by
  have hx : x i = ε * (x i / ε) := by field_simp
  rw [abs_le]
  rcases h i with h | h <;> rw [h] <;> nth_rewrite 2 [hx] <;> constructor
  · nlinarith [Int.lt_floor_add_one (x i / ε)]
  · nlinarith [Int.floor_le (x i / ε)]
  · nlinarith [Int.le_ceil (x i / ε)]
  · nlinarith [Int.ceil_lt_add_one (x i / ε)]

/-- The affine recurrence with an additive error `e t` injected at step `t`. -/
def run (A : Matrix (Fin d) (Fin d) ℚ) (b e : ℕ → Fin d → ℚ) (h0 : Fin d → ℚ) : ℕ → Fin d → ℚ
  | 0 => h0
  | n + 1 => A *ᵥ run A b e h0 n + b n + e n

theorem run_split (A : Matrix (Fin d) (Fin d) ℚ) (b e : ℕ → Fin d → ℚ) (h0 : Fin d → ℚ) (n : ℕ) :
    run A b e h0 n = run A b 0 h0 n + ∑ s ∈ range n, (A ^ (n - 1 - s)) *ᵥ e s := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have hpow : ∀ s ∈ range n, A * A ^ (n - 1 - s) = A ^ (n + 1 - 1 - s) := fun s hs => by
      rw [← pow_succ']; congr 1; have := mem_range.1 hs; omega
    simp only [run, ih, mulVec_add, mulVec_sum, mulVec_mulVec, sum_range_succ, Pi.zero_apply,
      add_zero, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec]
    rw [sum_congr rfl fun s hs => by rw [hpow s hs]]
    ac_rfl

/-- The errors that a given trajectory injects relative to the unrounded step. -/
def errors (A : Matrix (Fin d) (Fin d) ℚ) (b h : ℕ → Fin d → ℚ) : ℕ → Fin d → ℚ :=
  fun t => h (t + 1) - (A *ᵥ h t + b t)

theorem run_errors (A : Matrix (Fin d) (Fin d) ℚ) (b h : ℕ → Fin d → ℚ) (n : ℕ) :
    run A b (errors A b h) (h 0) n = h n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, ih, errors]

/-- Sensitivity of the readout `w` to the error injected at step `s`, after `n` steps. -/
def gain (A : Matrix (Fin d) (Fin d) ℚ) (w : Fin d → ℚ) (n s : ℕ) : Fin d → ℚ :=
  w ᵥ* (A ^ (n - 1 - s))

/-- The correlated width: the largest decrease of `w ⬝ᵥ h n` over the error box. -/
def width (A : Matrix (Fin d) (Fin d) ℚ) (ε : ℕ → ℚ) (w : Fin d → ℚ) (n : ℕ) : ℚ :=
  ∑ s ∈ range n, ε s * ∑ i, |gain A w n s i|

theorem dot_bound {g e : Fin d → ℚ} {ε : ℚ} (he : ∀ i, |e i| ≤ ε) :
    |g ⬝ᵥ e| ≤ ε * ∑ i, |g i| := by
  unfold dotProduct
  calc |∑ i, g i * e i| ≤ ∑ i, |g i * e i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |g i| * ε := sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ = ε * ∑ i, |g i| := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _

theorem margin_split (A : Matrix (Fin d) (Fin d) ℚ) (b e : ℕ → Fin d → ℚ) (h0 w : Fin d → ℚ)
    (n : ℕ) :
    w ⬝ᵥ run A b e h0 n = w ⬝ᵥ run A b 0 h0 n + ∑ s ∈ range n, gain A w n s ⬝ᵥ e s := by
  rw [run_split, dotProduct_add, dotProduct_sum]
  simp [gain, dotProduct_mulVec]

theorem margin_lower (A : Matrix (Fin d) (Fin d) ℚ) (b e : ℕ → Fin d → ℚ) (h0 w : Fin d → ℚ)
    (ε : ℕ → ℚ) (n : ℕ) (he : ∀ s < n, ∀ i, |e s i| ≤ ε s) :
    w ⬝ᵥ run A b 0 h0 n - width A ε w n ≤ w ⬝ᵥ run A b e h0 n := by
  rw [margin_split A b e]
  have : -width A ε w n ≤ ∑ s ∈ range n, gain A w n s ⬝ᵥ e s := by
    unfold width
    rw [← sum_neg_distrib]
    exact sum_le_sum fun s hs => neg_le_of_abs_le (dot_bound (he s (mem_range.1 hs)))
  linarith

/-- The width is sharp: some point of the error box attains the lower bound exactly. -/
theorem width_attained (A : Matrix (Fin d) (Fin d) ℚ) (b : ℕ → Fin d → ℚ) (h0 w : Fin d → ℚ)
    (ε : ℕ → ℚ) (n : ℕ) (hε : ∀ s, 0 ≤ ε s) :
    ∃ e : ℕ → Fin d → ℚ, (∀ s i, |e s i| ≤ ε s) ∧
      w ⬝ᵥ run A b e h0 n = w ⬝ᵥ run A b 0 h0 n - width A ε w n := by
  refine ⟨fun s i => if 0 ≤ gain A w n s i then -ε s else ε s, fun s i => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp [abs_of_nonneg (hε s)]
  · rw [margin_split A b, width, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    simp only [dotProduct, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring

/-- Nominal (unrounded) logit margin of `j` over `k` after `n` steps. -/
def margin0 (A : Matrix (Fin d) (Fin d) ℚ) (b : ℕ → Fin d → ℚ) (h0 : Fin d → ℚ)
    (W : Matrix (Fin V) (Fin d) ℚ) (u : Fin V → ℚ) (n : ℕ) (j k : Fin V) : ℚ :=
  (W j - W k) ⬝ᵥ run A b 0 h0 n + (u j - u k)

/-- The accept certificate: positive steps, and width below the nominal margin for every rival. -/
def check (A : Matrix (Fin d) (Fin d) ℚ) (b : ℕ → Fin d → ℚ) (ε : ℕ → ℚ)
    (W : Matrix (Fin V) (Fin d) ℚ) (u : Fin V → ℚ) (h0 : Fin d → ℚ) (n : ℕ) (j : Fin V) : Bool :=
  decide ((∀ t < n, 0 < ε t) ∧
    ∀ k : Fin V, k ≠ j → width A ε (W j - W k) n < margin0 A b h0 W u n j k)

theorem accept_of_check (A : Matrix (Fin d) (Fin d) ℚ) (b : ℕ → Fin d → ℚ) (ε : ℕ → ℚ)
    (W : Matrix (Fin V) (Fin d) ℚ) (u : Fin V → ℚ) (h0 : Fin d → ℚ) (n : ℕ) (j : Fin V)
    (hc : check A b ε W u h0 n j = true) (h : ℕ → Fin d → ℚ) (h_zero : h 0 = h0)
    (hstep : ∀ t < n, Faithful (ε t) (A *ᵥ h t + b t) (h (t + 1))) :
    ∀ k : Fin V, k ≠ j → W k ⬝ᵥ h n + u k < W j ⬝ᵥ h n + u j := by
  simp only [check, decide_eq_true_eq] at hc
  obtain ⟨hpos, hk⟩ := hc
  intro k hkj
  have he : ∀ s < n, ∀ i, |errors A b h s i| ≤ ε s := fun s hs i => by
    simpa [errors] using faithful_error (hpos s hs) (hstep s hs) i
  have key := margin_lower A b (errors A b h) (h 0) (W j - W k) ε n he
  rw [run_errors, h_zero] at key
  have := hk k hkj
  unfold margin0 at this
  simp only [sub_dotProduct] at key this
  linarith

/-- Floor (`false`) or ceiling (`true`) onto `ε ℤ`. -/
def pick (ε : ℚ) (c : Bool) (x : ℚ) : ℚ :=
  if c then ε * ⌈x / ε⌉ else ε * ⌊x / ε⌋

/-- The trajectory that rounds coordinate `i` at step `t` by `c t i`. -/
def replay (A : Matrix (Fin d) (Fin d) ℚ) (b : ℕ → Fin d → ℚ) (ε : ℕ → ℚ)
    (c : ℕ → Fin d → Bool) (h0 : Fin d → ℚ) : ℕ → Fin d → ℚ
  | 0 => h0
  | n + 1 => fun i => pick (ε n) (c n i) ((A *ᵥ replay A b ε c h0 n + b n) i)

theorem replay_faithful (A : Matrix (Fin d) (Fin d) ℚ) (b : ℕ → Fin d → ℚ) (ε : ℕ → ℚ)
    (c : ℕ → Fin d → Bool) (h0 : Fin d → ℚ) (t : ℕ) :
    Faithful (ε t) (A *ᵥ replay A b ε c h0 t + b t) (replay A b ε c h0 (t + 1)) := by
  intro i
  simp only [replay, pick]
  split <;> simp

theorem refuse_of_replay (A : Matrix (Fin d) (Fin d) ℚ) (b : ℕ → Fin d → ℚ) (ε : ℕ → ℚ)
    (W : Matrix (Fin V) (Fin d) ℚ) (u : Fin V → ℚ) (h0 : Fin d → ℚ) (n : ℕ) (j k : Fin V)
    (c : ℕ → Fin d → Bool) (hkj : k ≠ j)
    (hm : W j ⬝ᵥ replay A b ε c h0 n + u j ≤ W k ⬝ᵥ replay A b ε c h0 n + u k) :
    ∃ h : ℕ → Fin d → ℚ, h 0 = h0 ∧ (∀ t < n, Faithful (ε t) (A *ᵥ h t + b t) (h (t + 1))) ∧
      k ≠ j ∧ W j ⬝ᵥ h n + u j ≤ W k ⬝ᵥ h n + u k :=
  ⟨replay A b ε c h0, rfl, fun t _ => replay_faithful A b ε c h0 t, hkj, hm⟩

end Fujimoto.ContextCertificate
