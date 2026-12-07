module

public import FujimotoOrigami.MidpointFolds
public import FujimotoOrigami.RectangleMethods
public import Mathlib.Algebra.BigOperators.Intervals

/-! Conditional scalar mark-error bounds. Endpoints and dimensions are exact, errors
are additive on newly made marks, not independent measurements or material guarantees.
Binary programs use the source's last-fold-first convention. -/

@[expose] public section
namespace Fujimoto.Calibration
open scoped BigOperators
section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def envelope (ρ ε : ℕ → K) (E₀ : K) : ℕ → K
  | 0 => E₀
  | n + 1 => ρ n * envelope ρ ε E₀ n + ε n

theorem envelope_nonneg {ρ ε : ℕ → K} {E₀ : K} (h₀ : 0 ≤ E₀)
    (hρ : ∀ n, 0 ≤ ρ n) (hε : ∀ n, 0 ≤ ε n) (n : ℕ) :
    0 ≤ envelope ρ ε E₀ n := by
  induction n with
  | zero => exact h₀
  | succ n ih => exact add_nonneg (mul_nonneg (hρ n) ih) (hε n)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem envelope_expand (ρ ε : ℕ → K) (E₀ : K) (n : ℕ) :
    envelope ρ ε E₀ n = E₀ * (∏ i ∈ Finset.range n, ρ i) +
      ∑ j ∈ Finset.range n, ε j * (∏ i ∈ Finset.Ico (j + 1) n, ρ i) := by
  induction n with
  | zero => simp [envelope]
  | succ n ih =>
    rw [envelope, ih, Finset.prod_range_succ, Finset.sum_range_succ]
    have hsum : (∑ j ∈ Finset.range n, ε j * (∏ i ∈ Finset.Ico (j + 1) (n + 1), ρ i)) =
        ρ n * (∑ j ∈ Finset.range n, ε j * (∏ i ∈ Finset.Ico (j + 1) n, ρ i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.mp hj; omega)]
      ring
    rw [hsum]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    ring

theorem propagate {e ρ ε : ℕ → K} {E₀ : K} (h₀ : e 0 ≤ E₀)
    (hρ : ∀ n, 0 ≤ ρ n) (hs : ∀ n, e (n + 1) ≤ ρ n * e n + ε n) (n : ℕ) :
    e n ≤ envelope ρ ε E₀ n := by
  induction n with
  | zero => exact h₀
  | succ n ih => exact (hs n).trans (add_le_add (mul_le_mul_of_nonneg_left ih (hρ n)) le_rfl)

theorem affine_step_bound {a b x y z ε : K} (h : |z - (a * y + b)| ≤ ε) :
    |z - (a * x + b)| ≤ |a| * |y - x| + ε := by
  calc
    |z - (a * x + b)| = |(z - (a * y + b)) + a * (y - x)| := by congr 1; ring
    _ ≤ |z - (a * y + b)| + |a * (y - x)| := abs_add_le _ _
    _ = |z - (a * y + b)| + |a| * |y - x| := by rw [abs_mul]
    _ ≤ |a| * |y - x| + ε := by linarith

theorem affine_trajectory_bound (a b ε x z : ℕ → K) (E₀ : K)
    (h₀ : |z 0 - x 0| ≤ E₀) (hideal : ∀ n, x (n + 1) = a n * x n + b n)
    (hactual : ∀ n, |z (n + 1) - (a n * z n + b n)| ≤ ε n) (n : ℕ) :
    |z n - x n| ≤ envelope (fun i => |a i|) ε E₀ n := by
  apply propagate (e := fun i => |z i - x i|) h₀ (fun i => abs_nonneg (a i)) _ n
  intro i; rw [hideal i]; exact affine_step_bound (hactual i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem envelope_constant (ρ ε E₀ : K) (hρ : ρ ≠ 1) (n : ℕ) :
    envelope (fun _ => ρ) (fun _ => ε) E₀ n =
      ρ ^ n * E₀ + (ε / (1 - ρ)) * (1 - ρ ^ n) := by
  have hden : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  induction n with
  | zero => simp [envelope]
  | succ n ih => rw [envelope, ih, pow_succ]; field_simp; ring

theorem envelope_one (ε E₀ : K) (n : ℕ) :
    envelope (fun _ => 1) (fun _ => ε) E₀ n = E₀ + (n : K) * ε := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp only [envelope, one_mul, ih, Nat.cast_succ]; ring

theorem fixed_target_bound (z : ℕ → K) (t ρ ε E₀ : K)
    (h₀ : |z 0 - t| ≤ E₀) (hρ : 0 ≤ ρ) (hρ1 : ρ ≠ 1)
    (hs : ∀ n, |z (n + 1) - t| ≤ ρ * |z n - t| + ε) (n : ℕ) :
    |z n - t| ≤ ρ ^ n * E₀ + (ε / (1 - ρ)) * (1 - ρ ^ n) := by
  have h := propagate (e := fun i => |z i - t|) h₀ (fun _ => hρ) hs n
  rwa [envelope_constant ρ ε E₀ hρ1] at h

theorem envelope_mono {ρ σ ε δ : ℕ → K} {E F : K}
    (hEF : E ≤ F) (hF : 0 ≤ F) (hρ : ∀ i, 0 ≤ ρ i)
    (hρσ : ∀ i, ρ i ≤ σ i) (hδ : ∀ i, 0 ≤ δ i) (hεδ : ∀ i, ε i ≤ δ i)
    (n : ℕ) : envelope ρ ε E n ≤ envelope σ δ F n := by
  have hσ : ∀ i, 0 ≤ σ i := fun i => (hρ i).trans (hρσ i)
  induction n with
  | zero => exact hEF
  | succ n ih => exact add_le_add ((mul_le_mul_of_nonneg_left ih (hρ n)).trans
      (mul_le_mul_of_nonneg_right (hρσ n) (envelope_nonneg hF hσ hδ n))) (hεδ n)

theorem midpoint_local_bound {x₁ x₂ z₁ z₂ η ε : K} (h : |η| ≤ ε) :
    |(z₁ + z₂) / 2 + η - (x₁ + x₂) / 2| ≤
      (|z₁ - x₁| + |z₂ - x₂|) / 2 + ε := by
  have ht := abs_add_le (z₁ - x₁) (z₂ - x₂)
  have hu := abs_add_le (((z₁ - x₁) + (z₂ - x₂)) / 2) η
  rw [abs_div, abs_of_pos (show (2 : K) > 0 by norm_num)] at hu
  calc
    |(z₁ + z₂) / 2 + η - (x₁ + x₂) / 2| =
        |((z₁ - x₁) + (z₂ - x₂)) / 2 + η| := by congr 1; ring
    _ ≤ _ := by linarith

def binaryPerturbed (η : ℕ → K) : List Fold → K → K
  | [], y => y
  | s :: w, y => s.step (binaryPerturbed η w y) + η w.length

theorem binary_program_envelope (w : List Fold) (η : ℕ → K) (x z ε E₀ : K)
    (h₀ : |z - x| ≤ E₀) (hη : ∀ i < w.length, |η i| ≤ ε) :
    |binaryPerturbed η w z - run w x| ≤ envelope (fun _ => 1 / 2) (fun _ => ε) E₀ w.length := by
  induction w with
  | nil => exact h₀
  | cons s w ih =>
    have hi := ih (fun i hi => hη i (by simp; omega))
    have hlast := hη w.length (by simp)
    have hm := midpoint_local_bound (x₁ := (s.bit : K)) (z₁ := (s.bit : K))
      (x₂ := run w x) (z₂ := binaryPerturbed η w z) hlast
    simp only [sub_self, abs_zero, zero_add] at hm
    simp only [binaryPerturbed, run, Fold.step, List.length_cons, envelope]
    linarith

theorem binary_program_bound (w : List Fold) (η : ℕ → K) (x z ε E₀ : K)
    (h₀ : |z - x| ≤ E₀) (hη : ∀ i < w.length, |η i| ≤ ε) :
    |binaryPerturbed η w z - run w x| ≤
      (1 / 2) ^ w.length * E₀ + 2 * ε * (1 - (1 / 2) ^ w.length) := by
  have h := binary_program_envelope w η x z ε E₀ h₀ hη
  rw [envelope_constant (1 / 2) ε E₀ (by norm_num)] at h
  norm_num at h ⊢; linarith

/-- Algebraic sharpness when the same signed error occurs and the domain permits it. -/
theorem binary_signed_constant (w : List Fold) (x z ε : K) :
    binaryPerturbed (fun _ => ε) w z - run w x =
      envelope (fun _ => 1 / 2) (fun _ => ε) (z - x) w.length := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [binaryPerturbed, run, Fold.step, List.length_cons, envelope]
    linear_combination (1 / 2 : K) * ih

/-- Shared submarks reuse their value/error. Depth is not paper-fold count. -/
def markPerturbed (y : K) (η : Mark → K) : Mark → K
  | .zero => 0
  | .one => 1
  | .guess => y
  | .mid a b => (markPerturbed y η a + markPerturbed y η b) / 2 + η (.mid a b)

def markEnvelope (E₀ : K) (ε : Mark → K) : Mark → K
  | .zero | .one => 0
  | .guess => E₀
  | .mid a b => (markEnvelope E₀ ε a + markEnvelope E₀ ε b) / 2 + ε (.mid a b)

theorem mark_bound (m : Mark) (η ε : Mark → K) (x z E₀ : K)
    (h₀ : |z - x| ≤ E₀) (hη : ∀ s, |η s| ≤ ε s) :
    |markPerturbed z η m - m.eval x| ≤ markEnvelope E₀ ε m := by
  induction m with
  | zero => simp [markPerturbed, Mark.eval, markEnvelope]
  | one => simp [markPerturbed, Mark.eval, markEnvelope]
  | guess => exact h₀
  | mid a b ha hb =>
    have h := midpoint_local_bound (x₁ := a.eval x) (x₂ := b.eval x)
      (z₁ := markPerturbed z η a) (z₂ := markPerturbed z η b) (hη (.mid a b))
    simp only [markPerturbed, Mark.eval, markEnvelope]; linarith

theorem fifths_binary_round_bound (η : ℕ → K) (z ε : K)
    (hη : ∀ i < 4, |η i| ≤ ε) :
    |binaryPerturbed η [.B, .B, .A, .A] z - 4 / 5| ≤
      (1 / 16) * |z - 4 / 5| + (15 / 8) * ε := by
  have h := binary_program_envelope [.B, .B, .A, .A] η (4 / 5) z ε
    |z - 4 / 5| le_rfl (by simpa using hη)
  have hf : run [.B, .B, .A, .A] (4 / 5 : K) = 4 / 5 := by norm_num [run, Fold.step, Fold.bit]
  rw [hf] at h; norm_num [envelope] at h; linarith

theorem fifths_crease_count : fujimotoFifths.creases.card = 3 := by decide

theorem fifths_midpoint_round_bound (η : Mark → K) (z ε : K)
    (hη : ∀ s, |η s| ≤ ε) :
    |markPerturbed z η fujimotoFifths - 4 / 5| ≤
      (3 / 8) * |z - 4 / 5| + (7 / 4) * ε := by
  have h := mark_bound fujimotoFifths η (fun _ => ε) (4 / 5) z |z - 4 / 5| le_rfl hη
  have hf : fujimotoFifths.eval (4 / 5 : K) = 4 / 5 := by rw [fujimotoFifths_eval]; norm_num
  rw [hf] at h; simp only [fujimotoFifths, markEnvelope] at h ⊢; linarith

theorem fifths_binary_repeated (z : ℕ → K) (ε E₀ : K)
    (h₀ : |z 0 - 4 / 5| ≤ E₀)
    (hs : ∀ n, |z (n + 1) - 4 / 5| ≤ (1 / 16) * |z n - 4 / 5| + (15 / 8) * ε)
    (n : ℕ) : |z n - 4 / 5| ≤ (1 / 16) ^ n * E₀ + 2 * ε * (1 - (1 / 16) ^ n) := by
  have h := fixed_target_bound z (4 / 5) (1 / 16) ((15 / 8) * ε) E₀ h₀ (by norm_num) (by norm_num) hs n
  norm_num at h ⊢; linarith

theorem fifths_midpoint_repeated (z : ℕ → K) (ε E₀ : K)
    (h₀ : |z 0 - 4 / 5| ≤ E₀)
    (hs : ∀ n, |z (n + 1) - 4 / 5| ≤ (3 / 8) * |z n - 4 / 5| + (7 / 4) * ε)
    (n : ℕ) : |z n - 4 / 5| ≤ (3 / 8) ^ n * E₀ + (14 / 5) * ε * (1 - (3 / 8) ^ n) := by
  have h := fixed_target_bound z (4 / 5) (3 / 8) ((7 / 4) * ε) E₀ h₀ (by norm_num) (by norm_num) hs n
  norm_num at h ⊢; linarith

theorem fifths_binary_twelve (z : ℕ → K) (ε E₀ : K)
    (h₀ : |z 0 - 4 / 5| ≤ E₀)
    (hs : ∀ n, |z (n + 1) - 4 / 5| ≤ (1 / 16) * |z n - 4 / 5| + (15 / 8) * ε) :
    |z 3 - 4 / 5| ≤ (1 / 4096) * E₀ + (4095 / 2048) * ε := by
  have h := propagate (e := fun n => |z n - 4 / 5|) h₀ (fun _ => show (0 : K) ≤ 1 / 16 by norm_num) hs 3
  norm_num [envelope] at h; linarith

theorem fifths_midpoint_twelve (z : ℕ → K) (ε E₀ : K)
    (h₀ : |z 0 - 4 / 5| ≤ E₀)
    (hs : ∀ n, |z (n + 1) - 4 / 5| ≤ (3 / 8) * |z n - 4 / 5| + (7 / 4) * ε) :
    |z 4 - 4 / 5| ≤ (81 / 4096) * E₀ + (5621 / 2048) * ε := by
  have h := propagate (e := fun n => |z n - 4 / 5|) h₀ (fun _ => show (0 : K) ≤ 3 / 8 by norm_num) hs 4
  norm_num [envelope] at h; linarith

theorem fifths_twelve_difference (E₀ ε : K) :
    ((81 / 4096) * E₀ + (5621 / 2048) * ε) -
      ((1 / 4096) * E₀ + (4095 / 2048) * ε) = (5 / 256) * E₀ + (763 / 1024) * ε := by ring

theorem fifths_matched_blocks (E₀ ε : K) (hE : 0 ≤ E₀) (hε : 0 ≤ ε) (n : ℕ) :
    envelope (fun _ => 1 / 4096) (fun _ => (4095 / 2048) * ε) E₀ n ≤
      envelope (fun _ => 81 / 4096) (fun _ => (5621 / 2048) * ε) E₀ n := by
  apply envelope_mono le_rfl hE
  · intro _; norm_num
  · intro _; norm_num
  · intro _; positivity
  · intro _; nlinarith

theorem fifths_binary_block_trajectory (z : ℕ → K) (ε E₀ : K)
    (h₀ : |z 0 - 4 / 5| ≤ E₀)
    (hs : ∀ n, |z (n + 1) - 4 / 5| ≤ (1 / 16) * |z n - 4 / 5| + (15 / 8) * ε)
    (n : ℕ) : |z (3 * n) - 4 / 5| ≤ envelope (fun _ => 1 / 4096) (fun _ => (4095 / 2048) * ε) E₀ n := by
  apply propagate (e := fun i => |z (3 * i) - 4 / 5|) (by simpa using h₀) (fun _ => by norm_num) _ n
  intro i
  have h := fifths_binary_twelve (fun j => z (3 * i + j)) ε |z (3 * i) - 4 / 5|
    (by simp) (fun j => by simpa [Nat.add_assoc] using hs (3 * i + j))
  simpa [Nat.mul_succ] using h

theorem fifths_midpoint_block_trajectory (z : ℕ → K) (ε E₀ : K)
    (h₀ : |z 0 - 4 / 5| ≤ E₀)
    (hs : ∀ n, |z (n + 1) - 4 / 5| ≤ (3 / 8) * |z n - 4 / 5| + (7 / 4) * ε)
    (n : ℕ) : |z (4 * n) - 4 / 5| ≤ envelope (fun _ => 81 / 4096) (fun _ => (5621 / 2048) * ε) E₀ n := by
  apply propagate (e := fun i => |z (4 * i) - 4 / 5|) (by simpa using h₀) (fun _ => by norm_num) _ n
  intro i
  have h := fifths_midpoint_twelve (fun j => z (4 * i + j)) ε |z (4 * i) - 4 / 5|
    (by simp) (fun j => by simpa [Nat.add_assoc] using hs (4 * i + j))
  simpa [Nat.mul_succ] using h
end Ordered

open Real

theorem arctan_ordered_gap {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : arctan y - arctan x ≤ y - x := by
  have hy : 0 ≤ y := hx.trans hxy
  have hp : 0 ≤ y * x := mul_nonneg hy hx
  have hden : 0 < 1 + y * x := by linarith
  have h := arctan_add (x := y) (y := -x) (by nlinarith)
  rw [arctan_neg] at h
  have he : arctan y - arctan x = arctan ((y - x) / (1 + y * x)) := by
    calc
      arctan y - arctan x = arctan y + -arctan x := sub_eq_add_neg _ _
      _ = arctan ((y + -x) / (1 - y * -x)) := h
      _ = arctan ((y - x) / (1 + y * x)) := by congr 1; ring
  rw [he]
  calc
    _ ≤ (y - x) / (1 + y * x) := arctan_le_self (by positivity)
    _ ≤ y - x := by rw [div_le_iff₀ hden]; nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hp]

theorem arctan_mark_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |arctan y - arctan x| ≤ |y - x| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (arctan_strictMono.monotone h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact arctan_ordered_gap hx h
  · rw [abs_sub_comm (arctan y) (arctan x), abs_sub_comm y x,
        abs_of_nonneg (sub_nonneg.mpr (arctan_strictMono.monotone h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact arctan_ordered_gap hy h

/-- An ideal corner-fold angle at perturbed marks, not independent final-crease error. -/
theorem corner_crease_angle_bound {w d z : ℝ} (hw : 0 < w) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hdw : d < w) (hzw : z < w) :
    |arctan (z / (w - (w ^ 2 + z ^ 2) / (2 * w))) -
      arctan (d / (w - (w ^ 2 + d ^ 2) / (2 * w)))| ≤ 2 * |z - d| / w := by
  rw [(corner_fold hw hz hzw).2, (corner_fold hw hd hdw).2]
  have h := arctan_mark_bound (div_nonneg hd hw.le) (div_nonneg hz hw.le)
  rw [← sub_div, abs_div, abs_of_pos hw] at h
  rw [← mul_sub, abs_mul, abs_of_pos (show (2 : ℝ) > 0 by norm_num), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)
end Fujimoto.Calibration
end
