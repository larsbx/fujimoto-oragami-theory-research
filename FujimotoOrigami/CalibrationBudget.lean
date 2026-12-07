module

public import FujimotoOrigami.ManufacturingCalibration

/-! Nonuniform fifths residual accounting with the actual source binary and shared
midpoint rounds. Equal crease counts do not imply equal residual budgets. -/
@[expose] public section
namespace Fujimoto.Calibration
section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem binary_program_signed_profile (w : List Fold) (η : ℕ → K) (x z : K) :
    binaryPerturbed η w z - run w x =
      envelope (fun _ => 1 / 2) η (z - x) w.length := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [binaryPerturbed, run, Fold.step, List.length_cons, envelope]
    linear_combination (1 / 2 : K) * ih

theorem binary_program_profile_bound (w : List Fold) (η ε : ℕ → K) (x z E₀ : K)
    (h₀ : |z - x| ≤ E₀) (hη : ∀ i < w.length, |η i| ≤ ε i) :
    |binaryPerturbed η w z - run w x| ≤ envelope (fun _ => 1 / 2) ε E₀ w.length := by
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

def binaryInjection (ε : ℕ → K) (j : ℕ) : K :=
  ε (4 * j) / 8 + ε (4 * j + 1) / 4 + ε (4 * j + 2) / 2 + ε (4 * j + 3)

def midpointInjection (ε : ℕ → K) (j : ℕ) : K :=
  ε (3 * j) / 4 + ε (3 * j + 1) / 2 + ε (3 * j + 2)

theorem fifths_binary_signed_round (η : ℕ → K) (z : K) :
    binaryPerturbed η [.B, .B, .A, .A] z - 4 / 5 =
      (z - 4 / 5) / 16 + binaryInjection η 0 := by
  simp [binaryPerturbed, Fold.step, Fold.bit, binaryInjection]
  ring

def fifthsFirst : Mark := .mid .zero .guess
def fifthsSecond : Mark := .mid fifthsFirst .guess

theorem fifths_midpoint_signed_round (η : Mark → K) (z : K) :
    markPerturbed z η fujimotoFifths - 4 / 5 =
      (3 / 8) * (z - 4 / 5) +
      η fifthsFirst / 4 + η fifthsSecond / 2 + η fujimotoFifths := by
  simp only [fifthsFirst, fifthsSecond, fujimotoFifths, markPerturbed]
  ring

theorem fifths_binary_profile_round (η ε : ℕ → K) (z : K)
    (hη : ∀ i < 4, |η i| ≤ ε i) :
    |binaryPerturbed η [.B, .B, .A, .A] z - 4 / 5| ≤
      (1 / 16) * |z - 4 / 5| + binaryInjection ε 0 := by
  have h := binary_program_profile_bound [.B, .B, .A, .A] η ε (4 / 5) z
    |z - 4 / 5| le_rfl (by simpa using hη)
  have hf : run [.B, .B, .A, .A] (4 / 5 : K) = 4 / 5 := by norm_num [run, Fold.step, Fold.bit]
  rw [hf] at h
  norm_num [envelope, binaryInjection] at h ⊢
  linarith

theorem fifths_midpoint_profile_round (η : Mark → K) (a b c z : K)
    (h₁ : |η fifthsFirst| ≤ a) (h₂ : |η fifthsSecond| ≤ b) (h₃ : |η fujimotoFifths| ≤ c) :
    |markPerturbed z η fujimotoFifths - 4 / 5| ≤
      (3 / 8) * |z - 4 / 5| + a / 4 + b / 2 + c := by
  rw [fifths_midpoint_signed_round]
  have h1 := abs_add_le ((3 / 8 : K) * (z - 4 / 5)) (η fifthsFirst / 4)
  have h2 := abs_add_le ((3 / 8 : K) * (z - 4 / 5) + η fifthsFirst / 4) (η fifthsSecond / 2)
  have h3 := abs_add_le ((3 / 8 : K) * (z - 4 / 5) + η fifthsFirst / 4 + η fifthsSecond / 2) (η fujimotoFifths)
  rw [abs_mul, abs_of_nonneg (show (0 : K) ≤ 3 / 8 by norm_num),
    abs_div, abs_of_nonneg (show (0 : K) ≤ 4 by norm_num)] at h1
  rw [abs_div, abs_of_nonneg (show (0 : K) ≤ 2 by norm_num)] at h2
  linarith

def binaryBlockInjection (ε : ℕ → K) (k : ℕ) : K :=
  binaryInjection ε (3*k) / 256 + binaryInjection ε (3*k+1) / 16 + binaryInjection ε (3*k+2)

def midpointBlockInjection (ε : ℕ → K) (k : ℕ) : K :=
  (3/8)^3 * midpointInjection ε (4*k) + (3/8)^2 * midpointInjection ε (4*k+1) +
    (3/8) * midpointInjection ε (4*k+2) + midpointInjection ε (4*k+3)

theorem binary_profile_block_bound (z : ℕ → K) (ε : ℕ → K)
    (hs : ∀ j, |z (j+1) - 4/5| ≤ (1/16) * |z j - 4/5| + binaryInjection ε j)
    (k : ℕ) : |z (3*(k+1)) - 4/5| ≤
      (1/4096) * |z (3*k) - 4/5| + binaryBlockInjection ε k := by
  have h0 := hs (3*k)
  have h1 := hs (3*k+1)
  have h2 := hs (3*k+2)
  have hindex : 3 * (k + 1) = 3*k+2+1 := by omega
  rw [hindex]
  unfold binaryBlockInjection
  linarith

theorem midpoint_profile_block_bound (z : ℕ → K) (ε : ℕ → K)
    (hs : ∀ j, |z (j+1) - 4/5| ≤ (3/8) * |z j - 4/5| + midpointInjection ε j)
    (k : ℕ) : |z (4*(k+1)) - 4/5| ≤
      (81/4096) * |z (4*k) - 4/5| + midpointBlockInjection ε k := by
  have h0 := hs (4*k)
  have h1 := hs (4*k+1)
  have h2 := hs (4*k+2)
  have h3 := hs (4*k+3)
  have i1 : 4*k+1+1 = 4*k+2 := by omega
  have i2 : 4*k+2+1 = 4*k+3 := by omega
  have i3 : 4*(k+1) = 4*k+3+1 := by omega
  rw [i1] at h1; rw [i2] at h2; rw [i3]
  unfold midpointBlockInjection
  norm_num
  linarith

theorem binary_profile_matched (z : ℕ → K) (ε : ℕ → K) (E₀ : K)
    (h₀ : |z 0 - 4/5| ≤ E₀)
    (hs : ∀ j, |z (j+1) - 4/5| ≤ (1/16) * |z j - 4/5| + binaryInjection ε j)
    (n : ℕ) : |z (3*n) - 4/5| ≤ envelope (fun _ => 1/4096) (binaryBlockInjection ε) E₀ n := by
  exact propagate (e := fun j => |z (3*j) - 4/5|) (by simpa using h₀) (fun _ => by norm_num)
    (binary_profile_block_bound z ε hs) n

theorem midpoint_profile_matched (z : ℕ → K) (ε : ℕ → K) (E₀ : K)
    (h₀ : |z 0 - 4/5| ≤ E₀)
    (hs : ∀ j, |z (j+1) - 4/5| ≤ (3/8) * |z j - 4/5| + midpointInjection ε j)
    (n : ℕ) : |z (4*n) - 4/5| ≤ envelope (fun _ => 81/4096) (midpointBlockInjection ε) E₀ n := by
  exact propagate (e := fun j => |z (4*j) - 4/5|) (by simpa using h₀) (fun _ => by norm_num)
    (midpoint_profile_block_bound z ε hs) n

theorem unequal_twelve_threshold (E₀ εb εm : K) :
    (1/4096 : K) * E₀ + (4095/2048) * εb ≤
      (81/4096) * E₀ + (5621/2048) * εm ↔
      4095 * εb ≤ 40 * E₀ + 5621 * εm := by
  constructor <;> intro h <;> linarith

theorem profile_twelve_threshold (E₀ : K) (eb em : ℕ → K) :
    (1/4096 : K) * E₀ + binaryBlockInjection eb 0 ≤
      (81/4096) * E₀ + midpointBlockInjection em 0 ↔
      binaryBlockInjection eb 0 ≤ midpointBlockInjection em 0 + (5/256) * E₀ := by
  constructor <;> intro h <;> linarith

theorem profile_matched_dominance (E₀ : K) (eb em : ℕ → K)
    (h₀ : 0 ≤ E₀) (hm : ∀ i, 0 ≤ em i)
    (h : ∀ j, binaryBlockInjection eb j ≤ midpointBlockInjection em j) (n : ℕ) :
    envelope (fun _ => 1/4096) (binaryBlockInjection eb) E₀ n ≤
      envelope (fun _ => 81/4096) (midpointBlockInjection em) E₀ n := by
  apply envelope_mono le_rfl h₀
  · intro _; norm_num
  · intro _; norm_num
  · intro j
    have hnon (i : ℕ) : 0 ≤ midpointInjection em i := by
      unfold midpointInjection
      exact add_nonneg (add_nonneg (div_nonneg (hm _) (by norm_num))
        (div_nonneg (hm _) (by norm_num))) (hm _)
    have h0 := hnon (4*j)
    have h1 := hnon (4*j+1)
    have h2 := hnon (4*j+2)
    have h3 := hnon (4*j+3)
    unfold midpointBlockInjection
    positivity
  · exact h

theorem measured_error_bound {d L dm Lm t ud uL : K}
    (hd : |dm - d| ≤ ud) (hL : |Lm - L| ≤ uL) :
    |(dm - t * Lm) - (d - t * L)| ≤ ud + |t| * uL := by
  calc
    _ = |(dm - d) - t * (Lm - L)| := by congr 1; ring
    _ ≤ |dm - d| + |t * (Lm - L)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add hd (mul_le_mul_of_nonneg_left hL (abs_nonneg _))

theorem measurement_within {e measured u τ : K}
    (h : |measured - e| ≤ u) (hτ : |measured| + u ≤ τ) : |e| ≤ τ := by
  have he := abs_sub measured (measured - e)
  have heq : measured - (measured - e) = e := by ring
  rw [heq] at he
  linarith

theorem measurement_outside {e measured u τ : K}
    (h : |measured - e| ≤ u) (hτ : τ < |measured| - u) : τ < |e| := by
  have he := abs_add_le e (measured - e)
  have heq : e + (measured - e) = measured := by ring
  rw [heq] at he
  linarith

end Ordered
end Fujimoto.Calibration
end
