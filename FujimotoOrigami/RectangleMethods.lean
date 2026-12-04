module

public import FujimotoOrigami.LineMethodSigns
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Polygons from rectangles (pp. 48–51) and the nonagon from a square (p. 44)

Almost every construction on these pages ends the same way: lay the corner `イ = (0,0)`
of a `w`-wide strip onto a point `P = (w, d)` of the right edge. The crease meets the
bottom edge at `E`, and the angle `∠ウEP` is the polygon's half central angle.

* `corner_fold` — `E = ((w² + d²)/(2w), 0)` is on the crease, and
  `∠ウEP = arctan (d/(w − e)) = 2 arctan (d/w)`.

Each construction just picks `d/w`:

| page | polygon | paper | `d/w` | Fujimoto | ideal | sign | Lean |
|------|---------|-------|-------|----------|-------|------|------|
| 48 | pentagon | 1:√2 | `1/2 − √2/8` | 35.82° | 36° | under | `pentagon_rect` |
| 50 | heptagon | 2:1 | `√5 − 2` | 26.57° | 25.71° | over | `heptagon_rect` |
| 50 | nonagon | 1:√2 | `√2/8` | 20.05° | 20° | over | `nonagon_rect` |
| 51 | decagon | 1:√2 | — (`½ arctan (1/√2)`) | 17.63° | 18° | under | `decagon_rect` |
| 51 | 11-gon | 2:1 | `√3/12` | 16.43° | 16.36° | over | `hendecagon_rect` |
| 44 | nonagon | square | — (`(π − arcsin ⅓)/8`) | 20.07° | 20° | over | `nonagon_square` |

The decoded constructions (which point `P`) are given with each theorem; `nonagon_B`,
`hendecagon_C` and `pentagon_rect_D` check the folds that produce them.
-/

@[expose] public section

namespace Fujimoto

open Real

/-- **Corner onto the edge.** Folding `(0,0)` onto `(w, d)` creases through
`E = ((w² + d²)/(2w), 0)`, and the angle at `E` is twice `arctan (d/w)`. -/
theorem corner_fold {w d : ℝ} (hw : 0 < w) (hd : 0 ≤ d) (hdw : d < w) :
    let e := (w ^ 2 + d ^ 2) / (2 * w)
    OnCrease (0, 0) (w, d) (e, 0) ∧ arctan (d / (w - e)) = 2 * arctan (d / w) := by
  intro e
  have hwe : w - e = (w ^ 2 - d ^ 2) / (2 * w) := by simp only [e]; field_simp; ring
  have hpos : 0 < w ^ 2 - d ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · simp only [OnCrease, d2, e]; field_simp; ring
  · have hx : d / w * (d / w) < 1 := by
      rw [div_mul_div_comm, div_lt_one (by positivity)]; nlinarith
    rw [two_mul, arctan_add hx, hwe]
    congr 1
    field_simp
    ring

/-- `cos (π/10)² = (5 + √5)/8`. -/
theorem cos_pi_div_ten_sq : cos (π / 10) ^ 2 = (5 + √5) / 8 := by
  rw [cos_sq, show 2 * (π / 10) = π / 5 by ring, cos_pi_div_five]; ring

/-- **Pentagon from 1:√2 paper (p. 48).** `w = √2`, height `1`; `B = (√2, √2 − 1)` from the
22.5° bisector at `A`, `C` the midpoint of the right edge, `D` the midpoint of `CB`, so
`d/w = (√2 − ½)/(2√2) = ½ − √2/8`. The fold angle `2 arctan (d/w) ≈ 35.82°` undershoots
`36°`. -/
theorem pentagon_rect : 2 * arctan (1 / 2 - √2 / 8) < π / 5 := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr0 : 0 ≤ √2 := sqrt_nonneg 2
  have hr2 : 141421 / 100000 < √2 := by nlinarith
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 : 0 ≤ √5 := sqrt_nonneg 5
  have h5u : √5 < 223607 / 100000 := by nlinarith
  suffices arctan (1 / 2 - √2 / 8) < π / 10 by linarith
  apply arctan_lt_of_cos_lt (by positivity) (by linarith [pi_pos])
  have hc0 : 0 < cos (π / 10) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [cos_pi_div_ten_sq, cos_arctan, div_pow, one_pow, sq_sqrt (by positivity),
    lt_div_iff₀ (by positivity)]
  nlinarith

/-- `D = ((√2 − ½)/2)` is the midpoint of `C = ½` and `B = √2 − 1`, and `d/w = ½ − √2/8`. -/
theorem pentagon_rect_D : ((1 / 2 + (√2 - 1)) / 2) / √2 = 1 / 2 - √2 / 8 := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr0 : √2 ≠ 0 := by positivity
  field_simp
  linear_combination (4 : ℝ) * hr

/-- **Heptagon from a 2:1 strip (p. 50).** Bisecting `∠Bイウ` with `tan = ½` puts `C` at
height `√5 − 2`; the fold angle is `2 arctan (√5 − 2) = arctan ½ ≈ 26.57°`, which
overshoots `180°/7 ≈ 25.71°`. -/
theorem heptagon_rect : 2 * arctan (√5 - 2) = arctan (1 / 2) ∧ π / 7 < arctan (1 / 2) := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 : 0 ≤ √5 := sqrt_nonneg 5
  have h5l : 2236 / 1000 < √5 := by nlinarith
  have h5u : √5 < 2237 / 1000 := by nlinarith
  refine ⟨?_, ?_⟩
  · have hx : (√5 - 2) * (√5 - 2) < 1 := by nlinarith
    rw [two_mul, arctan_add hx]
    congr 1
    rw [div_eq_iff (by nlinarith)]
    linear_combination (1 / 2 : ℝ) * h5
  · apply lt_arctan_of_lt_cos (by norm_num) (by positivity) (by linarith [pi_pos])
    calc cos (arctan (1 / 2)) < 9 / 10 := cos_arctan_lt (by norm_num) (by norm_num)
      _ < cos (π / 7) := cos_pi_div_seven_gt

/-- `B = (√2, ¼)` is where folding `エ = (√2, 1)` onto `A = (√2/2, 0)` creases the
right edge (p. 50). -/
theorem nonagon_B : OnCrease (√2 / 2, (0 : ℝ)) (√2, 1) (√2, 1 / 4) := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  simp only [OnCrease, d2]
  linear_combination (1 / 4 : ℝ) * hr

/-- **Nonagon from 1:√2 paper (p. 50).** `d/w = (¼)/√2 = √2/8`; the fold angle
`2 arctan (√2/8) ≈ 20.05°` overshoots `20°`. -/
theorem nonagon_rect : π / 9 < 2 * arctan (√2 / 8) := by
  suffices π / 18 < arctan (√2 / 8) by linarith
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr0 : 0 ≤ √2 := sqrt_nonneg 2
  apply lt_arctan_of_lt_cos (by positivity) (by positivity) (by linarith [pi_pos])
  have hcos := one_sub_sq_div_two_le_cos (x := π / 18)
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  calc cos (arctan (√2 / 8)) < 98474 / 100000 := by
        apply cos_arctan_lt (by norm_num)
        simp only [div_pow, hr]; norm_num
    _ < 1 - (π / 18) ^ 2 / 2 := by nlinarith
    _ ≤ cos (π / 18) := hcos

/-- **Decagon from 1:√2 paper (p. 51).** `A` is the midpoint of the top edge, so `イA`
makes `arctan (1/√2) ≈ 35.26°` with `イア`; bisecting gives `≈ 17.63°`, under `18°`. -/
theorem decagon_rect : arctan (√2 / 2) / 2 < π / 10 := by
  suffices arctan (√2 / 2) < π / 5 by linarith
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 : 0 ≤ √5 := sqrt_nonneg 5
  have h5u : √5 < 7 / 3 := by nlinarith
  apply arctan_lt_of_cos_lt (by positivity) (by linarith [pi_pos])
  rw [cos_pi_div_five]
  apply lt_cos_arctan
  simp only [div_pow, hr]
  nlinarith

/-- `C = (1, √3/6)`: from `A = (½, 0)`, laying `ウ` onto the line `x = ¾` turns it by 60°,
and the 30° crease from `A` meets the right edge at height `½ · tan 30° = √3/6` (p. 51). -/
theorem hendecagon_C {s : ℝ} (hs : s ^ 2 = 3) :
    ((3 : ℝ) / 4 - 1 / 2) ^ 2 + (s / 4) ^ 2 = (1 / 2) ^ 2 ∧
      OnCrease (1, (0 : ℝ)) (3 / 4, s / 4) (1 / 2, 0) ∧
      OnCrease (1, (0 : ℝ)) (3 / 4, s / 4) (1, s / 6) := by
  refine ⟨by linear_combination (1 / 16) * hs, ?_, ?_⟩
  · simp only [OnCrease, d2]; linear_combination (-1 / 16 : ℝ) * hs
  · simp only [OnCrease, d2]; linear_combination (1 / 48 : ℝ) * hs

/-- **11-gon from a 2:1 strip (p. 51).** `D` is the midpoint of `Cウ`, at height `√3/12`;
the fold angle `2 arctan (√3/12) ≈ 16.43°` overshoots `180°/11 ≈ 16.36°`. -/
theorem hendecagon_rect : π / 11 < 2 * arctan (√3 / 12) := by
  suffices π / 22 < arctan (√3 / 12) by linarith
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  apply lt_arctan_of_lt_cos (by positivity) (by positivity) (by linarith [pi_pos])
  have hcos := one_sub_sq_div_two_le_cos (x := π / 22)
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  calc cos (arctan (√3 / 12)) < 98975 / 100000 := by
        apply cos_arctan_lt (by norm_num)
        simp only [div_pow, h3]; norm_num
    _ < 1 - (π / 22) ^ 2 / 2 := by nlinarith
    _ ≤ cos (π / 22) := hcos

/-- `cos (π/9) < 0.94`, from `cos (3 · π/9) = ½`. -/
theorem cos_pi_div_nine_lt : cos (π / 9) < 94 / 100 := by
  have h3 := cos_three_mul (π / 9)
  rw [show 3 * (π / 9) = π / 3 by ring, cos_pi_div_three] at h3
  have hc : 1 / 2 < cos (π / 9) := by
    rw [← cos_pi_div_three]
    apply cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [pi_pos])
    linarith [pi_pos]
  nlinarith [sq_nonneg (cos (π / 9) - 94 / 100), sq_nonneg (cos (π / 9))]

/-- **Nonagon from a square (p. 44).** Folding the square in half, `E = (1, √2/8)` on the
right edge sees the bottom from the centre `O = (½, 0)` at `β = arctan (√2/4)`, with
`sin β = ⅓` exactly (`19.47°`). Bisecting `∠COE` and quartering gives `(π − β)/8`, which
overshoots `π/9` (`20.07°` against `20°`). -/
theorem nonagon_square :
    9 * ((1 / 2 : ℝ) * (√2 / 8)) ^ 2 = ((1 / 2) ^ 2) * ((1 / 2) ^ 2 + (√2 / 8) ^ 2) ∧
      π / 9 < (π - arctan (√2 / 4)) / 8 := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  refine ⟨by simp only [mul_pow, div_pow, hr]; norm_num, ?_⟩
  suffices arctan (√2 / 4) < π / 9 by linarith
  apply arctan_lt_of_cos_lt (by positivity) (by linarith [pi_pos])
  calc cos (π / 9) < 94 / 100 := cos_pi_div_nine_lt
    _ < cos (arctan (√2 / 4)) := by
        apply lt_cos_arctan
        simp only [div_pow, hr]; norm_num

end Fujimoto

end
