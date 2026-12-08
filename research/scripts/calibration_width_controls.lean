import FujimotoOrigami.CalibrationWidthSpecial
import FujimotoOrigami.CalibrationGeometry

open Fujimoto Fujimoto.Calibration
open Fujimoto.Calibration.Geometry
open Fujimoto.Calibration.Width

-- A repeated shared child is one literal crease, with one residual value.
def shared : Mark := .mid .guess .one
def repeated : Mark := .mid shared shared

example : repeated.creases.card = 2 := by decide +kernel
example : repeated.depth = 2 := by decide +kernel
example : markEnvelope (1/10 : ℚ) (fun _ => 1/100) repeated = 7/100 := by decide +kernel
example : |markPerturbed (3/5 : ℚ) (fun _ => 1/100) repeated -
    repeated.eval (1/2 : ℚ)| = 7/100 := by decide +kernel

-- Unequal rectangular sides make the naive height-normalized map incorrect.
example : rectanglePoint (100 : ℚ) 150 25 = (20,120) := by decide +kernel
example : rectangleFar (100 : ℚ) 150 25 = 120 := by decide +kernel
example : (150 : ℚ) * Op.far.eval (25/150) = 900/7 := by decide +kernel
example : rectangleFar (100 : ℚ) 150 25 ≠ 150 * Op.far.eval (25/150) := by decide +kernel
example : OnLine ((0:ℚ),150) (100,0) (rectanglePoint 100 150 25) ∧
    OnLine ((0:ℚ),0) (25,150) (rectanglePoint 100 150 25) :=
  rectangle_transfer 100 150 25 (by norm_num) (by norm_num) (by norm_num)

example : OnCrease ((0:ℚ),125) (25,150) (10,140) := by
  have h := (rectangle_copy_crease (h := (150:ℚ)) (d := 25) (x := 10) (y := 140)
    (by norm_num)).mpr (by norm_num)
  simpa only [show (150:ℚ)-25=125 by norm_num] using h
example : ¬ OnCrease ((0:ℚ),125) (25,150) (10,139) := by
  have h := rectangle_copy_crease (h := (150:ℚ)) (d := 25) (x := 10) (y := 139) (by norm_num)
  rw [show (150:ℚ)-25=125 by norm_num] at h
  rw [h]
  norm_num

-- Positive width, independent dimensional errors and an ideal (not executed) angle.
example (v e : ℝ) (hv : 149 ≤ v) (hw : |v-150| ≤ 1)
    (he : 0 ≤ e) (hd : |e-120| ≤ 1/4) (hed : e<v) :
    |Real.arctan (e/(v-(v^2+e^2)/(2*v))) -
      Real.arctan (120/(150-(150^2+120^2)/(2*150)))| ≤ (21:ℝ)/1490 := by
  apply (corner_angle_width_bound (w := 150) (d := 120) (l := 149)
    (by norm_num) (by norm_num) hv (by norm_num) he (by norm_num) hed).trans
  nlinarith

-- Zero width uncertainty collapses the mesh interval even with nonzero noise.
example : mesh (x5Profile (1/10:ℚ) (3/25) (7/20)) (4/5) 2 150 150 =
    some ⟨x5Error 150 (1/10:ℚ) (3/25) (7/20),
      x5Error 150 (1/10:ℚ) (3/25) (7/20)⟩ := by decide +kernel

-- A lower-width illegal prefix is refused instead of clipped.
example : mesh ([⟨Op.flip,0⟩,⟨Op.half,1/10⟩] : List (Profile.Step ℚ))
    (4/5) 2 149 151 = none := by decide +kernel
