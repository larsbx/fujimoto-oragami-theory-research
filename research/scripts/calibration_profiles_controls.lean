import FujimotoOrigami.CalibrationProfiles
import FujimotoOrigami.CalibrationBudget

open Fujimoto Fujimoto.Calibration

-- Refuse a noisy free flip, a negative allowance and a prefix leaving the strip.
example : Profile.checked ([⟨.flip, 1/100⟩] : List (Profile.Step ℚ)) ⟨1,1⟩ = none := by
  norm_num [Profile.checked, Profile.Step.Valid, Interval.Valid]

example : Profile.checked ([⟨.half, -1/100⟩] : List (Profile.Step ℚ)) ⟨1,1⟩ = none := by
  norm_num [Profile.checked, Profile.Step.Valid, Interval.Valid]

example : Profile.checked ([⟨.flip, 0⟩, ⟨.half, 1/100⟩, ⟨.flip, 0⟩] : List (Profile.Step ℚ)) ⟨1,1⟩ = none := by
  norm_num [Profile.checked, Profile.Step.Valid, Profile.Step.advance, Interval.Valid, Interval.step, Op.eval]

-- The fixed nominal target is impossible even with zero noise in this ratio model.
example (x : ℝ) : ¬ (∀ L : ℝ, 149 ≤ L → L ≤ 151 → |L*x-120| ≤ 1/4) := by
  intro h
  have hf := Profile.nominal_width_unavoidable (x := x) (d := (120 : ℝ)) (l := 149) (u := 151)
    (tol := 1/4) (by norm_num) (by norm_num) h
  norm_num at hf

example : (Profile.distanceBox (149 : ℚ) 151 ⟨4/5,4/5⟩).worst 120 = 4/5 := by
  norm_num [Profile.distanceBox, Interval.worst, max_def]

def bProfile (i : ℕ) : ℚ :=
  match i % 4 with
  | 0 => 1/10
  | 1 => 3/25
  | 2 => 2/25
  | _ => 7/50

def mProfile (i : ℕ) : ℚ :=
  match i % 3 with
  | 0 => 9/100
  | 1 => 11/100
  | _ => 2/25

example : binaryBlockInjection bProfile 0 = 24297/102400 := by
  norm_num [binaryBlockInjection, binaryInjection, bProfile]
example : midpointBlockInjection mProfile 0 = 50589/204800 := by
  norm_num [midpointBlockInjection, midpointInjection, mProfile]

example : ¬ ((1/4096 : ℚ)*30 + (4095/2048)*(1/2) ≤ (81/4096)*30 + (5621/2048)*(1/10)) := by
  rw [unequal_twelve_threshold]
  norm_num

-- Inclusive boundary. Equality at an uncertainty lower endpoint is not a strict refusal.
example (e : ℝ) (h : |(1/5 : ℝ)-e| ≤ 1/20) : |e| ≤ 1/4 :=
  measurement_within h (by norm_num)
example (e : ℝ) (h : |(301/1000 : ℝ)-e| ≤ 1/20) : (1/4 : ℝ) < |e| :=
  measurement_outside h (by norm_num)
