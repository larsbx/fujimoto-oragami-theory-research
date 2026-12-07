import FujimotoOrigami
open Fujimoto Fujimoto.Calibration

example : evalProgram [] (1 : ℚ) = 1 := by norm_num [evalProgram, Op.eval]
example : evalProgram [.flip] (1 : ℚ) = 0 := by norm_num [evalProgram, Op.eval]
example : programCharge 3 1 [.flip] = 0 := by decide
example : evalProgram [.near, .near] (1 : ℚ) = 1 / 3 := by norm_num [evalProgram, Op.eval]
example : PhiReach (1 / 3) 2 := phiReach_third
example : evalProgram [.half,.half,.far] (1 : ℚ) = 4/5 := by norm_num [evalProgram, Op.eval]
example : programCharge 1 1 [.half,.half,.far] = 3 := by decide
example : programCharge 3 1 [.half,.half,.far] = 5 := by decide
example : MixReach (4/5) 3 := by
  have h := program_mixReach [.half,.half,.far]
  rw [show evalProgram [.half,.half,.far] (1 : ℚ) = 4 / 5 by norm_num [evalProgram, Op.eval],
      show programCharge 1 1 [.half,.half,.far] = 3 by decide] at h
  exact h
example : Interval.checked (1/1500 : ℚ) (1/500) [.half,.half,.far] ⟨1,1⟩ =
    some ⟨498749/625500,501249/624500⟩ := by norm_num [Interval.checked, Interval.Valid, Interval.step, Op.eval]
example : Interval.worst (⟨498749/625500,501249/624500⟩ : Interval ℚ) (4/5) =
    1649/624500 := by norm_num [Interval.worst,max_def]
example : Interval.worst (⟨498749/625500,501249/624500⟩ : Interval ℚ) (4/5) ≤
    1649/624500 := by norm_num [Interval.worst,max_def]
example : ¬ (Interval.worst (⟨498749/625500,501249/624500⟩ : Interval ℚ) (4/5) ≤
    1649/624500 - 1/15000000) := by norm_num [Interval.worst,max_def]
example : Interval.checked (1/1500 : ℚ) (1/500) [.flip,.half,.flip] ⟨1,1⟩ = none := by
  norm_num [Interval.checked,Interval.Valid,Interval.step,Op.eval]
example : Interval.checked (0 : ℚ) (1/500) [.flip,.half,.flip] ⟨1,1⟩ = some ⟨1,1⟩ := by
  norm_num [Interval.checked,Interval.Valid,Interval.step,Op.eval]
example : Interval.checked (-1 : ℚ) 0 [] ⟨1,1⟩ = none := by norm_num [Interval.checked,Interval.Valid]
example : Interval.checked (0 : ℚ) 0 [.near] ⟨-1,0⟩ = none := by norm_num [Interval.checked,Interval.Valid]
example : |Op.far.eval (-1/2 : ℚ)-Op.far.eval 0| > |(-1/2 : ℚ)-0| := by norm_num [Op.eval]
example : envelope (fun _ => (1 : ℚ)) (fun _ => 1/100) (1/5) 12 = 8/25 := by norm_num [envelope]
example : envelope (fun _ => (0 : ℚ)) (fun _ => 1/100) (1/5) 3 = 1/100 := by norm_num [envelope]
example : binaryPerturbed (fun _ => (1/1500 : ℚ)) [.B,.B,.A,.A] (4/5)-4/5 = (15/8)/1500 := by
  norm_num [binaryPerturbed,Fold.step,Fold.bit]
example : markPerturbed (4/5 : ℚ) (fun _ => 1/1500) fujimotoFifths - 4/5 = (7/4)/1500 := by
  norm_num [markPerturbed,fujimotoFifths]
example : fujimotoFifths.creases.card = 3 := by decide
example : evalProgram [.half,.half,.flip] (4/5 : ℚ) = 4/5 := by norm_num [evalProgram,Op.eval]
example : (4947/12490 : ℚ)/4+3/20=12441/49960 := by norm_num
example (actual : ℝ) (h : Interval.Runs (↑(1/1500 : ℚ) : ℝ) (↑(1/500 : ℚ) : ℝ) [.half,.half,.far] 1 actual) :
    |actual-(↑(4/5 : ℚ) : ℝ)| ≤ (↑(1/300 : ℚ) : ℝ) := by
  exact Interval.rational_certificate_real (w := [.half,.half,.far]) (εh := 1/1500) (εd := 1/500) (target := 4/5) (tol := 1/300)
    (J := ⟨498749/625500,501249/624500⟩) (by norm_num) (by norm_num)
    (by norm_num [Interval.checked,Interval.Valid,Interval.step,Op.eval]) (by norm_num [Interval.worst,max_def]) h
