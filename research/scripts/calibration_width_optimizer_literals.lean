import FujimotoOrigami.CalibrationWidthComparison
import FujimotoOrigami.CalibrationWidthFastCheck

open Fujimoto.Calibration
open Fujimoto.Calibration.WidthSearch
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

namespace WidthLiteralControls

def fractionCfg : Settings := { target := (4 / 5 : ℚ), kind := .actualFraction, nominalLength := (150 / 1 : ℚ), lengthLo := (149 / 1 : ℚ), lengthHi := (151 / 1 : ℚ), tolerance := (21 / 100 : ℚ), halfProfile := [(1 / 10 : ℚ), (1 / 10 : ℚ), (3 / 25 : ℚ), (3 / 50 : ℚ), (2 / 25 : ℚ), (1 / 10 : ℚ), (1 / 10 : ℚ), (1 / 10 : ℚ)], divisionProfile := [(3 / 10 : ℚ), (3 / 10 : ℚ), (3 / 10 : ℚ), (9 / 25 : ℚ), (9 / 25 : ℚ), (9 / 25 : ℚ), (9 / 25 : ℚ), (9 / 25 : ℚ)], countBudget := 8, paperBudget := 12, divisionCost := 3, halfCost := 1 }

def fraction7Cfg : Settings := fractionCfg.withTolerance (21 / 100 : ℚ)
def fraction7Word : List Op := [Op.half, Op.half, Op.far, Op.half, Op.half, Op.flip]
def fraction7State : State := (run fraction7Cfg State.initial fraction7Word).getD State.initial
def fraction7Witness : Witness := ⟨fraction7State,fraction7Word,⟨7,5,(0 : ℚ),(77797 / 372200 : ℚ),(77797 / 372200 : ℚ)⟩⟩
theorem fraction7_valid : fraction7Cfg.Valid := by decide +kernel
theorem fraction7_reached : run fraction7Cfg State.initial fraction7Word = some fraction7State := by decide +kernel
theorem fraction7_value : fraction7Witness.value = objective fraction7Cfg fraction7State ∧ Exact fraction7Cfg fraction7State :=
  value_checked (valueCheckFast_sound (s := fraction7Cfg) (w := fraction7Witness) (by decide +kernel))
theorem fraction7_robust : Robust fraction7Cfg fraction7Word := by
  apply upper_accepts fraction7_valid fraction7_reached
  rw [← fraction7_value.1]
  decide +kernel
theorem fraction7_attained :
    ∃ L d : ℝ, (fraction7Cfg.lengthLo:ℝ) ≤ L ∧ L ≤ (fraction7Cfg.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((fraction7Cfg.steps 0 fraction7Word).map Profile.Step.toReal) L d ∧
      |d-Search.physicalTarget fraction7Cfg L| = (fraction7Witness.value.total:ℝ) := by
  rw [fraction7_value.1]
  exact (exact_attainment fraction7_valid fraction7_reached fraction7_value.2).2

def fraction9Cfg : Settings := fractionCfg.withTolerance (203 / 1000 : ℚ)
def fraction9Word : List Op := [Op.half, Op.half, Op.far, Op.half, Op.half, Op.flip, Op.half, Op.half, Op.flip]
def fraction9State : State := (run fraction9Cfg State.initial fraction9Word).getD State.initial
def fraction9Witness : Witness := ⟨fraction9State,fraction9Word,⟨9,7,(0 : ℚ),(301117 / 1488800 : ℚ),(301117 / 1488800 : ℚ)⟩⟩
theorem fraction9_valid : fraction9Cfg.Valid := by decide +kernel
theorem fraction9_reached : run fraction9Cfg State.initial fraction9Word = some fraction9State := by decide +kernel
theorem fraction9_value : fraction9Witness.value = objective fraction9Cfg fraction9State ∧ Exact fraction9Cfg fraction9State :=
  value_checked (valueCheckFast_sound (s := fraction9Cfg) (w := fraction9Witness) (by decide +kernel))
theorem fraction9_robust : Robust fraction9Cfg fraction9Word := by
  apply upper_accepts fraction9_valid fraction9_reached
  rw [← fraction9_value.1]
  decide +kernel
theorem fraction9_attained :
    ∃ L d : ℝ, (fraction9Cfg.lengthLo:ℝ) ≤ L ∧ L ≤ (fraction9Cfg.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((fraction9Cfg.steps 0 fraction9Word).map Profile.Step.toReal) L d ∧
      |d-Search.physicalTarget fraction9Cfg L| = (fraction9Witness.value.total:ℝ) := by
  rw [fraction9_value.1]
  exact (exact_attainment fraction9_valid fraction9_reached fraction9_value.2).2

def fraction12Cfg : Settings := fractionCfg.withTolerance (2021 / 10000 : ℚ)
def fraction12Word : List Op := [Op.half, Op.far, Op.near, Op.half, Op.flip, Op.half, Op.half, Op.flip, Op.half, Op.half, Op.flip]
def fraction12State : State := (run fraction12Cfg State.initial fraction12Word).getD State.initial
def fraction12Witness : Witness := ⟨fraction12State,fraction12Word,⟨12,8,(0 : ℚ),(224025013 / 1109006400 : ℚ),(224025013 / 1109006400 : ℚ)⟩⟩
theorem fraction12_valid : fraction12Cfg.Valid := by decide +kernel
theorem fraction12_reached : run fraction12Cfg State.initial fraction12Word = some fraction12State := by decide +kernel
theorem fraction12_value : fraction12Witness.value = objective fraction12Cfg fraction12State ∧ Exact fraction12Cfg fraction12State :=
  value_checked (valueCheckFast_sound (s := fraction12Cfg) (w := fraction12Witness) (by decide +kernel))
theorem fraction12_robust : Robust fraction12Cfg fraction12Word := by
  apply upper_accepts fraction12_valid fraction12_reached
  rw [← fraction12_value.1]
  decide +kernel
theorem fraction12_attained :
    ∃ L d : ℝ, (fraction12Cfg.lengthLo:ℝ) ≤ L ∧ L ≤ (fraction12Cfg.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((fraction12Cfg.steps 0 fraction12Word).map Profile.Step.toReal) L d ∧
      |d-Search.physicalTarget fraction12Cfg L| = (fraction12Witness.value.total:ℝ) := by
  rw [fraction12_value.1]
  exact (exact_attainment fraction12_valid fraction12_reached fraction12_value.2).2
def nominalCfg : Settings := { target := (4 / 5 : ℚ), kind := .nominalDistance, nominalLength := (150 / 1 : ℚ), lengthLo := (149 / 1 : ℚ), lengthHi := (151 / 1 : ℚ), tolerance := (101 / 100 : ℚ), halfProfile := [(1 / 10 : ℚ), (1 / 10 : ℚ), (3 / 25 : ℚ), (3 / 50 : ℚ), (2 / 25 : ℚ), (1 / 10 : ℚ), (1 / 10 : ℚ), (1 / 10 : ℚ)], divisionProfile := [(3 / 10 : ℚ), (3 / 10 : ℚ), (3 / 10 : ℚ), (9 / 25 : ℚ), (9 / 25 : ℚ), (9 / 25 : ℚ), (9 / 25 : ℚ), (9 / 25 : ℚ)], countBudget := 8, paperBudget := 12, divisionCost := 3, halfCost := 1 }

def nominal7Cfg : Settings := nominalCfg.withTolerance (101 / 100 : ℚ)
def nominal7Word : List Op := [Op.half, Op.half, Op.far, Op.half, Op.half, Op.flip]
def nominal7State : State := (run nominal7Cfg State.initial nominal7Word).getD State.initial
def nominal7Witness : Witness := ⟨nominal7State,nominal7Word,⟨7,5,(4 / 5 : ℚ),(77797 / 372200 : ℚ),(375557 / 372200 : ℚ)⟩⟩
theorem nominal7_valid : nominal7Cfg.Valid := by decide +kernel
theorem nominal7_reached : run nominal7Cfg State.initial nominal7Word = some nominal7State := by decide +kernel
theorem nominal7_value : nominal7Witness.value = objective nominal7Cfg nominal7State ∧ Exact nominal7Cfg nominal7State :=
  value_checked (valueCheckFast_sound (s := nominal7Cfg) (w := nominal7Witness) (by decide +kernel))
theorem nominal7_robust : Robust nominal7Cfg nominal7Word := by
  apply upper_accepts nominal7_valid nominal7_reached
  rw [← nominal7_value.1]
  decide +kernel
theorem nominal7_attained :
    ∃ L d : ℝ, (nominal7Cfg.lengthLo:ℝ) ≤ L ∧ L ≤ (nominal7Cfg.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((nominal7Cfg.steps 0 nominal7Word).map Profile.Step.toReal) L d ∧
      |d-Search.physicalTarget nominal7Cfg L| = (nominal7Witness.value.total:ℝ) := by
  rw [nominal7_value.1]
  exact (exact_attainment nominal7_valid nominal7_reached nominal7_value.2).2

def nominal9Cfg : Settings := nominalCfg.withTolerance (1003 / 1000 : ℚ)
def nominal9Word : List Op := [Op.half, Op.half, Op.far, Op.half, Op.half, Op.flip, Op.half, Op.half, Op.flip]
def nominal9State : State := (run nominal9Cfg State.initial nominal9Word).getD State.initial
def nominal9Witness : Witness := ⟨nominal9State,nominal9Word,⟨9,7,(4 / 5 : ℚ),(301117 / 1488800 : ℚ),(756101 / 754400 : ℚ)⟩⟩
theorem nominal9_valid : nominal9Cfg.Valid := by decide +kernel
theorem nominal9_reached : run nominal9Cfg State.initial nominal9Word = some nominal9State := by decide +kernel
theorem nominal9_value : nominal9Witness.value = objective nominal9Cfg nominal9State ∧ Exact nominal9Cfg nominal9State :=
  value_checked (valueCheckFast_sound (s := nominal9Cfg) (w := nominal9Witness) (by decide +kernel))
theorem nominal9_robust : Robust nominal9Cfg nominal9Word := by
  apply upper_accepts nominal9_valid nominal9_reached
  rw [← nominal9_value.1]
  decide +kernel
theorem nominal9_attained :
    ∃ L d : ℝ, (nominal9Cfg.lengthLo:ℝ) ≤ L ∧ L ≤ (nominal9Cfg.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((nominal9Cfg.steps 0 nominal9Word).map Profile.Step.toReal) L d ∧
      |d-Search.physicalTarget nominal9Cfg L| = (nominal9Witness.value.total:ℝ) := by
  rw [nominal9_value.1]
  exact (exact_attainment nominal9_valid nominal9_reached nominal9_value.2).2

def nominal12Cfg : Settings := nominalCfg.withTolerance (10021 / 10000 : ℚ)
def nominal12Word : List Op := [Op.half, Op.far, Op.near, Op.half, Op.flip, Op.half, Op.half, Op.flip, Op.half, Op.half, Op.flip]
def nominal12State : State := (run nominal12Cfg State.initial nominal12Word).getD State.initial
def nominal12Witness : Witness := ⟨nominal12State,nominal12Word,⟨12,8,(4 / 5 : ℚ),(224025013 / 1109006400 : ℚ),(4565104727 / 4555969600 : ℚ)⟩⟩
theorem nominal12_valid : nominal12Cfg.Valid := by decide +kernel
theorem nominal12_reached : run nominal12Cfg State.initial nominal12Word = some nominal12State := by decide +kernel
theorem nominal12_value : nominal12Witness.value = objective nominal12Cfg nominal12State ∧ Exact nominal12Cfg nominal12State :=
  value_checked (valueCheckFast_sound (s := nominal12Cfg) (w := nominal12Witness) (by decide +kernel))
theorem nominal12_robust : Robust nominal12Cfg nominal12Word := by
  apply upper_accepts nominal12_valid nominal12_reached
  rw [← nominal12_value.1]
  decide +kernel
theorem nominal12_attained :
    ∃ L d : ℝ, (nominal12Cfg.lengthLo:ℝ) ≤ L ∧ L ≤ (nominal12Cfg.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((nominal12Cfg.steps 0 nominal12Word).map Profile.Step.toReal) L d ∧
      |d-Search.physicalTarget nominal12Cfg L| = (nominal12Witness.value.total:ℝ) := by
  rw [nominal12_value.1]
  exact (exact_attainment nominal12_valid nominal12_reached nominal12_value.2).2

end WidthLiteralControls

#print axioms WidthLiteralControls.fraction7_valid
#print axioms WidthLiteralControls.fraction7_reached
#print axioms WidthLiteralControls.fraction7_value
#print axioms WidthLiteralControls.fraction7_robust
#print axioms WidthLiteralControls.fraction7_attained
#print axioms WidthLiteralControls.fraction9_valid
#print axioms WidthLiteralControls.fraction9_reached
#print axioms WidthLiteralControls.fraction9_value
#print axioms WidthLiteralControls.fraction9_robust
#print axioms WidthLiteralControls.fraction9_attained
#print axioms WidthLiteralControls.fraction12_valid
#print axioms WidthLiteralControls.fraction12_reached
#print axioms WidthLiteralControls.fraction12_value
#print axioms WidthLiteralControls.fraction12_robust
#print axioms WidthLiteralControls.fraction12_attained
#print axioms WidthLiteralControls.nominal7_valid
#print axioms WidthLiteralControls.nominal7_reached
#print axioms WidthLiteralControls.nominal7_value
#print axioms WidthLiteralControls.nominal7_robust
#print axioms WidthLiteralControls.nominal7_attained
#print axioms WidthLiteralControls.nominal9_valid
#print axioms WidthLiteralControls.nominal9_reached
#print axioms WidthLiteralControls.nominal9_value
#print axioms WidthLiteralControls.nominal9_robust
#print axioms WidthLiteralControls.nominal9_attained
#print axioms WidthLiteralControls.nominal12_valid
#print axioms WidthLiteralControls.nominal12_reached
#print axioms WidthLiteralControls.nominal12_value
#print axioms WidthLiteralControls.nominal12_robust
#print axioms WidthLiteralControls.nominal12_attained
