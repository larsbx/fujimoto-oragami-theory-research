import FujimotoOrigami.CalibrationWidthComparison
import FujimotoOrigami.CalibrationWidthFastCheck

open Fujimoto.Calibration
open Fujimoto.Calibration.WidthSearch

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

namespace WidthOptimizerControls

-- Zero paid budget is still a graph with both reading ends. Exact values,
-- root, both flip links, witnesses, cover and strict order all check.
def zero : Settings := {
  target := 1, kind := .actualFraction, nominalLength := 1, lengthLo := 1,
  lengthHi := 2, tolerance := 0, halfProfile := [], divisionProfile := [],
  countBudget := 0, paperBudget := 0, divisionCost := 1, halfCost := 1 }

def one : Witness := ⟨State.initial,[],⟨0,0,0,0,0⟩⟩
def other : Witness := ⟨State.initial.mirror,[.flip],⟨0,0,2,0,2⟩⟩
def ptr0 : Pointer := ⟨[],0⟩
def ptr1 : Pointer := ⟨[],1⟩
def t0 : Ticket := ⟨other,some (ptr1,.flip),none,none,none,some ptr1,0⟩
def t1 : Ticket := ⟨one,none,none,none,none,some ptr0,0⟩
def book : Book := .leaf 0 [t0,t1]

theorem positive : Certificate zero book [one] (some one) where
  config := by decide +kernel
  root := ⟨ptr1,by decide +kernel⟩
  closed := by decide +kernel
  frontier := by decide +kernel
  selection := by decide +kernel

example : checkPartFast zero book [one] book = true := by decide +kernel
example : valueCheckFast zero { other with value := { other.value with total := 0 } } = false := by decide +kernel
example : run zero State.initial [.flip,.flip,.flip] = some other.state := by decide +kernel
example : run zero State.initial [.flip,.flip] = some State.initial := by decide +kernel
example : ∀ x, InLayer book 0 x ↔ x = State.initial ∨ x = State.initial.mirror :=
  layer_zero positive
example : Robust zero one.word := (selected_robust_optimal positive).2.1

-- Omission, extra state, bad parent/reference, noncanonical free flips,
-- incorrect paid depth, false objective and false acceptance.
example : checkPart zero (.leaf 0 [t1]) [one] (.leaf 0 [t1]) = false := by decide +kernel
example : boundaryCheck book (.leaf 0 [t1]) = false := by decide +kernel
example : provenanceCheck zero book { t0 with parent := some (ptr0,.flip) } = false := by decide +kernel
example : edgeCheck zero book { t1 with flip := some ptr1 } .flip = false := by decide +kernel
example : edgeCheck zero book { t1 with near := some ptr0 } .near = false := by decide +kernel
example : checkPart zero book [one] (.leaf 1 [t0,t1]) = false := by decide +kernel
def longFlip : Ticket := { t0 with entry := { other with word := [.flip,.flip,.flip] } }
example : edgeCheck zero (.leaf 0 [longFlip,t1]) t1 .flip = false := by decide +kernel
example : valueCheck zero { other with value := { other.value with total := 0 } } = false := by decide +kernel
example : rowCheck zero book [other] t1 = false := by decide +kernel
example : frontCheck zero [one,other] = false := by decide +kernel
example : selectionCheck zero [one] none = false := by decide +kernel

-- The representation is not a minimal extensional quotient. At equal paid
-- charges and zero allowances, half and near reach equal constant functions,
-- but the homogeneous coefficient pairs distinguish them. Both remain.
def small : Settings := { zero with
  target := 1/2, lengthHi := 1, countBudget := 1, paperBudget := 1,
  halfProfile := [0], divisionProfile := [0] }
def hState : State := (run small State.initial [.half]).getD State.initial
def nState : State := (run small State.initial [.near]).getD State.initial
example : run small State.initial [.half] = some hState := by decide +kernel
example : run small State.initial [.near] = some nState := by decide +kernel
example : hState.base = nState.base ∧ hState.key ≠ nState.key := by decide +kernel
example : hState.boxAt (1:ℚ) = nState.boxAt (1:ℚ) := by decide +kernel
def hTicket : Ticket := ⟨⟨hState,[.half],⟨1,1,0,0,0⟩⟩,none,none,none,none,none,0⟩
def nTicket : Ticket := ⟨⟨nState,[.near],⟨1,1,0,0,0⟩⟩,none,none,none,none,none,0⟩
example : edgeCheck small (.leaf 1 [nTicket]) { t1 with half := some ptr0 } .half = false := by decide +kernel
example : edgeCheck { small with halfProfile := [1/10] } (.leaf 1 [hTicket])
    { t1 with half := some ptr0 } .half = false := by decide +kernel
example : run { small with halfProfile := [1] } State.initial [.half,.flip] = none := by decide +kernel

-- Synthetic algebraic substitution, not a claim these states are reachable.
-- Same base interval at L=1; different functions at L=2. A common paid
-- continuation still agrees at the lower width and still differs globally.
def base : Search.State := ⟨1/2,⟨2/5,3/5⟩,2,2⟩
def a : State := ⟨base,[(1/2,1),(-1/10,0),(0,0)],[(1/2,1),(1/10,0),(0,0)]⟩
def b : State := ⟨base,[(1/2,1),(0,0),(-1/10,0)],[(1/2,1),(0,0),(1/10,0)]⟩
def more : Settings := { small with
  lengthHi := 2, countBudget := 3, paperBudget := 3,
  halfProfile := [0,0,0],divisionProfile := [0,0,0] }
def ya : State := (advance more a .half).getD State.initial
def yb : State := (advance more b .half).getD State.initial
example : a.base = b.base ∧ a.boxAt (1:ℚ) = b.boxAt (1:ℚ) ∧
    a.boxAt (2:ℚ) ≠ b.boxAt (2:ℚ) := by decide +kernel
example : advance more a .half = some ya ∧ advance more b .half = some yb ∧
    ya.base = yb.base ∧ ya.key ≠ yb.key ∧ ya.boxAt (2:ℚ) ≠ yb.boxAt (2:ℚ) := by decide +kernel

-- A polynomial that vanishes at both endpoints but is negative in the interior.
example : Poly.nonnegative 1 2 [2,-3,1] = false := by decide +kernel
example : Poly.eval (3/2:ℚ) [2,-3,1] = -1/4 := by decide +kernel

-- A real reachable broad-band example where the sufficient sign check fails.
-- It is not asserted to have an interior maximum; the attained lower and
-- universal upper are checked, and exact objective claims are refused.
def broad : Settings := {
  target := 3/8, kind := .actualFraction, nominalLength := 20,
  lengthLo := 1, lengthHi := 10000, tolerance := 1/4,
  halfProfile := [1/20,3/50,2/25,11/100], divisionProfile := [1/5,19/100,6/25,1/10],
  countBudget := 4, paperBudget := 10, divisionCost := 3, halfCost := 1 }
def broadWord : List Op := [.half,.far,.far,.near]
def broadState : State := (run broad State.initial broadWord).getD State.initial
theorem broad_valid : broad.Valid := by decide +kernel
theorem broad_reached : run broad State.initial broadWord = some broadState := by decide +kernel
theorem broad_enclosure : totalBounds broad broadState = ⟨1753551/7042760,132052573233/56342080⟩ :=
  by decide +kernel
example : sharpCheck broad broadState broad.target (fractionCell broad broadState broad.target).lower = false :=
  by decide +kernel
example : ¬ Exact broad broadState := by decide +kernel
example : (totalBounds broad broadState).lower < broad.tolerance ∧
    broad.tolerance < (totalBounds broad broadState).upper := by decide +kernel
example : valueCheck broad ⟨broadState,broadWord,objectiveLower broad broadState⟩ = false := by decide +kernel
example : valueCheckFast broad ⟨broadState,broadWord,objectiveLower broad broadState⟩ = false := by decide +kernel

theorem broad_physical_enclosure :
    (∀ L d : ℝ, (broad.lengthLo:ℝ) ≤ L → L ≤ (broad.lengthHi:ℝ) →
      Profile.PhysicalRuns L ((broad.steps 0 broadWord).map Profile.Step.toReal) L d →
      |d-Search.physicalTarget broad L| ≤ ((132052573233/56342080:ℚ):ℝ)) ∧
    ∃ L d : ℝ, (broad.lengthLo:ℝ) ≤ L ∧ L ≤ (broad.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((broad.steps 0 broadWord).map Profile.Step.toReal) L d ∧
      |d-Search.physicalTarget broad L| = ((1753551/7042760:ℚ):ℝ) := by
  have h := total_spec broad_valid broad_reached
  rw [broad_enclosure] at h
  exact h

end WidthOptimizerControls

#print axioms WidthOptimizerControls.positive
#print axioms WidthOptimizerControls.broad_valid
#print axioms WidthOptimizerControls.broad_reached
#print axioms WidthOptimizerControls.broad_enclosure
#print axioms WidthOptimizerControls.broad_physical_enclosure
