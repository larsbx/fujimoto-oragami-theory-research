import FujimotoOrigami.CalibrationWidthRefinementBinding

open Fujimoto.Calibration
open Fujimoto.Calibration.WidthSearch

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

namespace WidthRefinementControls

-- Reuse an exact certificate rather than requiring a second enumeration.
def zero : Settings := {
  target := 1, kind := .actualFraction, nominalLength := 1, lengthLo := 1,
  lengthHi := 2, tolerance := 0, halfProfile := [], divisionProfile := [],
  countBudget := 0, paperBudget := 0, divisionCost := 1, halfCost := 1 }
def root : Witness := ⟨State.initial,[],⟨0,0,0,0,0⟩⟩
def other : Witness := ⟨State.initial.mirror,[.flip],⟨0,0,2,0,2⟩⟩
def ptr0 : Pointer := ⟨[],0⟩
def ptr1 : Pointer := ⟨[],1⟩
def r0 : Ticket := ⟨other,some (ptr1,.flip),none,none,none,some ptr1,0⟩
def r1 : Ticket := ⟨root,none,none,none,none,some ptr0,0⟩
def book : Book := .leaf 0 [r0,r1]

theorem old_cert : Certificate zero book [root] (some root) where
  config := by decide +kernel
  root := ⟨ptr1,by decide +kernel⟩
  closed := by decide +kernel
  frontier := by decide +kernel
  selection := by decide +kernel

theorem lifted : IntervalCatalogue.Certificate zero 0 book [root] :=
  IntervalCatalogue.certificate_lift_exact old_cert

theorem lifted_gate : IntervalCatalogue.exactFrontCheck zero 0 [root] = true :=
  IntervalCatalogue.exactGate_lift_exact old_cert

theorem lifted_robust : Robust zero root.word :=
  IntervalCatalogue.retained_robust lifted (by decide +kernel) (by decide +kernel)

-- Omission/invalid links, unproved upper/lower, noncanonical word, empty or
-- wrong cover, and boundary seam rejection.
example : IntervalCatalogue.checkPart zero 0 (.leaf 0 [r1]) [root] (.leaf 0 [r1]) = false :=
  by decide +kernel
example : IntervalCatalogue.rowCheck zero 0 book [root] { r1 with flip := some ptr1 } = false :=
  by decide +kernel
example : IntervalCatalogue.rowCheck zero 0 book [root] { r0 with parent := some (ptr0,.flip) } = false :=
  by decide +kernel
example : IntervalCatalogue.rowCheck zero 0 book [root] { r1 with near := some ptr0 } = false :=
  by decide +kernel
example : IntervalCatalogue.rowCheck zero 0 book [] r1 = false := by decide +kernel
example : IntervalCatalogue.rowCheck zero 0 book [other] r1 = false := by decide +kernel
example : IntervalCatalogue.checkPart zero 0 book [root] (.leaf 1 [r0,r1]) = false := by decide +kernel
example : boundaryCheck book (.leaf 0 [r1]) = false := by decide +kernel
example : IntervalCatalogue.lowerCheck zero 0 { other with value := { other.value with total := 0 } } = false :=
  by decide +kernel
example : IntervalCatalogue.upperCheck zero 0 { root with value := { root.value with total := 1 } } = false :=
  by decide +kernel
def longFlip : Ticket := { r0 with entry := { other with word := [.flip,.flip,.flip] } }
example : IntervalCatalogue.rowCheck zero 0 (.leaf 0 [longFlip,r1]) [root] r1 = false := by decide +kernel
example : IntervalCatalogue.exactFrontCheck zero 0 [root,other] = false := by decide +kernel
example : IntervalCatalogue.decisionCheck zero 0 [root] .refused = false := by decide +kernel
example : IntervalCatalogue.decisionCheck zero 0 [root] (.chosen other) = false := by decide +kernel
example : IntervalCatalogue.decisionCheck zero 0 [root] (.chosen root) = true := by decide +kernel

-- Paid-edge omission and substitution of a different correlated continuation.
def small : Settings := { zero with
  target := 1/2, lengthHi := 1, countBudget := 1, paperBudget := 1,
  halfProfile := [0], divisionProfile := [0] }
def hState : State := (run small State.initial [.half]).getD State.initial
def nState : State := (run small State.initial [.near]).getD State.initial
def hTicket : Ticket := ⟨⟨hState,[.half],⟨1,1,0,0,0⟩⟩,none,none,none,none,none,0⟩
def nTicket : Ticket := ⟨⟨nState,[.near],⟨1,1,0,0,0⟩⟩,none,none,none,none,none,0⟩
example : edgeCheck small (.leaf 1 [hTicket]) r1 .half = false := by decide +kernel
example : edgeCheck small (.leaf 1 [nTicket]) { r1 with half := some ptr0 } .half = false :=
  by decide +kernel
example : edgeCheck { small with halfProfile := [1/10] } (.leaf 1 [hTicket])
    { r1 with half := some ptr0 } .half = false := by decide +kernel

-- One exact query, two different threshold decisions, inclusive equality.
def tieCfg : Settings := { zero with target := 1/2 }
def tieRoot : Witness := { root with value := ⟨0,0,1,0,1⟩ }
def tieOther : Witness := { other with value := ⟨0,0,1,0,1⟩ }
def tieBook : Book := .leaf 0 [{ r0 with entry := tieOther },{ r1 with entry := tieRoot }]

theorem tie_cert : IntervalCatalogue.Certificate tieCfg 0 tieBook [tieRoot] where
  config := by decide +kernel
  root := ⟨ptr1,by decide +kernel⟩
  closed := by decide +kernel
  frontier := by decide +kernel

theorem tie_refused {w : List Op} {x : State} (hw : run tieCfg State.initial w = some x) :
    ¬ Robust tieCfg w :=
  IntervalCatalogue.refused_all tie_cert (by decide +kernel) hw

def tieAt : Settings := tieCfg.withTolerance 1

theorem tie_rebound : IntervalCatalogue.Certificate tieAt 0 tieBook [tieRoot] :=
  IntervalCatalogue.interval_certificate_tolerance tie_cert 1 (by decide +kernel)

theorem tie_accepted : Robust tieAt tieRoot.word :=
  IntervalCatalogue.retained_robust tie_rebound (by decide +kernel) (by decide +kernel)

example : IntervalCatalogue.decisionCheck tieAt 0 [tieRoot] .refused = false := by decide +kernel
example : IntervalCatalogue.decisionCheck tieAt 0 [tieRoot] (.chosen tieRoot) = true := by decide +kernel

-- Broad-band reachable witness: a failed one-cell sign is not a refusal.
def broad : Settings := {
  target := 3/8, kind := .actualFraction, nominalLength := 20,
  lengthLo := 1, lengthHi := 10000, tolerance := 1/4,
  halfProfile := [1/20,3/50,2/25,11/100], divisionProfile := [1/5,19/100,6/25,1/10],
  countBudget := 4, paperBudget := 10, divisionCost := 3, halfCost := 1 }
def word : List Op := [.half,.far,.far,.near]
def x : State := (run broad State.initial word).getD State.initial
def lower : Witness := ⟨x,word,sampledLower broad x 0⟩
def upper : Witness := ⟨x,word,refinedUpper broad x 0⟩

theorem broad_valid : broad.Valid := by decide +kernel
theorem broad_reached : run broad State.initial word = some x := by decide +kernel

theorem coarse_literal :
    refinedFraction broad x broad.target 0 = ⟨1753551/7042760,132052573233/56342080⟩ :=
  by decide +kernel
example : bandCheck broad x broad.target (1753551/7042760) broad.lengthLo broad.lengthHi = false :=
  by decide +kernel
example : subdivideSign broad x broad.target (1753551/7042760) 1 broad.lengthLo broad.lengthHi = true :=
  by decide +kernel
example : inverseCut (1:ℚ) 10000 = 20000/10001 := by decide +kernel

-- Same-state coverage works even though upper is strictly greater than lower.
-- It cannot be replaced by a false bound comparison or a longer word.
example : ¬ Covers upper lower := by decide +kernel
example : IntervalCatalogue.SafeCover upper lower := by decide +kernel
example : ¬ IntervalCatalogue.SafeCover { upper with word := word ++ [.flip,.flip] } lower :=
  by decide +kernel
example : IntervalCatalogue.exactFrontCheck broad 0 [upper] = false := by decide +kernel
example : IntervalCatalogue.decisionCheck broad 0 [upper] (.chosen upper) = false := by decide +kernel
example : IntervalCatalogue.decisionCheck broad 0 [upper] .refused = false := by decide +kernel
example : IntervalCatalogue.decisionCheck broad 0 [upper] .unresolved = true := by decide +kernel

theorem refined_literal :
    refinedFraction broad x broad.target 1 = ⟨1753551/7042760,1753551/7042760⟩ :=
  by decide +kernel

theorem refined_peak : PhysicalPeak broad word (fun L => L*(broad.target:ℝ))
    ((1753551/7042760:ℚ):ℝ) := by
  have h := refinedFraction_spec broad_valid broad_reached broad_valid.1 broad_valid.2.1 1
  rw [refined_literal] at h
  exact h

theorem coarse_enclosure : FractionEnvelope broad word broad.target
    (⟨1753551/7042760,132052573233/56342080⟩ : Width.Bounds ℚ) := by
  rw [← coarse_literal]
  exact refinedFraction_spec broad_valid broad_reached broad_valid.1 broad_valid.2.1 0

-- Polynomial signs cannot be inferred from endpoints alone.
example : Poly.nonnegativeFast 1 2 [2,-3,1] = false := by decide +kernel
example : Poly.eval (3/2:ℚ) [2,-3,1] = -1/4 := by decide +kernel

end WidthRefinementControls

#print axioms WidthRefinementControls.old_cert
#print axioms WidthRefinementControls.lifted
#print axioms WidthRefinementControls.lifted_gate
#print axioms WidthRefinementControls.lifted_robust
#print axioms WidthRefinementControls.tie_cert
#print axioms WidthRefinementControls.tie_refused
#print axioms WidthRefinementControls.tie_rebound
#print axioms WidthRefinementControls.tie_accepted
#print axioms WidthRefinementControls.broad_valid
#print axioms WidthRefinementControls.broad_reached
#print axioms WidthRefinementControls.coarse_literal
#print axioms WidthRefinementControls.refined_literal
#print axioms WidthRefinementControls.refined_peak
#print axioms WidthRefinementControls.coarse_enclosure
