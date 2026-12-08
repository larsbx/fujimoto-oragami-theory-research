import FujimotoOrigami.CalibrationSearchCertificate

open Fujimoto.Calibration
open Fujimoto.Calibration.Search

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

namespace CalibrationSearchControls

def cfg : Settings :=
  { target := 1/2, kind := .actualFraction, nominalLength := 1, lengthLo := 1,
    lengthHi := 1, tolerance := 0, halfProfile := [0], divisionProfile := [0],
    countBudget := 1, paperBudget := 1, divisionCost := 1, halfCost := 1 }

def atZero : Witness := ⟨⟨0,⟨0,0⟩,0,0⟩,[.flip]⟩
def atOne : Witness := ⟨State.initial,[]⟩
def paidZero : Witness := ⟨⟨0,⟨0,0⟩,1,1⟩,[.flip,.half]⟩
def paidHalf : Witness := ⟨⟨1/2,⟨1/2,1/2⟩,1,1⟩,[.far]⟩
def paidOne : Witness := ⟨⟨1,⟨1,1⟩,1,1⟩,[.flip,.far]⟩

def a0 : Pointer := ⟨[false],0⟩
def a1 : Pointer := ⟨[false],1⟩
def b0 : Pointer := ⟨[true],0⟩
def b1 : Pointer := ⟨[true],1⟩
def b2 : Pointer := ⟨[true],2⟩

def r0 : Ticket := ⟨atZero, some (a1,.flip), some b0, some b0, some b2, some a1, 0⟩
def r1 : Ticket := ⟨atOne, none, some b1, some b1, some b1, some a0, 0⟩
def t0 : Ticket := ⟨paidZero, some (a0,.half), none, none, none, some b2, 0⟩
def t1 : Ticket := ⟨paidHalf, some (a1,.far), none, none, none, some b1, 1⟩
def t2 : Ticket := ⟨paidOne, some (a0,.far), none, none, none, some b0, 0⟩
def book : Book := .fork (.leaf 0 [r0,r1]) (.leaf 1 [t0,t1,t2])
def front : List Witness := [atOne,paidHalf]

theorem positive : Certificate cfg book front (some paidHalf) where
  config := by decide +kernel
  root := ⟨a1,by decide +kernel⟩
  closed := by decide +kernel
  frontier := by decide +kernel
  selection := by decide +kernel

example : book.countAt 0 = 2 ∧ book.countAt 1 = 3 := by decide +kernel
example : ∀ x, InLayer book 0 x ↔ x = State.initial ∨ x = State.initial.mirror :=
  layer_zero positive

-- A reachable, equally short alternative is not the canonical witness.
-- All costs are equal and the literal operation strings order far before half.
def wrongTie : Ticket := { t1 with entry := { paidHalf with word := [.half] }, parent := some (a1,.half) }
def tieBook : Book := .fork (.leaf 0 [r0,r1]) (.leaf 1 [t0,wrongTie,t2])
example : run cfg State.initial [.half] = some paidHalf.state := by decide +kernel
example : provenanceCheck cfg tieBook wrongTie = true := by decide +kernel
example : edgeCheck cfg tieBook r1 .far = false := by decide +kernel
example : checkPart cfg tieBook front tieBook = false := by decide +kernel

-- Missing paid edge, fabricated paid edge beyond cap, bad parent, wrong depth.
example : edgeCheck cfg book { r1 with far := none } .far = false := by decide +kernel
example : edgeCheck cfg book { t1 with half := some b1 } .half = false := by decide +kernel
example : provenanceCheck cfg book { t1 with parent := some (b1,.flip) } = false := by decide +kernel
example : checkPart cfg book front (.leaf 0 [t0,t1,t2]) = false := by decide +kernel

-- Omit the paid-half state outright. Even valid remaining words do not give closure.
def omitted : Book := .fork (.leaf 0 [r0,r1]) (.leaf 1 [t0,t2])
example : checkPart cfg omitted front omitted = false := by decide +kernel

-- Exact duplicate across a seam: the local states, provenance and pointers are
-- otherwise valid; duplicate state keys cannot inflate the reported count.
def duplicate : Book := .fork book (.leaf 1 [t2])
example : boundaryCheck book (.leaf 1 [t2]) = false := by decide +kernel

-- A sound, antichain singleton is not a complete frontier.
example : frontCheck cfg [atOne] = true := by decide +kernel
example : ¬ Covers cfg atOne paidHalf := by decide +kernel
example : rowCheck cfg book [atOne] { t1 with cover := 0 } = false := by decide +kernel
example : frontCheck cfg [atOne,atZero] = false := by decide +kernel
example : selectionCheck cfg front none = false := by decide +kernel
example : selectionCheck cfg front (some atOne) = false := by decide +kernel

-- The actual half/whole-division residual profiles are part of the question.
example : checkPart { cfg with halfProfile := [1/100] } book front book = false := by decide +kernel

-- Zero budget still requires both read ends and exact flip involution.
def zero : Settings := { cfg with
  countBudget := 0, paperBudget := 0, halfProfile := [],
  divisionProfile := [], target := 1 }
def z0 : Ticket := ⟨atZero,some (⟨[],1⟩,.flip),none,none,none,some ⟨[],1⟩,0⟩
def z1 : Ticket := ⟨atOne,none,none,none,none,some ⟨[],0⟩,0⟩
def zBook : Book := .leaf 0 [z0,z1]
example : checkPart zero zBook [atOne] zBook = true := by decide +kernel
example : checkPart zero (.leaf 0 [z1]) [atOne] (.leaf 0 [z1]) = false := by decide +kernel
example : run zero State.initial [.flip,.flip,.flip] = some atZero.state := by decide +kernel
def longFlip : Ticket := { z0 with entry := { atZero with word := [.flip,.flip,.flip] } }
example : edgeCheck zero (.leaf 0 [longFlip,z1]) z1 .flip = false := by decide +kernel
example : run zero State.initial [.flip,.flip] = some State.initial := by decide +kernel

-- A nonuniform same-nominal collision has distinct interval endpoints.
def nonuniform : Settings := { target := (4 / 5 : ℚ), kind := .actualFraction, nominalLength := (150 / 1 : ℚ), lengthLo := (149 / 1 : ℚ), lengthHi := (151 / 1 : ℚ), tolerance := (1 / 4 : ℚ), halfProfile := [(1 / 10 : ℚ), (1 / 10 : ℚ), (3 / 25 : ℚ), (3 / 50 : ℚ)], divisionProfile := [(3 / 10 : ℚ), (3 / 10 : ℚ), (3 / 10 : ℚ), (9 / 25 : ℚ)], countBudget := 4, paperBudget := 9, divisionCost := 3, halfCost := 1 }
def collisionA : Witness := ⟨⟨(1 / 6 : ℚ), ⟨(2008465202 / 12367361325 : ℚ), (531671402 / 3110572425 : ℚ)⟩, 4, 8⟩, [Op.half, Op.half, Op.near, Op.near]⟩
def collisionB : Witness := ⟨⟨(1 / 6 : ℚ), ⟨(5506609 / 33346200 : ℚ), (2796887 / 16628400 : ℚ)⟩, 4, 8⟩, [Op.far, Op.far, Op.half, Op.half]⟩
def collisionPrefix : Witness := ⟨⟨(1 / 5 : ℚ), ⟨(547207 / 2772890 : ℚ), (140713 / 694340 : ℚ)⟩, 3, 5⟩, [Op.half, Op.half, Op.near]⟩

example : run nonuniform State.initial collisionA.word = some collisionA.state := by decide +kernel
example : run nonuniform State.initial collisionB.word = some collisionB.state := by decide +kernel
example : collisionA.state.ideal = collisionB.state.ideal ∧
    collisionA.state.paid = collisionB.state.paid ∧ collisionA.state.paper = collisionB.state.paper ∧
    collisionA.state ≠ collisionB.state := by decide +kernel
def wrongInterval : Ticket := ⟨collisionB,none,none,none,none,none,0⟩
def collisionSource : Ticket := ⟨collisionPrefix,none,none,some ⟨[],0⟩,none,none,0⟩
example : advance nonuniform collisionPrefix.state .near = some collisionA.state := by decide +kernel
example : edgeCheck nonuniform (.leaf 4 [wrongInterval]) collisionSource .near = false := by decide +kernel

end CalibrationSearchControls
