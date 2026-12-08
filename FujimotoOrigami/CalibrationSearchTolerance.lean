module

public import FujimotoOrigami.CalibrationSearchCertificate

/-! Reuse one exact catalogue for a different tolerance, and only a different
tolerance. Neither the state transitions nor the objective vectors depend on
the acceptance threshold. Selection itself must be checked again. -/
@[expose] public section
namespace Fujimoto.Calibration.Search

def Settings.withTolerance (s : Settings) (t : ℚ) : Settings := { s with tolerance := t }

theorem advance_tolerance (s : Settings) (t : ℚ) (x : State) (op : Op) :
    advance (s.withTolerance t) x op = advance s x op := rfl

theorem run_tolerance (s : Settings) (t : ℚ) (x : State) (w : List Op) :
    run (s.withTolerance t) x w = run s x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [run, advance_tolerance]
    cases advance s x a <;> simp [ih]

theorem rowCheck_tolerance (s : Settings) (t : ℚ) (b : Book) (f : List Witness) (r : Ticket) :
    rowCheck (s.withTolerance t) b f r = rowCheck s b f r := rfl

theorem checkPart_tolerance (s : Settings) (t : ℚ) (b : Book) (f : List Witness) (part : Book) :
    checkPart (s.withTolerance t) b f part = checkPart s b f part := by
  induction part with
  | leaf d rows => simp only [checkPart, rowCheck_tolerance]
  | fork l r ih₁ ih₂ => simp only [checkPart, ih₁, ih₂]

theorem frontCheck_tolerance (s : Settings) (t : ℚ) (f : List Witness) :
    frontCheck (s.withTolerance t) f = frontCheck s f := by
  unfold frontCheck
  simp only [run_tolerance]
  rfl

theorem certificate_tolerance {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (t : ℚ) (new : Option Witness)
    (hv : (s.withTolerance t).Valid)
    (hs : selectionCheck (s.withTolerance t) f new = true) :
    Certificate (s.withTolerance t) b f new where
  config := hv
  root := h.root
  closed := by rw [checkPart_tolerance]; exact h.closed
  frontier := by rw [frontCheck_tolerance]; exact h.frontier
  selection := hs

end Fujimoto.Calibration.Search
end
