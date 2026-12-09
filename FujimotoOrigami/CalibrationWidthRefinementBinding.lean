module

public import FujimotoOrigami.CalibrationWidthIntervalCatalogue

/-! The checked exact catalogue remains valid at refinement depth zero.
A tolerance-only rebind preserves every interval coverage obligation, but
does not transfer the acceptance decision without the new threshold check. -/
@[expose] public section
namespace Fujimoto.Calibration.WidthSearch

set_option maxHeartbeats 2000000

theorem fractionBounds_lower (s : Settings) (x : State) (t : ℚ) :
    (fractionBounds s x t).lower = (fractionCell s x t).lower := by
  by_cases h : sharpCheck s x t (fractionCell s x t).lower = true <;> simp [fractionBounds,h]

theorem sampledLower_zero (s : Settings) (x : State) :
    sampledLower s x 0 = objectiveLower s x := by
  cases hk : s.kind <;>
    simp [sampledLower,stateMesh,objectiveLower,residualBounds,totalBounds,hk,
      fractionBounds_lower,fractionCell]

theorem refinedLower_zero (s : Settings) (x : State) :
    refinedLower s x 0 = objectiveLower s x := by
  cases hk : s.kind <;> simp [refinedLower,refinedFraction,refinedTotal,objectiveLower,residualBounds,totalBounds,hk]

theorem refinedUpper_zero (s : Settings) (x : State) :
    refinedUpper s x 0 = objective s x := by
  cases hk : s.kind <;> simp [refinedUpper,refinedFraction,refinedTotal,objective,residualBounds,totalBounds,hk]

theorem subdivideSign_tolerance (s : Settings) (tol : ℚ) (x : State) (t m : ℚ)
    (n : ℕ) (l u : ℚ) :
    subdivideSign (s.withTolerance tol) x t m n l u = subdivideSign s x t m n l u := by
  induction n generalizing l u with
  | zero => rfl
  | succ n ih => simp only [subdivideSign,ih]; rfl

theorem refineStep_tolerance (s : Settings) (tol : ℚ) (x : State) (t : ℚ)
    (n : ℕ) (p : Width.Bounds ℚ) :
    refineStep (s.withTolerance tol) x t n p = refineStep s x t n p := by
  simp only [refineStep,subdivideSign_tolerance]
  rfl

theorem refinedFraction_tolerance (s : Settings) (tol : ℚ) (x : State) (t : ℚ) (n : ℕ) :
    refinedFraction (s.withTolerance tol) x t n = refinedFraction s x t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [refinedFraction,ih,refineStep_tolerance]

theorem refinedTotal_tolerance (s : Settings) (tol : ℚ) (x : State) (n : ℕ) :
    refinedTotal (s.withTolerance tol) x n = refinedTotal s x n := by
  have e : (s.withTolerance tol).kind = s.kind := rfl
  cases hk : s.kind <;> simp only [refinedTotal,e,hk,refinedFraction_tolerance] <;> rfl

theorem sampledLower_tolerance (s : Settings) (tol : ℚ) (x : State) (n : ℕ) :
    sampledLower (s.withTolerance tol) x n = sampledLower s x n := rfl

theorem refinedLower_tolerance (s : Settings) (tol : ℚ) (x : State) (n : ℕ) :
    refinedLower (s.withTolerance tol) x n = refinedLower s x n := by
  unfold refinedLower
  rw [refinedFraction_tolerance,refinedTotal_tolerance]
  rfl

theorem refinedUpper_tolerance (s : Settings) (tol : ℚ) (x : State) (n : ℕ) :
    refinedUpper (s.withTolerance tol) x n = refinedUpper s x n := by
  unfold refinedUpper
  rw [refinedFraction_tolerance,refinedTotal_tolerance]
  rfl

namespace IntervalCatalogue

theorem row_lift_exact {s : Settings} {b : Book} {f : List Witness} {r : Ticket}
    (h : WidthSearch.rowCheck s b f r = true) : rowCheck s 0 b f r = true := by
  simp only [WidthSearch.rowCheck,Bool.and_eq_true] at h
  have hv : objectiveLower s r.entry.state = r.entry.value ∧ objective s r.entry.state = r.entry.value :=
    of_decide_eq_true h.2
  simp only [rowCheck,Bool.and_eq_true,lowerCheck,sampledLower_zero,decide_eq_true_eq]
  refine ⟨⟨h.1.1,hv.1.symm⟩,?_⟩
  cases hf : f[r.cover]? with
  | none => simp [hf] at h
  | some a => exact by simp only [decide_eq_true_eq]; exact Or.inr (by simpa [hf] using h.1.2)

theorem part_lift_exact {s : Settings} {b p : Book} {f : List Witness}
    (h : WidthSearch.checkPart s b f p = true) : checkPart s 0 b f p = true := by
  induction p with
  | leaf d rows =>
    simp only [WidthSearch.checkPart,checkPart,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨fun a ha => ⟨(h.1 a ha).1,row_lift_exact (h.1 a ha).2⟩,h.2⟩
  | fork l r ihl ihr =>
    simp only [WidthSearch.checkPart,Bool.and_eq_true] at h
    exact check_fork (ihl h.1.1) (ihr h.1.2) h.2

/-- Reuse the literal exact-check certificate, without re-enumeration. -/
theorem certificate_lift_exact {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : WidthSearch.Certificate s b f c) : Certificate s 0 b f where
  config := h.config
  root := h.root
  closed := part_lift_exact h.closed
  frontier := by
    have hf := h.frontier
    simp only [WidthSearch.frontCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hf
    apply List.all_eq_true.mpr
    intro a ha
    have hv := (value_checked (hf.1.1 a ha).2).1
    simp [upperCheck,refinedUpper_zero,(hf.1.1 a ha).1,hv]

theorem exactGate_lift_exact {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : WidthSearch.Certificate s b f c) : exactFrontCheck s 0 f = true := by
  have hf := h.frontier
  simp only [WidthSearch.frontCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hf
  simp only [exactFrontCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,refinedLower_zero]
  exact ⟨fun a ha => (of_decide_eq_true (hf.1.1 a ha).2).1,hf.1.2⟩

theorem interval_row_tolerance (s : Settings) (tol : ℚ) (n : ℕ) (b : Book)
    (f : List Witness) (r : Ticket) :
    rowCheck (s.withTolerance tol) n b f r = rowCheck s n b f r := rfl

theorem interval_part_tolerance (s : Settings) (tol : ℚ) (n : ℕ) (b : Book)
    (f : List Witness) (p : Book) :
    checkPart (s.withTolerance tol) n b f p = checkPart s n b f p := by
  induction p with
  | leaf d rows => simp only [checkPart,interval_row_tolerance]
  | fork l r ihl ihr => simp only [checkPart,ihl,ihr]

theorem interval_upper_tolerance (s : Settings) (tol : ℚ) (n : ℕ) (a : Witness) :
    upperCheck (s.withTolerance tol) n a = upperCheck s n a := by
  simp only [upperCheck,run_tolerance,refinedUpper_tolerance]

theorem interval_exactGate_tolerance (s : Settings) (tol : ℚ) (n : ℕ) (f : List Witness) :
    exactFrontCheck (s.withTolerance tol) n f = exactFrontCheck s n f := by
  simp only [exactFrontCheck,refinedLower_tolerance]

theorem interval_certificate_tolerance {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) (tol : ℚ) (hv : (s.withTolerance tol).Valid) :
    Certificate (s.withTolerance tol) n b f where
  config := hv
  root := h.root
  closed := by rw [interval_part_tolerance]; exact h.closed
  frontier := by simpa only [interval_upper_tolerance] using h.frontier

end IntervalCatalogue
end Fujimoto.Calibration.WidthSearch
end
