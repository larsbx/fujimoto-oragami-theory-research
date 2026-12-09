module

public import FujimotoOrigami.CalibrationWidthTolerance

/-! Comparison with the unchanged #14 conservative selector, and bounded
symbolic representation size. The objective changes, not the source grammar,
legality, ideal coordinate, residual hypotheses or either modeled charge. -/
@[expose] public section
namespace Fujimoto.Calibration.WidthSearch

set_option maxHeartbeats 2000000

theorem low_box_agrees {s : Settings} {w : List Op} {x : State}
    (hs : s.Valid) (hw : run s State.initial w = some x) :
    x.boxAt s.lengthLo = x.base.box := by
  have a := (reached_at_rat hs hw (L := s.lengthLo) le_rfl).2
  have b := (source_spec hw).2.2.2.2
  exact Option.some.inj (a.symm.trans b)

theorem fraction_no_worse {s : Settings} {w : List Op} {x : State} {t : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (fractionBounds s x t).upper ≤ Profile.fractionBound s.lengthHi x.base.box t := by
  obtain ⟨L,d,hL,hU,hr,he⟩ := (fraction_spec hs hw ht ht1).2
  have h := Profile.rational_physical_fraction (t := t)
    (tol := Profile.fractionBound s.lengthHi x.base.box t) (source_spec hw).2.2.2.2
    hs.2.2.1 le_rfl hL hU (Search.steps_nonnegative hs 0 w) hr
  rw [he] at h
  have hl : (fractionBounds s x t).lower ≤ Profile.fractionBound s.lengthHi x.base.box t :=
    by exact_mod_cast h
  by_cases hc : sharpCheck s x t (fractionCell s x t).lower = true
  · simpa only [fractionBounds,hc,ite_true] using hl
  · simp only [fractionBounds,hc,Bool.false_eq_true,ite_false]
    exact min_le_right _ _

theorem distance_no_worse {s : Settings} {w : List Op} {x : State}
    (hs : s.Valid) (hw : run s State.initial w = some x) :
    distanceValue s x ≤ (Profile.distanceBox s.lengthLo s.lengthHi x.base.box).worst
      (s.target*s.nominalLength) := by
  have hu := hs.2.2.2.1.trans hs.2.2.2.2.1
  have h := Width.distance_sharper hs.2.2.1 hu (s.steps 0 w) (steps_valid hs 0 w)
    (reached_at_rat hs hw (L := s.lengthLo) le_rfl).2 (reached_at_rat hs hw hu).2
    (s.target*s.nominalLength)
  rw [low_box_agrees hs hw] at h
  simpa [distanceValue,low_box_agrees hs hw] using h

/-- Each upper objective vector weakly improves the conservative vector for
the very same program, even when fractional maximization is unresolved. -/
theorem objective_no_worse {s : Settings} {w : List Op} {x : State}
    (hs : s.Valid) (hw : run s State.initial w = some x) :
    (objective s x).Weak (Search.objective s x.base) := by
  have hv := (source_spec hw).1
  refine ⟨le_rfl,le_rfl,le_rfl,?_,?_⟩
  · exact fraction_no_worse hs hw (hv.1.1.trans hv.2.1.1) (hv.2.1.2.trans hv.1.2.2)
  · cases hk : s.kind with
    | actualFraction =>
      simpa [objective,Search.objective,Search.targetBound,totalBounds,hk] using
        fraction_no_worse hs hw hs.1 hs.2.1
    | nominalDistance =>
      simpa [objective,Search.objective,Search.targetBound,totalBounds,hk] using distance_no_worse hs hw

theorem value_length (f : RF) (op : Op) (e : ℚ) :
    (RF.advance f op e).length = f.length + op.charge 1 1 := by
  have h (g : RF) (c : ℚ) : (RF.inject e c g).length = g.length+1 := by
    induction g generalizing c with
    | nil => rfl
    | cons a g ih =>
      rcases a with ⟨p,d⟩
      simp [RF.inject,ih,Nat.add_assoc]
  cases op <;> simp [RF.advance,RF.linear,h,Op.charge]

theorem coefficient_lengths {s : Settings} {x y : State} {w : List Op}
    (hl : x.low.length = x.base.paid+1)
    (hh : x.high.length = x.base.paid+1) (hw : run s x w = some y) :
    y.low.length = y.base.paid+1 ∧ y.high.length = y.base.paid+1 := by
  induction w generalizing x with
  | nil =>
    obtain rfl := Option.some.inj hw
    exact ⟨hl,hh⟩
  | cons op w ih =>
    cases hz : advance s x op with
    | none => simp [run,hz] at hw
    | some z =>
      obtain ⟨hb,he⟩ := advance_spec hz
      have hn : z.base.paid = x.base.paid + op.charge 1 1 :=
        congrArg Search.State.paid (Search.advance_spec hb).2.2.2
      have ha : z.low.length = z.base.paid+1 := by
        rw [hn,he]
        cases op <;> simp [State.raw,value_length,hl,hh,Op.charge,Nat.add_assoc]
      have hb' : z.high.length = z.base.paid+1 := by
        rw [hn,he]
        cases op <;> simp [State.raw,value_length,hl,hh,Op.charge,Nat.add_assoc]
      exact ih ha hb' (by simpa [run,hz] using hw)

theorem reached_coefficient_lengths {s : Settings} {x : State} {w : List Op}
    (h : run s State.initial w = some x) :
    x.low.length = x.base.paid+1 ∧ x.high.length = x.base.paid+1 ∧
      x.low.length ≤ s.countBudget+1 ∧ x.high.length ≤ s.countBudget+1 := by
  obtain ⟨a,b⟩ := coefficient_lengths (x := State.initial) rfl rfl h
  have hcount := (source_spec h).1.2.2.1
  exact ⟨a,b,by omega,by omega⟩

/-- The unchanged bias component is the exact worst ideal physical error.
It is not the residual error, and its maximizer need not maximize the latter. -/
theorem ideal_bias_exact (s : Settings) (hs : s.Valid) (v : ℚ)
    (hv : 0 ≤ v) :
    (∀ L : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
      |L*(v:ℝ)-Search.physicalTarget s L| ≤
        (Search.targetBound s ⟨v,v⟩:ℝ)) ∧
    ∃ L : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
      |L*(v:ℝ)-Search.physicalTarget s L| = (Search.targetBound s ⟨v,v⟩:ℝ) := by
  have hl : (0:ℝ) < (s.lengthLo:ℝ) := by exact_mod_cast hs.2.2.1
  have huq := hs.2.2.2.1.trans hs.2.2.2.2.1
  have hu : (s.lengthLo:ℝ) ≤ (s.lengthHi:ℝ) := by exact_mod_cast huq
  have hv' : (0:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  cases hk : s.kind with
  | actualFraction =>
    have e : (Search.targetBound s ⟨v,v⟩:ℝ) =
        (s.lengthHi:ℝ)*|(v:ℝ)-(s.target:ℝ)| := by
      simp only [Search.targetBound,hk,Profile.fractionBound,Interval.worst,Rat.cast_mul,
        Rat.cast_max,Rat.cast_sub]
      congr 1
      rw [abs_eq_max_neg]
      rw [neg_sub,max_comm]
    rw [e]
    have h (L : ℝ) (hL : (s.lengthLo:ℝ) ≤ L) :
        |L*(v:ℝ)-Search.physicalTarget s L| = L*|(v:ℝ)-(s.target:ℝ)| := by
      simp only [Search.physicalTarget,hk,← mul_sub,abs_mul,abs_of_pos (hl.trans_le hL)]
    exact ⟨fun L hL hU => by rw [h L hL]; exact mul_le_mul_of_nonneg_right hU (abs_nonneg _),
      ⟨s.lengthHi,hu,le_rfl,h _ hu⟩⟩
  | nominalDistance =>
    let D : ℝ := ((s.target*s.nominalLength:ℚ):ℝ)
    have e : (Search.targetBound s ⟨v,v⟩:ℝ) =
        max (D-(s.lengthLo:ℝ)*(v:ℝ)) ((s.lengthHi:ℝ)*(v:ℝ)-D) := by
      simp [Search.targetBound,hk,Profile.distanceBox,Interval.worst,D,Rat.cast_max]
    simp only [Search.physicalTarget,hk,e,← show D = ((s.target*s.nominalLength:ℚ):ℝ) from rfl]
    have ho := mul_le_mul_of_nonneg_right hu hv'
    constructor
    · intro L hL hU
      have h₁ := mul_le_mul_of_nonneg_right hL hv'
      have h₂ := mul_le_mul_of_nonneg_right hU hv'
      have hm₁ := le_max_left (D-(s.lengthLo:ℝ)*(v:ℝ)) ((s.lengthHi:ℝ)*(v:ℝ)-D)
      have hm₂ := le_max_right (D-(s.lengthLo:ℝ)*(v:ℝ)) ((s.lengthHi:ℝ)*(v:ℝ)-D)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rcases le_total (D-(s.lengthLo:ℝ)*(v:ℝ)) ((s.lengthHi:ℝ)*(v:ℝ)-D) with h | h
      · refine ⟨s.lengthHi,hu,le_rfl,?_⟩
        rw [max_eq_right h,abs_of_nonneg]
        linarith
      · refine ⟨s.lengthLo,le_rfl,hu,?_⟩
        rw [max_eq_left h,abs_of_nonpos]
        · ring
        · linarith

end Fujimoto.Calibration.WidthSearch
end
