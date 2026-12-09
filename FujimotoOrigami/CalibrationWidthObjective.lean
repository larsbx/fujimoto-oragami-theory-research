module

public import FujimotoOrigami.CalibrationWidthState
public import FujimotoOrigami.CalibrationSearchCertificate

/-! Correlated objective enclosure. A polynomial sign check certifies that
the attained maximum of the two endpoint-width errors bounds the whole
band. If this check fails, keep a rigorous enclosure (never assert endpoint
optimality). The finite exact catalogue may only certify Pareto completeness
if every objective is exact. -/
@[expose] public section
namespace Fujimoto.Calibration.WidthSearch
open Width

set_option maxHeartbeats 2000000

def lowPoly (f : RF) (t m : ℚ) : Poly :=
  Poly.add (Poly.add (Poly.shift (Poly.scale m f.den)) (Poly.scale (-t) f.den)) f.num

def highPoly (f : RF) (t m : ℚ) : Poly :=
  Poly.add (Poly.add (Poly.shift (Poly.scale m f.den)) (Poly.scale t f.den)) (Poly.scale (-1) f.num)

def sharpCheck (s : Search.Settings) (x : State) (t m : ℚ) : Bool :=
  Poly.nonnegative (1/s.lengthHi) (1/s.lengthLo) (lowPoly x.low t m) &&
  Poly.nonnegative (1/s.lengthHi) (1/s.lengthLo) (highPoly x.high t m)

def fractionCell (s : Search.Settings) (x : State) (t : ℚ) : Bounds ℚ :=
  cellBounds s.lengthLo s.lengthHi (x.boxAt s.lengthLo) (x.boxAt s.lengthHi) t

def fractionBounds (s : Search.Settings) (x : State) (t : ℚ) : Bounds ℚ :=
  let z := fractionCell s x t
  if sharpCheck s x t z.lower then ⟨z.lower,z.lower⟩
  else ⟨z.lower,min z.upper (Profile.fractionBound s.lengthHi x.base.box t)⟩

def distanceValue (s : Search.Settings) (x : State) : ℚ :=
  distanceWorst s.lengthLo s.lengthHi (x.boxAt s.lengthLo) (x.boxAt s.lengthHi)
    (s.target*s.nominalLength)

def totalBounds (s : Search.Settings) (x : State) : Bounds ℚ :=
  match s.kind with
  | .actualFraction => fractionBounds s x s.target
  | .nominalDistance => ⟨distanceValue s x,distanceValue s x⟩

def residualBounds (s : Search.Settings) (x : State) : Bounds ℚ :=
  fractionBounds s x x.base.ideal

def objective (s : Search.Settings) (x : State) : Search.Objective :=
  ⟨x.base.paper,x.base.paid,Search.targetBound s ⟨x.base.ideal,x.base.ideal⟩,
    (residualBounds s x).upper,(totalBounds s x).upper⟩

def objectiveLower (s : Search.Settings) (x : State) : Search.Objective :=
  ⟨x.base.paper,x.base.paid,Search.targetBound s ⟨x.base.ideal,x.base.ideal⟩,
    (residualBounds s x).lower,(totalBounds s x).lower⟩

def Exact (s : Search.Settings) (x : State) : Prop := objectiveLower s x = objective s x
instance (s : Search.Settings) (x : State) : Decidable (Exact s x) := by unfold Exact; infer_instance

/-- The sign inequalities are checked only on positive-denominator, legal
states. Inverse-width endpoints are reversed. No numerical roots or
floating-point comparisons are involved. -/
theorem sharp_sound {s : Search.Settings} {x : State} {t m : ℚ}
    (hc : sharpCheck s x t m = true) {L : ℝ}
    (hl : 0 < s.lengthLo) (hL : (s.lengthLo:ℝ) ≤ L) (hu : L ≤ (s.lengthHi:ℝ))
    (hp : x.Positive L) :
    L*(t:ℝ)-L*(x.boxAt L).lo ≤ (m:ℝ) ∧
      L*(x.boxAt L).hi-L*(t:ℝ) ≤ (m:ℝ) := by
  have hl' : (0:ℝ) < (s.lengthLo:ℝ) := by exact_mod_cast hl
  have hpos : 0 < L := hl'.trans_le hL
  have hu' : 0 < (s.lengthHi:ℝ) := hpos.trans_le hu
  have hqa : ((1/s.lengthHi:ℚ):ℝ) ≤ 1/L := by
    push_cast
    exact one_div_le_one_div_of_le hpos hu
  have hqb : 1/L ≤ ((1/s.lengthLo:ℚ):ℝ) := by
    push_cast
    exact one_div_le_one_div_of_le hl' hL
  simp only [sharpCheck,Bool.and_eq_true] at hc
  obtain ⟨ha,hb⟩ := hc
  have hlow := Poly.nonnegative_sound ha hqa hqb
  have hhigh := Poly.nonnegative_sound hb hqa hqb
  simp only [lowPoly,highPoly,Poly.eval_add,Poly.eval_shift,Poly.eval_scale,Rat.cast_neg,
    Rat.cast_one,neg_one_mul] at hlow hhigh
  let q : ℝ := 1/L
  let dl := Poly.eval q x.low.den
  let pl := Poly.eval q x.low.num
  let dh := Poly.eval q x.high.den
  let ph := Poly.eval q x.high.num
  have hdlo : 0 < dl := hp.1
  have hdhi : 0 < dh := hp.2
  have hq : q*L=1 := by dsimp [q]; field_simp [hpos.ne']
  change 0 ≤ q*((m:ℝ)*dl) + -(t:ℝ)*dl + pl at hlow
  change 0 ≤ q*((m:ℝ)*dh) + (t:ℝ)*dh - ph at hhigh
  have h1 : (t:ℝ) - (m:ℝ)*q ≤ pl/dl := by
    apply (le_div_iff₀ hdlo).mpr
    nlinarith [hlow]
  have h2 : ph/dh ≤ (t:ℝ)+(m:ℝ)*q := by
    apply (div_le_iff₀ hdhi).mpr
    nlinarith [hhigh]
  have hm1 := mul_le_mul_of_nonneg_left h1 hpos.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hpos.le
  have eq : L*((m:ℝ)*q) = (m:ℝ) := by rw [mul_left_comm, mul_comm L q,hq,mul_one]
  change L*(t:ℝ)-L*(pl/dl) ≤ (m:ℝ) ∧ L*(ph/dh)-L*(t:ℝ) ≤ (m:ℝ)
  rw [mul_sub,eq] at hm1
  rw [mul_add,eq] at hm2
  exact ⟨by linarith,by linarith⟩

/-- Each enclosure gives a universal upper bound and an actually attained
lower bound for the fractional target at a single fixed width. -/
theorem fraction_spec {s : Search.Settings} {x : State} {w : List Op} {t : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∀ L d : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d →
      |d-L*(t:ℝ)| ≤ ((fractionBounds s x t).upper:ℝ)) ∧
    ∃ L d : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d ∧
      |d-L*(t:ℝ)| = ((fractionBounds s x t).lower:ℝ) := by
  have hl := hs.2.2.1
  have hu := hs.2.2.2.1.trans hs.2.2.2.2.1
  have ha := (reached_at_rat hs hw (L := s.lengthLo) le_rfl).2
  have hb := (reached_at_rat hs hw hu).2
  have hm : mesh (s.steps 0 w) t 0 s.lengthLo s.lengthHi = some (fractionCell s x t) := by
    simp [mesh,ha,hb,fractionCell]
  have hmesh := rational_mesh_spec hl hu ht ht' (steps_valid hs 0 w) 0 hm
  have hbase := run_base s State.initial w
  rw [hw] at hbase
  have hchecked := (Search.run_spec (Search.initial_valid s) hbase.symm).2.2.2.2
  by_cases hc : sharpCheck s x t (fractionCell s x t).lower = true
  · simp only [fractionBounds,hc,ite_true]
    refine ⟨?_,hmesh.2.1⟩
    intro L d hL hU hr
    have h := reached_at_real hs hw hL
    have hpos : 0 < L := (show (0:ℝ) < (s.lengthLo:ℝ) by exact_mod_cast hl).trans_le hL
    have hd := fixed_bounds hpos h.2 hr
    have hh := sharp_sound hc hl hL hU h.1
    exact abs_le.mpr ⟨by linarith [hd.1,hh.1],by linarith [hd.2,hh.2]⟩
  · simp only [fractionBounds,hc,Bool.false_eq_true,ite_false]
    refine ⟨?_,hmesh.2.1⟩
    intro L d hL hU hr
    have hf := hmesh.1 L d hL hU hr
    have ho := Profile.rational_physical_fraction (t := t)
      (tol := Profile.fractionBound s.lengthHi x.base.box t) hchecked hl le_rfl hL hU
      (Search.steps_nonnegative hs 0 w) hr
    simpa only [Rat.cast_min] using le_min hf ho

theorem distance_spec {s : Search.Settings} {x : State} {w : List Op}
    (hs : s.Valid) (hw : run s State.initial w = some x) :
    (∀ L d : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d →
      |d-((s.target*s.nominalLength:ℚ):ℝ)| ≤ (distanceValue s x:ℝ)) ∧
    ∃ L d : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d ∧
      |d-((s.target*s.nominalLength:ℚ):ℝ)| = (distanceValue s x:ℝ) := by
  have hu := hs.2.2.2.1.trans hs.2.2.2.2.1
  exact rational_distance_exact hs.2.2.1 hu (steps_valid hs 0 w)
    (reached_at_rat hs hw (L := s.lengthLo) le_rfl).2 (reached_at_rat hs hw hu).2

theorem residual_spec {s : Search.Settings} {x : State} {w : List Op}
    (hs : s.Valid) (hw : run s State.initial w = some x) :
    (∀ L d : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d →
      |d-L*(x.base.ideal:ℝ)| ≤ ((residualBounds s x).upper:ℝ)) ∧
    ∃ L d : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d ∧
      |d-L*(x.base.ideal:ℝ)| = ((residualBounds s x).lower:ℝ) := by
  have hv := run_valid (Search.initial_valid s) hw
  exact fraction_spec hs hw (hv.1.1.trans hv.2.1.1) (hv.2.1.2.trans hv.1.2.2)

theorem total_spec {s : Search.Settings} {x : State} {w : List Op}
    (hs : s.Valid) (hw : run s State.initial w = some x) :
    (∀ L d : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d →
      |d-Search.physicalTarget s L| ≤ ((totalBounds s x).upper:ℝ)) ∧
    ∃ L d : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d ∧
      |d-Search.physicalTarget s L| = ((totalBounds s x).lower:ℝ) := by
  cases hk : s.kind with
  | actualFraction =>
    simpa [totalBounds,Search.physicalTarget,hk] using fraction_spec hs hw hs.1 hs.2.1
  | nominalDistance =>
    simpa [totalBounds,Search.physicalTarget,hk] using distance_spec hs hw

def Robust (s : Search.Settings) (w : List Op) : Prop :=
  ∀ L d : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
    Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d →
    |d-Search.physicalTarget s L| ≤ (s.tolerance:ℝ)

/-- Acceptance/refusal are separated even when the sign proof does not
close. If neither applies the query is unresolved, not rejected. -/
theorem upper_accepts {s : Search.Settings} {x : State} {w : List Op}
    (hs : s.Valid) (hw : run s State.initial w = some x)
    (h : (objective s x).total ≤ s.tolerance) : Robust s w := by
  intro L d hL hU hr
  exact ((total_spec hs hw).1 L d hL hU hr).trans (by exact_mod_cast h)

theorem lower_refuses {s : Search.Settings} {x : State} {w : List Op}
    (hs : s.Valid) (hw : run s State.initial w = some x)
    (h : s.tolerance < (objectiveLower s x).total) : ¬ Robust s w := by
  intro hr
  obtain ⟨L,d,hL,hU,hp,he⟩ := (total_spec hs hw).2
  have hh := hr L d hL hU hp
  rw [he] at hh
  exact (not_le_of_gt h) (by exact_mod_cast hh)

theorem exact_acceptance {s : Search.Settings} {x : State} {w : List Op}
    (hs : s.Valid) (hw : run s State.initial w = some x) (he : Exact s x) :
    Robust s w ↔ (objective s x).total ≤ s.tolerance := by
  constructor
  · intro h
    by_contra hn
    have h' : s.tolerance < (objectiveLower s x).total := by
      rw [he]
      exact lt_of_not_ge hn
    exact lower_refuses hs hw h' h
  · exact upper_accepts hs hw

/-- Exact residual and total components are simultaneously sound and
attained, possibly at different widths/trajectories, not added together. -/
theorem exact_attainment {s : Search.Settings} {x : State} {w : List Op}
    (hs : s.Valid) (hw : run s State.initial w = some x) (he : Exact s x) :
    (∃ L d : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d ∧
      |d-L*(x.base.ideal:ℝ)| = ((objective s x).residual:ℝ)) ∧
    (∃ L d : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d ∧
      |d-Search.physicalTarget s L| = ((objective s x).total:ℝ)) := by
  have hr := congrArg Search.Objective.residual he
  have ht := congrArg Search.Objective.total he
  change (residualBounds s x).lower = (residualBounds s x).upper at hr
  change (totalBounds s x).lower = (totalBounds s x).upper at ht
  constructor
  · simpa only [objective,← hr] using (residual_spec hs hw).2
  · simpa only [objective,← ht] using (total_spec hs hw).2

end Fujimoto.Calibration.WidthSearch
end
