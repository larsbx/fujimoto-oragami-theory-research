module

public import FujimotoOrigami.CalibrationWidthComparison
public import FujimotoOrigami.CalibrationWidthFastCheck

/-! Monotone, continuation-independent refinement of correlated error
enclosures. A sufficient polynomial sign check is recursively subdivided
in inverse width; a separate dyadic physical-width mesh gives an attained
lower and universal upper with a geometric gap. Every refinement intersects
previous evidence; failure to close a sign proof is never a refusal. -/
@[expose] public section
namespace Fujimoto.Calibration.WidthSearch
open Width

set_option maxHeartbeats 2000000

/-- Arithmetic midpoint in inverse width, expressed in physical width. -/
def inverseCut (l u : ℚ) : ℚ := 2*l*u/(l+u)

theorem inverseCut_bounds {l u : ℚ} (hl : 0 < l) (hu : l ≤ u) :
    l ≤ inverseCut l u ∧ inverseCut l u ≤ u := by
  have hpos : 0 < l+u := by linarith
  unfold inverseCut
  constructor
  · apply (le_div_iff₀ hpos).mpr
    nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hu)]
  · apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg (hl.le.trans hu) (sub_nonneg.mpr hu)]

/-- Only the sign-test endpoints are rebound; the literal program, error
profile, counters and admitted state are never recomputed at another width. -/
def bandCheck (s : Settings) (x : State) (t m l u : ℚ) : Bool :=
  sharpFast { s with lengthLo := l, lengthHi := u } x t m

def subdivideSign (s : Settings) (x : State) (t m : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,u => bandCheck s x t m l u
  | n+1,l,u => bandCheck s x t m l u ||
    (subdivideSign s x t m n l (inverseCut l u) &&
      subdivideSign s x t m n (inverseCut l u) u)

theorem bandCheck_sound {s : Settings} {x : State} {t m l u : ℚ} {L : ℝ}
    (h : bandCheck s x t m l u = true) (hl : 0 < l)
    (hL : (l:ℝ) ≤ L) (hU : L ≤ (u:ℝ)) (hp : x.Positive L) :
    L*(t:ℝ)-L*(x.boxAt L).lo ≤ (m:ℝ) ∧
      L*(x.boxAt L).hi-L*(t:ℝ) ≤ (m:ℝ) := by
  rw [bandCheck,sharpFast_eq] at h
  exact sharp_sound h hl hL hU hp

theorem subdivideSign_sound {s : Settings} {x : State} {t m l u : ℚ}
    {n : ℕ} {L : ℝ} (h : subdivideSign s x t m n l u = true)
    (hl : 0 < l) (hu : l ≤ u) (hL : (l:ℝ) ≤ L) (hU : L ≤ (u:ℝ))
    (hp : x.Positive L) :
    L*(t:ℝ)-L*(x.boxAt L).lo ≤ (m:ℝ) ∧
      L*(x.boxAt L).hi-L*(t:ℝ) ≤ (m:ℝ) := by
  induction n generalizing l u with
  | zero => exact bandCheck_sound h hl hL hU hp
  | succ n ih =>
    simp only [subdivideSign,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨ha,hb⟩
    · exact bandCheck_sound h hl hL hU hp
    · obtain ⟨h₁,h₂⟩ := inverseCut_bounds hl hu
      rcases le_total L (inverseCut l u : ℝ) with hc | hc
      · exact ih ha hl h₁ hL hc
      · exact ih hb (hl.trans_le h₁) h₂ hc hU

theorem subdivideSign_mono (s : Settings) (x : State) (t m : ℚ) (n : ℕ)
    (l u : ℚ) (h : subdivideSign s x t m n l u = true) :
    subdivideSign s x t m (n+1) l u = true := by
  induction n generalizing l u with
  | zero => simp [subdivideSign,show bandCheck s x t m l u = true from h]
  | succ n ih =>
    simp only [subdivideSign,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
    exact h.elim Or.inl (fun h => Or.inr ⟨
      by simpa only [subdivideSign,Bool.or_eq_true,Bool.and_eq_true] using ih l _ h.1,
      by simpa only [subdivideSign,Bool.or_eq_true,Bool.and_eq_true] using ih _ u h.2⟩)

/-- The dyadic physical-width mesh evaluates the complete symbolic endpoint
functions, not a new choice of residuals or a re-normalized state. -/
def stateMesh (x : State) (t : ℚ) : ℕ → ℚ → ℚ → Bounds ℚ
  | 0,l,u => cellBounds l u (x.boxAt l) (x.boxAt u) t
  | n+1,l,u => (stateMesh x t n l ((l+u)/2)).join (stateMesh x t n ((l+u)/2) u)

theorem stateMesh_agrees {s : Settings} {w : List Op} {x : State}
    (hs : s.Valid) (hw : run s State.initial w = some x) (t : ℚ) (n : ℕ)
    {l u : ℚ} (hl : s.lengthLo ≤ l) (hu : l ≤ u) :
    mesh (s.steps 0 w) t n l u = some (stateMesh x t n l u) := by
  induction n generalizing l u with
  | zero =>
    have h₁ := (reached_at_rat hs hw hl).2
    have h₂ := (reached_at_rat hs hw (hl.trans hu)).2
    simp [mesh,stateMesh,h₁,h₂]
  | succ n ih =>
    have h₁ : l ≤ (l+u)/2 := by linarith
    have h₂ : (l+u)/2 ≤ u := by linarith
    simp [mesh,stateMesh,ih hl h₁,ih (hl.trans h₁) h₂]

/-- A rational enclosure consists of a universal upper and an attained lower.
The two bounds need not be equal. -/
def FractionEnvelope (s : Settings) (w : List Op) (t : ℚ) (b : Bounds ℚ) : Prop :=
  (∀ L d : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d →
      |d-L*(t:ℝ)| ≤ (b.upper:ℝ)) ∧
    ∃ L d : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
      Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d ∧
      |d-L*(t:ℝ)| = (b.lower:ℝ)

theorem envelope_order {s : Settings} {w : List Op} {t : ℚ} {b : Bounds ℚ}
    (h : FractionEnvelope s w t b) : b.lower ≤ b.upper := by
  obtain ⟨L,d,hL,hU,hr,he⟩ := h.2
  have hb := h.1 L d hL hU hr
  rw [he] at hb
  exact_mod_cast hb

def meetBounds (a b : Bounds ℚ) : Bounds ℚ :=
  ⟨max a.lower b.lower,min a.upper b.upper⟩

theorem envelope_meet {s : Settings} {w : List Op} {t : ℚ} {a b : Bounds ℚ}
    (ha : FractionEnvelope s w t a) (hb : FractionEnvelope s w t b) :
    FractionEnvelope s w t (meetBounds a b) := by
  refine ⟨?_,?_⟩
  · intro L d hl hu hr
    simpa [meetBounds,Rat.cast_min] using le_min (ha.1 L d hl hu hr) (hb.1 L d hl hu hr)
  · rcases le_total a.lower b.lower with h | h
    · simpa [meetBounds,max_eq_right h] using hb.2
    · simpa [meetBounds,max_eq_left h] using ha.2

theorem stateMesh_spec {s : Settings} {w : List Op} {x : State}
    (hs : s.Valid) (hw : run s State.initial w = some x) {t : ℚ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    FractionEnvelope s w t (stateMesh x t n s.lengthLo s.lengthHi) ∧
    (stateMesh x t n s.lengthLo s.lengthHi).upper ≤
      (stateMesh x t n s.lengthLo s.lengthHi).lower +
        t*(1-t)*(s.lengthHi-s.lengthLo)/2^n := by
  have hu := hs.2.2.2.1.trans hs.2.2.2.2.1
  have h := rational_mesh_spec hs.2.2.1 hu ht ht' (steps_valid hs 0 w) n
    (stateMesh_agrees hs hw t n le_rfl hu)
  refine ⟨⟨h.1,h.2.1⟩,?_⟩
  exact_mod_cast h.2.2

theorem subdivide_upper {s : Settings} {w : List Op} {x : State} {t m : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x) (n : ℕ)
    (hc : subdivideSign s x t m n s.lengthLo s.lengthHi = true)
    (L d : ℝ) (hL : (s.lengthLo:ℝ) ≤ L) (hu : L ≤ (s.lengthHi:ℝ))
    (hr : Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d) :
    |d-L*(t:ℝ)| ≤ (m:ℝ) := by
  have hl := hs.2.2.1
  have hU := hs.2.2.2.1.trans hs.2.2.2.2.1
  have h := reached_at_real hs hw hL
  have hp : 0 < L := (show (0:ℝ)<(s.lengthLo:ℝ) by exact_mod_cast hl).trans_le hL
  have hd := fixed_bounds hp h.2 hr
  have hh := subdivideSign_sound hc hl hU hL hu h.1
  exact abs_le.mpr ⟨by linarith [hd.1,hh.1],by linarith [hd.2,hh.2]⟩

/-- At every stage preserve previous evidence, add a dyadic mesh, then attempt
exact closure at its attained lower via inverse-width sign subdivision.
Exact enclosures remain exact at every larger fuel. -/
def refineStep (s : Settings) (x : State) (t : ℚ) (n : ℕ) (prev : Bounds ℚ) : Bounds ℚ :=
  if prev.lower = prev.upper then prev else
    let b := meetBounds prev (stateMesh x t n s.lengthLo s.lengthHi)
    if subdivideSign s x t b.lower n s.lengthLo s.lengthHi then ⟨b.lower,b.lower⟩ else b

def refinedFraction (s : Settings) (x : State) (t : ℚ) : ℕ → Bounds ℚ
  | 0 => fractionBounds s x t
  | n+1 => refineStep s x t (n+1) (refinedFraction s x t n)

theorem refineStep_spec {s : Settings} {w : List Op} {x : State} {t : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) {prev : Bounds ℚ}
    (hprev : FractionEnvelope s w t prev) :
    FractionEnvelope s w t (refineStep s x t n prev) := by
  by_cases hp : prev.lower = prev.upper
  · simpa [refineStep,hp] using hprev
  · let b := meetBounds prev (stateMesh x t n s.lengthLo s.lengthHi)
    have hb : FractionEnvelope s w t b := envelope_meet hprev (stateMesh_spec hs hw ht ht' n).1
    by_cases hc : subdivideSign s x t b.lower n s.lengthLo s.lengthHi = true
    · have hh : FractionEnvelope s w t ⟨b.lower,b.lower⟩ :=
        ⟨fun L d hL hU hr => subdivide_upper hs hw n hc L d hL hU hr,hb.2⟩
      simpa [refineStep,hp,← show b = meetBounds prev (stateMesh x t n s.lengthLo s.lengthHi) from rfl,hc] using hh
    · simpa [refineStep,hp,← show b = meetBounds prev (stateMesh x t n s.lengthLo s.lengthHi) from rfl,hc] using hb

theorem refinedFraction_spec {s : Settings} {w : List Op} {x : State} {t : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    FractionEnvelope s w t (refinedFraction s x t n) := by
  induction n with
  | zero => exact fraction_spec hs hw ht ht'
  | succ n ih => exact refineStep_spec hs hw ht ht' (n+1) ih

theorem refineStep_nested {s : Settings} {w : List Op} {x : State} {t : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) {prev : Bounds ℚ}
    (hprev : FractionEnvelope s w t prev) :
    prev.lower ≤ (refineStep s x t n prev).lower ∧
      (refineStep s x t n prev).upper ≤ prev.upper := by
  by_cases hp : prev.lower = prev.upper
  · simp [refineStep,hp]
  · let b := meetBounds prev (stateMesh x t n s.lengthLo s.lengthHi)
    have hb : FractionEnvelope s w t b := envelope_meet hprev (stateMesh_spec hs hw ht ht' n).1
    have hlo : prev.lower ≤ b.lower := le_max_left _ _
    have hhi : b.upper ≤ prev.upper := min_le_left _ _
    have hord := envelope_order hb
    by_cases hc : subdivideSign s x t b.lower n s.lengthLo s.lengthHi = true
    · simpa [refineStep,hp,← show b = meetBounds prev (stateMesh x t n s.lengthLo s.lengthHi) from rfl,hc]
        using And.intro hlo (hord.trans hhi)
    · simpa [refineStep,hp,← show b = meetBounds prev (stateMesh x t n s.lengthLo s.lengthHi) from rfl,hc]
        using And.intro hlo hhi

theorem refinedFraction_nested {s : Settings} {w : List Op} {x : State} {t : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    (refinedFraction s x t n).lower ≤ (refinedFraction s x t (n+1)).lower ∧
    (refinedFraction s x t (n+1)).upper ≤ (refinedFraction s x t n).upper :=
  refineStep_nested hs hw ht ht' (n+1) (refinedFraction_spec hs hw ht ht' n)

theorem refinedFraction_gap {s : Settings} {w : List Op} {x : State} {t : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    (refinedFraction s x t n).upper ≤
      (refinedFraction s x t n).lower + t*(1-t)*(s.lengthHi-s.lengthLo)/2^n := by
  have hu := hs.2.2.2.1.trans hs.2.2.2.2.1
  have hG : 0 ≤ t*(1-t)*(s.lengthHi-s.lengthLo)/2^n := by
    exact div_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sub_nonneg.mpr hu)) (by positivity)
  cases n with
  | zero =>
    by_cases hc : sharpCheck s x t (fractionCell s x t).lower = true
    · simpa [refinedFraction,fractionBounds,hc] using
        le_add_of_nonneg_right (a := (fractionCell s x t).lower) hG
    · simp only [refinedFraction,fractionBounds,hc,Bool.false_eq_true,ite_false,pow_zero,div_one]
      exact (min_le_left _ _).trans (by rfl)
  | succ n =>
    let p := refinedFraction s x t n
    let b := meetBounds p (stateMesh x t (n+1) s.lengthLo s.lengthHi)
    by_cases hp : p.lower = p.upper
    · simpa [refinedFraction,refineStep,← show p = refinedFraction s x t n from rfl,hp]
        using le_add_of_nonneg_right (a := p.upper) hG
    · by_cases hc : subdivideSign s x t b.lower (n+1) s.lengthLo s.lengthHi = true
      · simpa [refinedFraction,refineStep,← show p = refinedFraction s x t n from rfl,hp,
          ← show b = meetBounds p (stateMesh x t (n+1) s.lengthLo s.lengthHi) from rfl,hc]
          using le_add_of_nonneg_right (a := b.lower) hG
      · have hg := (stateMesh_spec hs hw ht ht' (n+1)).2
        have hl : (stateMesh x t (n+1) s.lengthLo s.lengthHi).lower ≤ b.lower := le_max_right _ _
        have hu' : b.upper ≤ (stateMesh x t (n+1) s.lengthLo s.lengthHi).upper := min_le_right _ _
        have h := hu'.trans (hg.trans (add_le_add_left hl _))
        simpa [refinedFraction,refineStep,← show p = refinedFraction s x t n from rfl,hp,
          ← show b = meetBounds p (stateMesh x t (n+1) s.lengthLo s.lengthHi) from rfl,hc] using h

/-- Lower-only replay for every catalogue row. No sign proof or upper
maximization is needed to validate an attained sample-based obstacle. -/
def sampledLower (s : Settings) (x : State) (n : ℕ) : Objective :=
  ⟨x.base.paper,x.base.paid,Search.targetBound s ⟨x.base.ideal,x.base.ideal⟩,
    (stateMesh x x.base.ideal n s.lengthLo s.lengthHi).lower,
    match s.kind with
    | .actualFraction => (stateMesh x s.target n s.lengthLo s.lengthHi).lower
    | .nominalDistance => distanceValue s x⟩

def refinedTotal (s : Settings) (x : State) (n : ℕ) : Bounds ℚ :=
  match s.kind with
  | .actualFraction => refinedFraction s x s.target n
  | .nominalDistance => ⟨distanceValue s x,distanceValue s x⟩

def refinedLower (s : Settings) (x : State) (n : ℕ) : Objective :=
  ⟨x.base.paper,x.base.paid,Search.targetBound s ⟨x.base.ideal,x.base.ideal⟩,
    (refinedFraction s x x.base.ideal n).lower,(refinedTotal s x n).lower⟩

def refinedUpper (s : Settings) (x : State) (n : ℕ) : Objective :=
  ⟨x.base.paper,x.base.paid,Search.targetBound s ⟨x.base.ideal,x.base.ideal⟩,
    (refinedFraction s x x.base.ideal n).upper,(refinedTotal s x n).upper⟩

/-- All fuel levels retain the original upper-bound guarantee, so refinement
never worsens the conservative selector on the same admitted recipe. -/
theorem refinedFraction_upper_initial {s : Settings} {w : List Op} {x : State} {t : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    (refinedFraction s x t n).upper ≤ (fractionBounds s x t).upper := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (refinedFraction_nested hs hw ht ht' n).2.trans ih

theorem refinedUpper_no_worse {s : Settings} {w : List Op} {x : State}
    (hs : s.Valid) (hw : run s State.initial w = some x) (n : ℕ) :
    (refinedUpper s x n).Weak (Search.objective s x.base) := by
  have hv := (source_spec hw).1
  refine ⟨le_rfl,le_rfl,le_rfl,?_,?_⟩
  · exact (refinedFraction_upper_initial hs hw (hv.1.1.trans hv.2.1.1)
      (hv.2.1.2.trans hv.1.2.2) n).trans
      (fraction_no_worse hs hw (hv.1.1.trans hv.2.1.1) (hv.2.1.2.trans hv.1.2.2))
  · cases hk : s.kind with
    | actualFraction =>
      simpa [refinedUpper,refinedTotal,Search.objective,Search.targetBound,hk] using
        (refinedFraction_upper_initial hs hw hs.1 hs.2.1 n).trans (fraction_no_worse hs hw hs.1 hs.2.1)
    | nominalDistance =>
      simpa [refinedUpper,refinedTotal,Search.objective,Search.targetBound,hk] using distance_no_worse hs hw

end Fujimoto.Calibration.WidthSearch
end
