module

public import FujimotoOrigami.CalibrationWidthRefinement

/-! Actual (real-valued) maxima of the declared fixed-width run model. A
failed rational sign certificate does not imply that the maximum fails to
exist, nor that its value is rational. -/
@[expose] public section
namespace Fujimoto.Calibration.WidthSearch
open Width

set_option maxHeartbeats 2000000

/-- The maximum of a full symbolic state's fractional error over the band. -/
def PeakAt (s : Settings) (x : State) (t : ℚ) (m : ℝ) : Prop :=
  (∀ L : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
    fractionAt L (x.boxAt L) (t:ℝ) ≤ m) ∧
  ∃ L : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
    fractionAt L (x.boxAt L) (t:ℝ) = m

def PhysicalPeak (s : Settings) (w : List Op) (target : ℝ → ℝ) (m : ℝ) : Prop :=
  (∀ L d : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
    Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d →
    |d-target L| ≤ m) ∧
  ∃ L d : ℝ, (s.lengthLo:ℝ) ≤ L ∧ L ≤ (s.lengthHi:ℝ) ∧
    Profile.PhysicalRuns L ((s.steps 0 w).map Profile.Step.toReal) L d ∧ |d-target L| = m

theorem peakAt_unique {s : Settings} {x : State} {t : ℚ} {a b : ℝ}
    (ha : PeakAt s x t a) (hb : PeakAt s x t b) : a=b := by
  obtain ⟨L,hL,hU,he⟩ := ha.2
  obtain ⟨W,hW,hV,hf⟩ := hb.2
  apply le_antisymm
  · rw [← he]
    exact hb.1 L hL hU
  · rw [← hf]
    exact ha.1 W hW hV

theorem peakAt_physical {s : Settings} {w : List Op} {x : State} {t : ℚ} {m : ℝ}
    (hs : s.Valid) (hw : run s State.initial w = some x) :
    PeakAt s x t m ↔ PhysicalPeak s w (fun L => L*(t:ℝ)) m := by
  have hp : (0:ℝ) < (s.lengthLo:ℝ) := by exact_mod_cast hs.2.2.1
  constructor
  · intro h
    constructor
    · intro L d hL hu hr
      exact (fixed_fraction_bound (t := (t:ℝ)) (hp.trans_le hL)
        (reached_at_real hs hw hL).2 hr).trans (h.1 L hL hu)
    · obtain ⟨L,hL,hu,he⟩ := h.2
      obtain ⟨d,hr,hd⟩ := fraction_at_attained (hp.trans_le hL)
        (reached_at_real hs hw hL).2 (t:ℝ)
      exact ⟨L,d,hL,hu,hr,hd.trans he⟩
  · intro h
    have hb : ∀ L : ℝ, (s.lengthLo:ℝ) ≤ L → L ≤ (s.lengthHi:ℝ) →
        fractionAt L (x.boxAt L) (t:ℝ) ≤ m := by
      intro L hL hu
      obtain ⟨d,hr,he⟩ := fraction_at_attained (hp.trans_le hL)
        (reached_at_real hs hw hL).2 (t:ℝ)
      rw [← he]
      exact h.1 L d hL hu hr
    refine ⟨hb,?_⟩
    obtain ⟨L,d,hL,hu,hr,he⟩ := h.2
    have hupper := fixed_fraction_bound (t := (t:ℝ)) (hp.trans_le hL)
      (reached_at_real hs hw hL).2 hr
    rw [he] at hupper
    exact ⟨L,hL,hu,le_antisymm (hb L hL hu) hupper⟩

theorem peakAt_exists {s : Settings} {w : List Op} {x : State} {t : ℚ}
    (hs : s.Valid) (hw : run s State.initial w = some x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ m : ℝ, PeakAt s x t m := by
  have hl : (0:ℝ) < (s.lengthLo:ℝ) := by exact_mod_cast hs.2.2.1
  have hu : (s.lengthLo:ℝ) ≤ (s.lengthHi:ℝ) := by exact_mod_cast hs.2.2.2.1.trans hs.2.2.2.2.1
  obtain ⟨L,d,hL,hU,hr,hmax⟩ := fraction_max_attained hl hu
    (show (0:ℝ)≤(t:ℝ) by exact_mod_cast ht) (show (t:ℝ)≤1 by exact_mod_cast ht')
    ((s.steps 0 w).map Profile.Step.toReal) (profile_valid_toReal (steps_valid hs 0 w))
    (reached_at_real hs hw (L := (s.lengthLo:ℝ)) le_rfl).2
  refine ⟨|d-L*(t:ℝ)|,(peakAt_physical hs hw).mpr ?_⟩
  exact ⟨hmax,⟨L,d,hL,hU,hr,rfl⟩⟩

/-- The semantic objective uses real extrema, not a fictitious rational
value for an unresolved algebraic maximum. Costs/bias are exact. -/
structure RealObjective where
  paper : ℕ
  paid : ℕ
  bias : ℝ
  residual : ℝ
  total : ℝ

def RealObjective.ofRat (a : Objective) : RealObjective :=
  ⟨a.paper,a.paid,a.bias,a.residual,a.total⟩

def RealObjective.Weak (a b : RealObjective) : Prop :=
  a.paper ≤ b.paper ∧ a.paid ≤ b.paid ∧ a.bias ≤ b.bias ∧
  a.residual ≤ b.residual ∧ a.total ≤ b.total

def RealObjective.Strict (a b : RealObjective) : Prop := a.Weak b ∧ a ≠ b

theorem realWeak_trans {a b c : RealObjective} (h : a.Weak b) (k : b.Weak c) : a.Weak c :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.1.trans k.2.2.1,
    h.2.2.2.1.trans k.2.2.2.1,h.2.2.2.2.trans k.2.2.2.2⟩

theorem realWeak_antisymm {a b : RealObjective} (h : a.Weak b) (k : b.Weak a) : a=b := by
  rcases a with ⟨p,n,i,r,t⟩
  rcases b with ⟨p',n',i',r',t'⟩
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
  rcases k with ⟨k₁,k₂,k₃,k₄,k₅⟩
  simp only [RealObjective.mk.injEq]
  exact ⟨le_antisymm h₁ k₁,le_antisymm h₂ k₂,le_antisymm h₃ k₃,
    le_antisymm h₄ k₄,le_antisymm h₅ k₅⟩

theorem realWeak_refl (a : RealObjective) : a.Weak a := ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

theorem castWeak {a b : Objective} : (RealObjective.ofRat a).Weak (RealObjective.ofRat b) ↔ a.Weak b := by
  simp [RealObjective.Weak,RealObjective.ofRat,Search.Objective.Weak,Rat.cast_le]

theorem ofRat_injective : Function.Injective RealObjective.ofRat := by
  rintro ⟨p,n,b,r,t⟩ ⟨p',n',b',r',t'⟩ h
  simp [RealObjective.ofRat] at h
  simp_all

def Actual (s : Settings) (x : State) (v : RealObjective) : Prop :=
  v.paper=x.base.paper ∧ v.paid=x.base.paid ∧
    v.bias=(Search.targetBound s ⟨x.base.ideal,x.base.ideal⟩:ℝ) ∧
    PeakAt s x x.base.ideal v.residual ∧
    (match s.kind with
    | .actualFraction => PeakAt s x s.target v.total
    | .nominalDistance => v.total=(distanceValue s x:ℝ))

theorem actual_exists {s : Settings} {w : List Op} {x : State}
    (hs : s.Valid) (hw : run s State.initial w = some x) : ∃ v, Actual s x v := by
  have hv := (source_spec hw).1
  obtain ⟨r,hr⟩ := peakAt_exists hs hw (hv.1.1.trans hv.2.1.1) (hv.2.1.2.trans hv.1.2.2)
  cases hk : s.kind with
  | actualFraction =>
    obtain ⟨t,ht⟩ := peakAt_exists hs hw hs.1 hs.2.1
    exact ⟨⟨x.base.paper,x.base.paid,Search.targetBound s ⟨x.base.ideal,x.base.ideal⟩,r,t⟩,
      by simp [Actual,hk,hr,ht]⟩
  | nominalDistance =>
    exact ⟨⟨x.base.paper,x.base.paid,Search.targetBound s ⟨x.base.ideal,x.base.ideal⟩,
      r,distanceValue s x⟩,by simp [Actual,hk,hr]⟩

theorem actual_unique {s : Settings} {x : State} {a b : RealObjective}
    (ha : Actual s x a) (hb : Actual s x b) : a=b := by
  rcases ha with ⟨ha₁,ha₂,ha₃,har,hat⟩
  rcases hb with ⟨hb₁,hb₂,hb₃,hbr,hbt⟩
  have er := peakAt_unique har hbr
  have et : a.total=b.total := by
    cases hk : s.kind <;> simp only [hk] at hat hbt
    · exact peakAt_unique hat hbt
    · exact hat.trans hbt.symm
  cases a; cases b
  simp_all

theorem actual_total_peak {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v) :
    PhysicalPeak s w (Search.physicalTarget s) v.total := by
  have h := hv.2.2.2.2
  cases hk : s.kind with
  | actualFraction =>
    simp only [hk] at h
    simpa [PhysicalPeak,Search.physicalTarget,hk] using (peakAt_physical hs hw).mp h
  | nominalDistance =>
    simp only [hk] at h
    rw [h]
    simpa [PhysicalPeak,Search.physicalTarget,hk] using distance_spec hs hw

theorem actual_robust_iff {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v) :
    Robust s w ↔ v.total ≤ (s.tolerance:ℝ) := by
  have h := actual_total_peak hs hw hv
  constructor
  · intro hr
    obtain ⟨L,d,hL,hU,hd,he⟩ := h.2
    rw [← he]
    exact hr L d hL hU hd
  · intro ht L d hL hU hd
    exact (h.1 L d hL hU hd).trans ht

theorem peak_envelope {s : Settings} {w : List Op} {t : ℚ} {b : Bounds ℚ} {m : ℝ}
    (h : PhysicalPeak s w (fun L => L*(t:ℝ)) m)
    (hb : FractionEnvelope s w t b) : (b.lower:ℝ) ≤ m ∧ m ≤ (b.upper:ℝ) := by
  obtain ⟨L,d,hL,hU,hr,he⟩ := hb.2
  obtain ⟨A,e,hA,hB,ha,hae⟩ := h.2
  exact ⟨by rw [← he]; exact h.1 L d hL hU hr,
    by rw [← hae]; exact hb.1 A e hA hB ha⟩

theorem residual_sandwich {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v) (n : ℕ) :
    ((refinedFraction s x x.base.ideal n).lower:ℝ) ≤ v.residual ∧
      v.residual ≤ ((refinedFraction s x x.base.ideal n).upper:ℝ) := by
  have h := (source_spec hw).1
  exact peak_envelope ((peakAt_physical hs hw).mp hv.2.2.2.1)
    (refinedFraction_spec hs hw (h.1.1.trans h.2.1.1) (h.2.1.2.trans h.1.2.2) n)

theorem total_sandwich {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v) (n : ℕ) :
    ((refinedTotal s x n).lower:ℝ) ≤ v.total ∧ v.total ≤ ((refinedTotal s x n).upper:ℝ) := by
  have h := hv.2.2.2.2
  cases hk : s.kind with
  | actualFraction =>
    simp only [hk] at h
    simpa [refinedTotal,hk] using peak_envelope ((peakAt_physical hs hw).mp h) (refinedFraction_spec hs hw hs.1 hs.2.1 n)
  | nominalDistance =>
    simp only [hk] at h
    simp [refinedTotal,hk,h]

theorem actual_refined {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v) (n : ℕ) :
    (RealObjective.ofRat (refinedLower s x n)).Weak v ∧
      v.Weak (RealObjective.ofRat (refinedUpper s x n)) := by
  have hr := residual_sandwich hs hw hv n
  have ht := total_sandwich hs hw hv n
  obtain ⟨hp,hn,hb,_,_⟩ := hv
  constructor
  · exact ⟨by simp [RealObjective.ofRat,refinedLower,hp],
      by simp [RealObjective.ofRat,refinedLower,hn],
      by simp [RealObjective.ofRat,refinedLower,hb],hr.1,ht.1⟩
  · exact ⟨by simp [RealObjective.ofRat,refinedUpper,hp],
      by simp [RealObjective.ofRat,refinedUpper,hn],
      by simp [RealObjective.ofRat,refinedUpper,hb],hr.2,ht.2⟩

theorem actual_sampled_lower {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v) (n : ℕ) :
    (RealObjective.ofRat (sampledLower s x n)).Weak v := by
  have h := (source_spec hw).1
  have hr := (peak_envelope ((peakAt_physical hs hw).mp hv.2.2.2.1)
      (stateMesh_spec hs hw (h.1.1.trans h.2.1.1) (h.2.1.2.trans h.1.2.2) n).1).1
  have ht : ((sampledLower s x n).total:ℝ) ≤ v.total := by
    have hh := hv.2.2.2.2
    cases hk : s.kind with
    | actualFraction =>
      simp only [hk] at hh
      simpa [sampledLower,hk] using (peak_envelope ((peakAt_physical hs hw).mp hh)
        (stateMesh_spec hs hw hs.1 hs.2.1 n).1).1
    | nominalDistance =>
      simp only [hk] at hh
      simp [sampledLower,hk,hh]
  rcases hv with ⟨hp,hn,hb,_,_⟩
  exact ⟨by simp [RealObjective.ofRat,sampledLower,hp],
    by simp [RealObjective.ofRat,sampledLower,hn],
    by simp [RealObjective.ofRat,sampledLower,hb],hr,ht⟩

theorem actual_exact_of_refined {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v)
    (n : ℕ) (he : refinedLower s x n = refinedUpper s x n) :
    v = RealObjective.ofRat (refinedUpper s x n) := by
  have h := actual_refined hs hw hv n
  exact realWeak_antisymm h.2 (he ▸ h.1)

/-- For a real actual maximum, both the verified upper and the attained
sample lower approach it with the declared geometric error bound. -/
theorem total_accuracy {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v) (n : ℕ) :
    let e := (s.target:ℝ)*(1-(s.target:ℝ))*((s.lengthHi:ℝ)-(s.lengthLo:ℝ))/2^n
    ((refinedUpper s x n).total:ℝ) ≤ v.total+e ∧
      v.total ≤ ((sampledLower s x n).total:ℝ)+e := by
  have h := hv.2.2.2.2
  dsimp only
  cases hk : s.kind with
  | actualFraction =>
    simp only [hk] at h
    have hm := stateMesh_spec hs hw hs.1 hs.2.1 n
    have hmesh := peak_envelope ((peakAt_physical hs hw).mp h) hm.1
    have href := peak_envelope ((peakAt_physical hs hw).mp h) (refinedFraction_spec hs hw hs.1 hs.2.1 n)
    have hg : ((refinedFraction s x s.target n).upper:ℝ) ≤
        ((refinedFraction s x s.target n).lower:ℝ)+
          (s.target:ℝ)*(1-(s.target:ℝ))*((s.lengthHi:ℝ)-(s.lengthLo:ℝ))/2^n := by
      exact_mod_cast refinedFraction_gap hs hw hs.1 hs.2.1 n
    have hg' : ((stateMesh x s.target n s.lengthLo s.lengthHi).upper:ℝ) ≤
        ((stateMesh x s.target n s.lengthLo s.lengthHi).lower:ℝ)+
          (s.target:ℝ)*(1-(s.target:ℝ))*((s.lengthHi:ℝ)-(s.lengthLo:ℝ))/2^n := by
      exact_mod_cast hm.2
    simp only [refinedUpper,refinedTotal,sampledLower,hk]
    exact ⟨hg.trans (add_le_add_left href.1 _),hmesh.2.trans hg'⟩
  | nominalDistance =>
    simp only [hk] at h
    have hG : 0 ≤ (s.target:ℝ)*(1-(s.target:ℝ))*((s.lengthHi:ℝ)-(s.lengthLo:ℝ))/2^n := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (by exact_mod_cast hs.1 : (0:ℝ) ≤ (s.target:ℝ))
          (sub_nonneg.mpr (by exact_mod_cast hs.2.1)))
          (sub_nonneg.mpr (by exact_mod_cast hs.2.2.2.1.trans hs.2.2.2.2.1))
      · positivity
    simp only [refinedUpper,refinedTotal,sampledLower,hk,h]
    exact ⟨le_add_of_nonneg_right hG,le_add_of_nonneg_right hG⟩

theorem dyadic_gap_small {G e : ℝ} (hG : 0 ≤ G) (he : 0 < e) :
    ∃ n : ℕ, G/2^n < e := by
  have hp : 0 < G+1 := by linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos he hp) (show (1/2:ℝ)<1 by norm_num)
  have hn' := (lt_div_iff₀ hp).mp hn
  refine ⟨n,?_⟩
  rw [show G/(2:ℝ)^n = (1/2:ℝ)^n*G by rw [div_pow,one_pow]; ring]
  nlinarith [pow_nonneg (show (0:ℝ)≤1/2 by norm_num) n]

theorem strict_acceptance_finite {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v)
    (ht : v.total < (s.tolerance:ℝ)) :
    ∃ n : ℕ, (refinedUpper s x n).total ≤ s.tolerance := by
  let G := (s.target:ℝ)*(1-(s.target:ℝ))*((s.lengthHi:ℝ)-(s.lengthLo:ℝ))
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg (by exact_mod_cast hs.1)
      (sub_nonneg.mpr (by exact_mod_cast hs.2.1)))
      (sub_nonneg.mpr (by exact_mod_cast hs.2.2.2.1.trans hs.2.2.2.2.1))
  obtain ⟨n,hn⟩ := dyadic_gap_small hG (sub_pos.mpr ht)
  refine ⟨n,?_⟩
  have h := (total_accuracy hs hw hv n).1
  have ht' : ((refinedUpper s x n).total:ℝ) ≤ (s.tolerance:ℝ) := by
    change ((refinedUpper s x n).total:ℝ) ≤ v.total + G/2^n at h
    linarith
  exact_mod_cast ht'

theorem strict_refusal_finite {s : Settings} {x : State} {w : List Op} {v : RealObjective}
    (hs : s.Valid) (hw : run s State.initial w = some x) (hv : Actual s x v)
    (ht : (s.tolerance:ℝ) < v.total) :
    ∃ n : ℕ, s.tolerance < (sampledLower s x n).total := by
  let G := (s.target:ℝ)*(1-(s.target:ℝ))*((s.lengthHi:ℝ)-(s.lengthLo:ℝ))
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg (by exact_mod_cast hs.1)
      (sub_nonneg.mpr (by exact_mod_cast hs.2.1)))
      (sub_nonneg.mpr (by exact_mod_cast hs.2.2.2.1.trans hs.2.2.2.2.1))
  obtain ⟨n,hn⟩ := dyadic_gap_small hG (sub_pos.mpr ht)
  refine ⟨n,?_⟩
  have h := (total_accuracy hs hw hv n).2
  have ht' : (s.tolerance:ℝ) < ((sampledLower s x n).total:ℝ) := by
    change v.total ≤ ((sampledLower s x n).total:ℝ) + G/2^n at h
    linarith
  exact_mod_cast ht'

end Fujimoto.Calibration.WidthSearch
end
