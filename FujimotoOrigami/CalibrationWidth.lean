module

public import FujimotoOrigami.CalibrationProfiles
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact

/-! Correlated fixed-width bounds. Compare the exact normalized boxes at two
widths while keeping the same absolute residual profile. Their dimensional
endpoints grow by between zero and the width increase. The result uses the
literal source half/near/far/flip maps, not a derivative approximation. -/

@[expose] public section
namespace Fujimoto.Calibration.Width
open Profile

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The dimensional coordinate grows by a nonnegative amount of at most the
width increase. -/
def Gap (l u a b : K) : Prop := 0 ≤ b-a ∧ b-a ≤ u-l

theorem physical_half (L d : K) (hL : 0 < L) :
    physicalEval L .half d = d/2 := by
  simp only [physicalEval, Op.eval]
  field_simp [hL.ne']

omit [IsStrictOrderedRing K] in
theorem physical_flip (L d : K) (hL : 0 < L) :
    physicalEval L .flip d = L-d := by
  simp only [physicalEval, Op.eval]
  field_simp [hL.ne']

theorem physical_near (L d : K) (hL : 0 < L) (hd : 0 ≤ d) :
    physicalEval L .near d = L*d/(L+d) := by
  have h1 : 0 < L+d := by linarith
  have h2 : 0 < 1+d/L := by have := div_nonneg hd hL.le; linarith
  simp only [physicalEval, Op.eval]
  field_simp [hL.ne', h1.ne', h2.ne']

theorem physical_far (L d : K) (hL : 0 < L) (hd : 0 ≤ d) :
    physicalEval L .far d = L - physicalEval L .near d := by
  have h : 0 < 1+d/L := by have := div_nonneg hd hL.le; linarith
  simp only [physicalEval, Op.eval]
  field_simp [h.ne']
  ring

theorem near_gap {l u a b : K} (hl : 0 < l) (hu : l ≤ u) (ha : 0 ≤ a)
    (h : Gap l u a b) :
    Gap l u (physicalEval l .near a) (physicalEval u .near b) := by
  have hu0 : 0 < u := hl.trans_le hu
  have hb : 0 ≤ b := by linarith [h.1]
  have hd1 : 0 < u+b := by positivity
  have hd2 : 0 < l+a := by positivity
  have hden : 0 < (u+b)*(l+a) := mul_pos hd1 hd2
  rw [physical_near l a hl ha, physical_near u b hu0 hb]
  unfold Gap
  have e : u*b/(u+b) - l*a/(l+a) =
      (u*l*(b-a)+b*a*(u-l))/((u+b)*(l+a)) := by
    field_simp [hd1.ne', hd2.ne']
    ring
  rw [e]
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hu0.le hl.le) h.1)
      (mul_nonneg (mul_nonneg hb ha) (sub_nonneg.mpr hu))) hden.le
  · apply (div_le_iff₀ hden).mpr
    have h1 := mul_le_mul_of_nonneg_left h.2 (mul_nonneg hu0.le hl.le)
    have h2 : 0 ≤ (u-l)*(u*a+b*l) :=
      mul_nonneg (sub_nonneg.mpr hu) (by positivity)
    nlinarith

/-- Uniform comparison for all four primitive maps, including the
order-reversing far and flip operations. -/
theorem physical_gap (op : Op) {l u a b : K} (hl : 0 < l) (hu : l ≤ u)
    (ha : 0 ≤ a) (h : Gap l u a b) :
    Gap l u (physicalEval l op a) (physicalEval u op b) := by
  have hu0 := hl.trans_le hu
  have hb : 0 ≤ b := by linarith [h.1]
  cases op with
  | near => exact near_gap hl hu ha h
  | half =>
    rw [physical_half _ _ hl, physical_half _ _ hu0]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | far =>
    have h' := near_gap hl hu ha h
    rw [physical_far _ _ hl ha, physical_far _ _ hu0 hb]
    exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
  | flip =>
    rw [physical_flip _ _ hl, physical_flip _ _ hu0]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

def normStep (L : K) (s : Step K) : Step K := ⟨s.op,s.error/L⟩

theorem normStep_valid {L : K} (hL : 0 < L) {s : Step K} (hs : s.Valid) :
    (normStep L s).Valid := by
  refine ⟨div_nonneg hs.1 hL.le, ?_⟩
  intro h
  change s.error/L = 0
  rw [hs.2 h, zero_div]

def lowInput (s : Op) (I : Interval K) : K :=
  match s with
  | .half | .near => I.lo
  | .far | .flip => I.hi

def highInput (s : Op) (I : Interval K) : K :=
  match s with
  | .half | .near => I.hi
  | .far | .flip => I.lo

omit [IsStrictOrderedRing K] in
theorem scale_step_lo (L : K) (hL : 0 < L) (s : Step K) (I : Interval K) :
    L*((normStep L s).advance I).lo =
      physicalEval L s.op (L*lowInput s.op I) - s.allowance := by
  rcases s with ⟨op,e⟩
  have cancel (x : K) : L*x/L = x := by field_simp [hL.ne']
  have cancel' : L*(e/L) = e := mul_div_cancel₀ _ hL.ne'
  cases op <;> simp [normStep, Step.advance, Interval.step, lowInput, physicalEval,
    Step.allowance, Op.allowance, cancel, cancel', mul_sub]

omit [IsStrictOrderedRing K] in
theorem scale_step_hi (L : K) (hL : 0 < L) (s : Step K) (I : Interval K) :
    L*((normStep L s).advance I).hi =
      physicalEval L s.op (L*highInput s.op I) + s.allowance := by
  rcases s with ⟨op,e⟩
  have cancel (x : K) : L*x/L = x := by field_simp [hL.ne']
  have cancel' : L*(e/L) = e := mul_div_cancel₀ _ hL.ne'
  cases op <;> simp [normStep, Step.advance, Interval.step, highInput, physicalEval,
    Step.allowance, Op.allowance, cancel, cancel', mul_add]

def Pair (l u : K) (I J : Interval K) : Prop :=
  Gap l u (l*I.lo) (u*J.lo) ∧ Gap l u (l*I.hi) (u*J.hi)

theorem pair_step {l u : K} (hl : 0 < l) (hu : l ≤ u)
    {I J : Interval K} (hI : I.Valid) (h : Pair l u I J) (s : Step K) :
    Pair l u ((normStep l s).advance I) ((normStep u s).advance J) := by
  have hu0 := hl.trans_le hu
  have hlow := physical_gap s.op hl hu (mul_nonneg hl.le hI.1) h.1
  have hhigh := physical_gap s.op hl hu (mul_nonneg hl.le (hI.1.trans hI.2.1)) h.2
  unfold Pair
  rw [scale_step_lo l hl, scale_step_lo u hu0, scale_step_hi l hl, scale_step_hi u hu0]
  unfold Gap at hlow hhigh ⊢
  cases hs : s.op <;> simp only [lowInput, highInput, hs] at * <;> constructor <;> constructor <;> linarith

theorem step_order {L : K} (hL : 0 < L) {s : Step K} (hs : s.Valid)
    {I : Interval K} (hI : I.Valid) :
    ((normStep L s).advance I).lo ≤ ((normStep L s).advance I).hi := by
  have e := div_nonneg hs.1 hL.le
  rcases s with ⟨op,err⟩
  cases op with
  | half =>
    simp only [normStep, Step.advance, Interval.step, Op.eval]
    linarith [hI.2.1]
  | near =>
    simp only [normStep, Step.advance, Interval.step]
    linarith [near_mono hI.1 hI.2.1]
  | far =>
    simp only [normStep, Step.advance, Interval.step]
    linarith [far_anti hI.1 hI.2.1]
  | flip =>
    simp only [normStep, Step.advance, Interval.step, Op.eval]
    linarith [hI.2.1]

theorem valid_larger {l u : K} (hl : 0 < l) (hu : l ≤ u) {I J : Interval K}
    (hI : I.Valid) (hP : Pair l u I J) (horder : J.lo ≤ J.hi) : J.Valid := by
  have hp := hl.trans_le hu
  have h1 : 0 ≤ u*J.lo := by linarith [mul_nonneg hl.le hI.1, hP.1.1]
  have h2 : u*J.hi ≤ u := by
    have h := mul_le_mul_of_nonneg_left hI.2.2 hl.le
    rw [mul_one] at h
    linarith [hP.2.2]
  refine ⟨?_, horder, ?_⟩
  · exact (mul_nonneg_iff_of_pos_left hp).mp h1
  · exact (mul_le_mul_iff_of_pos_left hp).mp (by simpa using h2)

omit [IsStrictOrderedRing K] in
theorem checked_start_valid {p : List (Step K)} {I J : Interval K}
    (h : checked p I = some J) : I.Valid := by
  cases p with
  | nil => simp only [checked] at h; split_ifs at h with hv; exact hv
  | cons s p => simp only [checked] at h; split_ifs at h with hv; exact hv.1

/-- A checked lower-width profile admits every larger width, and the exact
dimensional endpoints obey the comparison relation. The induction refuses
invalid prefixes; it does not clip any interval. -/
theorem checked_pair {l u : K} (hl : 0 < l) (hu : l ≤ u)
    (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid) {I J A : Interval K}
    (hI : I.Valid) (hJ : J.Valid) (h : Pair l u I J)
    (hc : checked (Profile.normalize l p) I = some A) :
    ∃ B, checked (Profile.normalize u p) J = some B ∧ Pair l u A B := by
  induction p generalizing I J with
  | nil =>
    have e : I=A := by simpa [Profile.normalize, checked, hI] using hc
    exact ⟨J, by simp [Profile.normalize, checked, hJ], e ▸ h⟩
  | cons s p ih =>
    have hs := hp s (List.mem_cons_self ..)
    have hsl := normStep_valid hl hs
    have hsu := normStep_valid (hl.trans_le hu) hs
    have htail : checked (Profile.normalize l p) ((normStep l s).advance I) = some A := by
      change checked (normStep l s :: Profile.normalize l p) I = some A at hc
      simpa only [checked, hI, hsl, and_self, ite_true] using hc
    have ha := checked_start_valid htail
    have hpair := pair_step hl hu hI h s
    have hb := valid_larger hl hu ha hpair (step_order (hl.trans_le hu) hs hJ)
    obtain ⟨B,hB,hAB⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) ha hb hpair htail
    refine ⟨B, ?_, hAB⟩
    change checked (normStep u s :: Profile.normalize u p) J = some B
    simpa only [checked, hJ, hsu, and_self, ite_true] using hB

theorem checked_width {l u : K} (hl : 0 < l) (hu : l ≤ u)
    (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid) {A : Interval K}
    (hc : checked (Profile.normalize l p) ⟨1,1⟩ = some A) :
    ∃ B, checked (Profile.normalize u p) ⟨1,1⟩ = some B ∧ Pair l u A B := by
  have hv : (⟨1,1⟩ : Interval K).Valid := by simp [Interval.Valid]
  have h : Pair l u (⟨1,1⟩ : Interval K) ⟨1,1⟩ := by
    simp [Pair, Gap, sub_nonneg.mpr hu]
  exact checked_pair hl hu p hp hv hv h hc

/-- Converse of normalizing a physical trajectory. This binds attained
normalized endpoints to actual dimensional trajectories at one fixed width. -/
theorem denormalize_runs {L : K} (hL : 0 < L) {p : List (Step K)} {x y : K}
    (hr : Runs (Profile.normalize L p) x y) : PhysicalRuns L p (L*x) (L*y) := by
  induction p generalizing x y with
  | nil =>
    change Runs [] x y at hr
    cases hr
    exact .nil _
  | cons s p ih =>
    change Runs (normStep L s :: Profile.normalize L p) x y at hr
    cases hr with
    | cons hstep htail =>
      rename_i z
      apply PhysicalRuns.cons _ (ih htail)
      have h : |(L * z) - L * s.op.eval x| ≤ s.allowance := by
        apply (normalize_residual_iff L s.allowance x z s.op hL).mpr
        cases s with
        | mk op e => cases op <;> simpa [normStep, Step.allowance, Op.allowance] using hstep
      simpa [physicalEval, show L*x/L=x by field_simp [hL.ne']] using h

theorem fixed_bounds {L : K} (hL : 0 < L) {p : List (Step K)} {I : Interval K}
    (hc : checked (Profile.normalize L p) ⟨1,1⟩ = some I) {d : K} (hr : PhysicalRuns L p L d) :
    L*I.lo ≤ d ∧ d ≤ L*I.hi := by
  have h := physical_runs_normalize hL hr
  rw [div_self hL.ne'] at h
  have hb := (checked_sound hc ⟨le_rfl,le_rfl⟩ h).2
  have h1 := mul_le_mul_of_nonneg_left hb.1 hL.le
  have h2 := mul_le_mul_of_nonneg_left hb.2 hL.le
  rw [mul_div_cancel₀ _ hL.ne'] at h1 h2
  exact ⟨h1,h2⟩

theorem fixed_endpoints {L : K} (hL : 0 < L) {p : List (Step K)} {I : Interval K}
    (hc : checked (Profile.normalize L p) ⟨1,1⟩ = some I) :
    I.Valid ∧ PhysicalRuns L p L (L*I.lo) ∧ PhysicalRuns L p L (L*I.hi) := by
  obtain ⟨ha,hb⟩ := checked_endpoints hc
  have ha' : Runs (Profile.normalize L p) 1 I.lo := ha.elim id id
  have hb' : Runs (Profile.normalize L p) 1 I.hi := hb.elim id id
  exact ⟨(checked_sound hc ⟨le_rfl,le_rfl⟩ ha').1,
    by simpa using denormalize_runs hL ha', by simpa using denormalize_runs hL hb'⟩

/-- Exact correlated-width range of a physical mark: the least distance is
attained at the lower width, the greatest at the upper width. -/
theorem distance_range {l u : K} (hl : 0 < l) (hu : l ≤ u)
    (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid) {A B : Interval K}
    (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A)
    (hb : checked (Profile.normalize u p) ⟨1,1⟩ = some B) :
    (∀ L d, l ≤ L → L ≤ u → PhysicalRuns L p L d → l*A.lo ≤ d ∧ d ≤ u*B.hi) ∧
      PhysicalRuns l p l (l*A.lo) ∧ PhysicalRuns u p u (u*B.hi) := by
  refine ⟨?_, (fixed_endpoints hl ha).2.1, (fixed_endpoints (hl.trans_le hu) hb).2.2⟩
  intro L d hlL hLu hr
  obtain ⟨C,hc,hac⟩ := checked_width hl hlL p hp ha
  obtain ⟨B',hb',hcb⟩ := checked_width (hl.trans_le hlL) hLu p hp hc
  have e : B'=B := Option.some.inj (hb'.symm.trans hb)
  subst B'
  have h := fixed_bounds (hl.trans_le hlL) hc hr
  exact ⟨by linarith [hac.1.1,h.1], by linarith [hcb.2.1,h.2]⟩

/-- The normalized interval shrinks as the same physical allowances are
normalized by a larger positive length. Use attainable endpoints, not an
assumption of monotonicity of independently chosen interval bounds. -/
theorem normalized_subset {l u : K} (hl : 0 < l) (hu : l ≤ u)
    (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid) {A B : Interval K}
    (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A)
    (hb : checked (Profile.normalize u p) ⟨1,1⟩ = some B) :
    A.Contains B.lo ∧ A.Contains B.hi := by
  obtain ⟨x,y⟩ := checked_endpoints hb
  have hnon : ∀ s ∈ p, 0 ≤ s.error := fun s hs => (hp s hs).1
  have hlow := normalize_runs_mono hl hu p hnon (x.elim id id)
  have hhigh := normalize_runs_mono hl hu p hnon (y.elim id id)
  exact ⟨(checked_sound ha ⟨le_rfl,le_rfl⟩ hlow).2,
    (checked_sound ha ⟨le_rfl,le_rfl⟩ hhigh).2⟩

def distanceWorst (l u : K) (A B : Interval K) (d : K) : K :=
  max (d-l*A.lo) (u*B.hi-d)

theorem distance_sharper {l u : K} (hl : 0 < l) (hu : l ≤ u)
    (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid) {A B : Interval K}
    (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A)
    (hb : checked (Profile.normalize u p) ⟨1,1⟩ = some B) (t : K) :
    distanceWorst l u A B t ≤ (distanceBox l u A).worst t := by
  have hi := (normalized_subset hl hu p hp ha hb).2.2
  have h := mul_le_mul_of_nonneg_left hi (hl.le.trans hu)
  unfold distanceWorst distanceBox Interval.worst
  exact max_le_max le_rfl (sub_le_sub_right h t)

/-- Complete, sharp worst-case error for a fixed dimensional target. -/
theorem distance_exact {l u : K} (hl : 0 < l) (hu : l ≤ u)
    (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid) {A B : Interval K}
    (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A)
    (hb : checked (Profile.normalize u p) ⟨1,1⟩ = some B) (t : K) :
    (∀ L d, l ≤ L → L ≤ u → PhysicalRuns L p L d → |d-t| ≤ distanceWorst l u A B t) ∧
      ∃ L d, l ≤ L ∧ L ≤ u ∧ PhysicalRuns L p L d ∧ |d-t| = distanceWorst l u A B t := by
  obtain ⟨h,hlow,hhigh⟩ := distance_range hl hu p hp ha hb
  have ho := (h l (l*A.lo) le_rfl hu hlow).2
  constructor
  · intro L d h1 h2 hr
    exact Interval.worst_bound (I := ⟨l*A.lo,u*B.hi⟩) (target := t) (h L d h1 h2 hr)
  · rcases le_total (t-l*A.lo) (u*B.hi-t) with hle | hle
    · refine ⟨u,u*B.hi,hu,le_rfl,hhigh,?_⟩
      rw [distanceWorst,max_eq_right hle,abs_of_nonneg]
      linarith
    · refine ⟨l,l*A.lo,le_rfl,hu,hlow,?_⟩
      rw [distanceWorst,max_eq_left hle,abs_of_nonpos]
      · ring
      · linarith


def fractionAt (L : K) (I : Interval K) (t : K) : K := L*I.worst t

theorem fraction_at_attained {L : K} (hL : 0 < L) {p : List (Step K)} {I : Interval K}
    (hc : checked (Profile.normalize L p) ⟨1,1⟩ = some I) (t : K) :
    ∃ d, PhysicalRuns L p L d ∧ |d-L*t| = fractionAt L I t := by
  obtain ⟨y,hy,he⟩ := checked_edge_worst hc t
  refine ⟨L*y, by simpa using denormalize_runs hL hy, ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos hL, he, fractionAt]

/-- Combine two one-sided slope caps. The product θ(1−θ) is at most 1/4. -/
theorem tent_cap {l u L θ W e : K} (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (ha : e ≤ W+(1-θ)*(L-l)) (hb : e ≤ W+θ*(u-L)) :
    e ≤ W+θ*(1-θ)*(u-l) := by
  calc
    e = θ*e+(1-θ)*e := by ring
    _ ≤ θ*(W+(1-θ)*(L-l))+(1-θ)*(W+θ*(u-L)) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hθ)
        (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h1))
    _ = W+θ*(1-θ)*(u-l) := by ring

theorem fraction_at_low {L t : K} (hL : 0 < L) (I : Interval K) :
    L*t-L*I.lo ≤ fractionAt L I t := by
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hL.le

theorem fraction_at_high {L t : K} (hL : 0 < L) (I : Interval K) :
    L*I.hi-L*t ≤ fractionAt L I t := by
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hL.le

/-- A fraction-of-actual-size target is not a fixed dimensional target.
Both exact endpoint-width errors are attained; the possible interior excess
is bounded by t(1-t) times the cell width. No endpoint-only maximum is assumed. -/
theorem fraction_cell_upper {l u t L d : K} (hl : 0 < l) (hlL : l ≤ L) (hLu : L ≤ u)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid)
    {A B : Interval K}
    (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A)
    (hb : checked (Profile.normalize u p) ⟨1,1⟩ = some B)
    (hr : PhysicalRuns L p L d) :
    |d-L*t| ≤ max (fractionAt l A t) (fractionAt u B t) + t*(1-t)*(u-l) := by
  have hL := hl.trans_le hlL
  have hu := hL.trans_le hLu
  obtain ⟨C,hc,hac⟩ := checked_width hl hlL p hp ha
  obtain ⟨B',hb',hcb⟩ := checked_width hL hLu p hp hc
  have e : B'=B := Option.some.inj (hb'.symm.trans hb)
  subst B'
  obtain ⟨hdlo,hdhi⟩ := fixed_bounds hL hc hr
  let W := max (fractionAt l A t) (fractionAt u B t)
  have al : l*t-l*A.lo ≤ W := (fraction_at_low hl A).trans (le_max_left _ _)
  have ah : l*A.hi-l*t ≤ W := (fraction_at_high hl A).trans (le_max_left _ _)
  have bl : u*t-u*B.lo ≤ W := (fraction_at_low hu B).trans (le_max_right _ _)
  have bh : u*B.hi-u*t ≤ W := (fraction_at_high hu B).trans (le_max_right _ _)
  have dlo1 := hac.1.1
  have dlo2 := hcb.1.2
  have dhi1 := hac.2.2
  have dhi2 := hcb.2.1
  have h1 : d-L*t ≤ W+(1-t)*(L-l) := by linarith [hdhi,dhi1,ah]
  have h2 : d-L*t ≤ W+t*(u-L) := by linarith [hdhi,dhi2,bh]
  have h3 : L*t-d ≤ W+t*(L-l) := by linarith [hdlo,dlo1,al]
  have h4 : L*t-d ≤ W+(1-t)*(u-L) := by linarith [hdlo,dlo2,bl]
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht1
  have ht'' : 1-t ≤ 1 := by linarith
  have hmid : L*t-d ≤ W+(1-t)*(1-(1-t))*(u-l) :=
    tent_cap (θ := 1-t) ht' ht'' (by convert h3 using 1; ring) h4
  have hlower : L*t-d ≤ W+t*(1-t)*(u-l) := by convert hmid using 1; ring
  have hupper : d-L*t ≤ W+t*(1-t)*(u-l) := tent_cap ht ht1 h1 h2
  exact abs_le.mpr ⟨by linarith [hlower], hupper⟩

theorem fixed_fraction_bound {L t : K} (hL : 0 < L) {p : List (Step K)} {I : Interval K}
    (hc : checked (Profile.normalize L p) ⟨1,1⟩ = some I)
    {d : K} (hr : PhysicalRuns L p L d) : |d-L*t| ≤ fractionAt L I t := by
  obtain ⟨hlo,hhi⟩ := fixed_bounds hL hc hr
  exact abs_le.mpr ⟨by linarith [fraction_at_low (t := t) hL I, hlo],
    by linarith [fraction_at_high (t := t) hL I, hhi]⟩

/-- Exact per-width worst fractional error is 1-Lipschitz across legal widths. -/
theorem fraction_at_pair {l u t : K} (hl : 0 < l) (hu : l ≤ u)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) {A B : Interval K} (hp : Pair l u A B) :
    |fractionAt u B t-fractionAt l A t| ≤ u-l := by
  have hu0 := hl.trans_le hu
  have htlo : 0 ≤ t*(u-l) := mul_nonneg ht (sub_nonneg.mpr hu)
  have hthi : t*(u-l) ≤ u-l := by
    simpa using mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr hu)
  have h1 := hp.1.1
  have h2 := hp.1.2
  have h3 := hp.2.1
  have h4 := hp.2.2
  have e1 : fractionAt l A t = max (l*t-l*A.lo) (l*A.hi-l*t) := by
    unfold fractionAt Interval.worst
    rw [mul_max_of_nonneg _ _ hl.le]
    congr 1 <;> ring
  have e2 : fractionAt u B t = max (u*t-u*B.lo) (u*B.hi-u*t) := by
    unfold fractionAt Interval.worst
    rw [mul_max_of_nonneg _ _ hu0.le]
    congr 1 <;> ring
  have a1 := fraction_at_low (t := t) hl A
  have a2 := fraction_at_high (t := t) hl A
  have b1 := fraction_at_low (t := t) hu0 B
  have b2 := fraction_at_high (t := t) hu0 B
  have hb : fractionAt u B t ≤ fractionAt l A t+(u-l) := by
    rw [e2]
    exact max_le (by linarith [a1,h1,hthi]) (by linarith [a2,h4,htlo])
  have ha : fractionAt l A t ≤ fractionAt u B t+(u-l) := by
    rw [e1]
    exact max_le (by linarith [b1,h2,htlo]) (by linarith [b2,h3,hthi])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

structure Bounds (K : Type*) where
  lower : K
  upper : K
  deriving DecidableEq, Repr

def cellBounds (l u : K) (A B : Interval K) (t : K) : Bounds K :=
  let W := max (fractionAt l A t) (fractionAt u B t)
  ⟨W,W+t*(1-t)*(u-l)⟩

def Bounds.join (a b : Bounds K) : Bounds K := ⟨max a.lower b.lower,max a.upper b.upper⟩

/-- Exact rational dyadic subdivision of one fixed-width band. All cells
recompute the same physical residual profile at their own endpoints. -/
def mesh (p : List (Step K)) (t : K) : ℕ → K → K → Option (Bounds K)
  | 0,l,u => do
    let A ← checked (Profile.normalize l p) ⟨1,1⟩
    let B ← checked (Profile.normalize u p) ⟨1,1⟩
    pure (cellBounds l u A B t)
  | n+1,l,u => do
    let m := (l+u)/2
    let A ← mesh p t n l m
    let B ← mesh p t n m u
    pure (A.join B)

theorem cell_spec {l u t : K} (hl : 0 < l) (hu : l ≤ u) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid) {A B : Interval K}
    (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A)
    (hb : checked (Profile.normalize u p) ⟨1,1⟩ = some B) :
    (∀ L d, l ≤ L → L ≤ u → PhysicalRuns L p L d → |d-L*t| ≤ (cellBounds l u A B t).upper) ∧
    (∃ L d, l ≤ L ∧ L ≤ u ∧ PhysicalRuns L p L d ∧ |d-L*t| = (cellBounds l u A B t).lower) := by
  constructor
  · intro L d h1 h2 hr
    exact fraction_cell_upper hl h1 h2 ht ht1 p hp ha hb hr
  · obtain ⟨a,har,hae⟩ := fraction_at_attained hl ha t
    obtain ⟨b,hbr,hbe⟩ := fraction_at_attained (hl.trans_le hu) hb t
    rcases le_total (fractionAt l A t) (fractionAt u B t) with h | h
    · exact ⟨u,b,hu,le_rfl,hbr,by simpa [cellBounds,max_eq_right h] using hbe⟩
    · exact ⟨l,a,le_rfl,hu,har,by simpa [cellBounds,max_eq_left h] using hae⟩

/-- A legal lower-width profile makes the mesh total at every finite depth. -/
theorem mesh_exists {l u : K} (hl : 0 < l) (hu : l ≤ u)
    (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid) (t : K) (n : ℕ)
    {A : Interval K} (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A) :
    ∃ B, mesh p t n l u = some B := by
  induction n generalizing l u A with
  | zero =>
    obtain ⟨B,hb,_⟩ := checked_width hl hu p hp ha
    exact ⟨cellBounds l u A B t,by simp [mesh,ha,hb]⟩
  | succ n ih =>
    let m := (l+u)/2
    have hlm : l ≤ m := by dsimp [m]; linarith
    have hmu : m ≤ u := by dsimp [m]; linarith
    obtain ⟨M,hm,_⟩ := checked_width hl hlm p hp ha
    obtain ⟨a,ha'⟩ := ih hl hlm ha
    obtain ⟨b,hb'⟩ := ih (hl.trans_le hlm) hmu hm
    exact ⟨a.join b, by simp [mesh,← show m=(l+u)/2 by rfl,ha',hb']⟩

/-- The lower enclosure is APPLIED at some legal width/error trajectory;
the upper encloses every trajectory. The gap shrinks geometrically. -/
theorem mesh_spec {l u t : K} (hl : 0 < l) (hu : l ≤ u) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (p : List (Step K)) (hp : ∀ s ∈ p, s.Valid) (n : ℕ)
    {z : Bounds K} (hc : mesh p t n l u = some z) :
    (∀ L d, l ≤ L → L ≤ u → PhysicalRuns L p L d → |d-L*t| ≤ z.upper) ∧
    (∃ L d, l ≤ L ∧ L ≤ u ∧ PhysicalRuns L p L d ∧ |d-L*t| = z.lower) ∧
    z.upper ≤ z.lower + t*(1-t)*(u-l)/(2:K)^n := by
  induction n generalizing l u z with
  | zero =>
    cases ha : checked (Profile.normalize l p) ⟨1,1⟩ with
    | none => simp [mesh,ha] at hc
    | some A =>
      cases hb : checked (Profile.normalize u p) ⟨1,1⟩ with
      | none => simp [mesh,ha,hb] at hc
      | some B =>
        have e : cellBounds l u A B t = z := by simpa [mesh,ha,hb] using hc
        subst z
        obtain ⟨h1,h2⟩ := cell_spec hl hu ht ht1 p hp ha hb
        exact ⟨h1,h2,by simp [cellBounds]⟩
  | succ n ih =>
    let m := (l+u)/2
    have hlm : l ≤ m := by dsimp [m]; linarith
    have hmu : m ≤ u := by dsimp [m]; linarith
    cases ha : mesh p t n l m with
    | none => simp [mesh,← show m=(l+u)/2 by rfl,ha] at hc
    | some A =>
      cases hb : mesh p t n m u with
      | none => simp [mesh,← show m=(l+u)/2 by rfl,ha,hb] at hc
      | some B =>
        have eq : A.join B = z := by
          simpa [mesh,← show m=(l+u)/2 by rfl,ha,hb] using hc
        subst z
        obtain ⟨sa,aa,ga⟩ := ih hl hlm ha
        obtain ⟨sb,ab,gb⟩ := ih (hl.trans_le hlm) hmu hb
        refine ⟨?_,?_,?_⟩
        · intro L d h1 h2 hr
          rcases le_total L m with h | h
          · exact (sa L d h1 h hr).trans (le_max_left _ _)
          · exact (sb L d h h2 hr).trans (le_max_right _ _)
        · rcases le_total A.lower B.lower with h | h
          · obtain ⟨L,d,h1,h2,hr,he⟩ := ab
            exact ⟨L,d,hlm.trans h1,h2,hr,by simpa [Bounds.join,max_eq_right h] using he⟩
          · obtain ⟨L,d,h1,h2,hr,he⟩ := aa
            exact ⟨L,d,h1,h2.trans hmu,hr,by simpa [Bounds.join,max_eq_left h] using he⟩
        · have e1 : m-l = (u-l)/2 := by dsimp [m]; ring
          have e2 : u-m = (u-l)/2 := by dsimp [m]; ring
          have e3 : t*(1-t)*((u-l)/2)/(2:K)^n = t*(1-t)*(u-l)/(2:K)^(n+1) := by
            rw [pow_succ]; ring
          rw [e1,e3] at ga
          rw [e2,e3] at gb
          change max A.upper B.upper ≤ max A.lower B.lower + _
          exact max_le (ga.trans (add_le_add (le_max_left _ _) le_rfl))
            (gb.trans (add_le_add (le_max_right _ _) le_rfl))

theorem mesh_quarter_gap {l u t : K} (hu : l ≤ u)
    (n : ℕ) {z : Bounds K} (h : z.upper ≤ z.lower+t*(1-t)*(u-l)/(2:K)^n) :
    z.upper ≤ z.lower+(u-l)/(4*(2:K)^n) := by
  have hq : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have hh := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hu)
  have ha := div_le_div_of_nonneg_right hh (show (0:K) ≤ 2^n by positivity)
  have e : (1/4:K)*(u-l)/2^n = (u-l)/(4*2^n) := by ring
  rw [e] at ha
  linarith

end Ordered

noncomputable def Bounds.toReal (b : Bounds ℚ) : Bounds ℝ := ⟨b.lower,b.upper⟩

theorem profile_valid_toReal {p : List (Step ℚ)} (hp : ∀ s ∈ p, s.Valid) :
    ∀ s ∈ p.map Step.toReal, s.Valid := by
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact (Profile.valid_toReal q).mpr (hp q hq)

theorem checked_at_toReal (p : List (Step ℚ)) (L : ℚ) :
    (checked (Profile.normalize L p) ⟨1,1⟩).map Interval.toReal =
      checked (Profile.normalize (L:ℝ) (p.map Step.toReal)) ⟨1,1⟩ := by
  have h := Profile.checked_toReal (Profile.normalize L p) ⟨1,1⟩
  rw [Profile.normalize_toReal] at h
  simpa [Interval.toReal] using h

theorem fraction_at_toReal (L t : ℚ) (I : Interval ℚ) :
    fractionAt (L:ℝ) I.toReal (t:ℝ) = (↑(fractionAt L I t : ℚ) : ℝ) := by
  simp [fractionAt,Interval.worst_toReal]

theorem cell_toReal (l u t : ℚ) (A B : Interval ℚ) :
    (cellBounds l u A B t).toReal = cellBounds (l:ℝ) (u:ℝ) A.toReal B.toReal (t:ℝ) := by
  simp [cellBounds,Bounds.toReal,fraction_at_toReal,Rat.cast_max]

theorem join_toReal (a b : Bounds ℚ) :
    (a.join b).toReal = a.toReal.join b.toReal := by
  simp [Bounds.join,Bounds.toReal,Rat.cast_max]

theorem mesh_toReal (p : List (Step ℚ)) (t : ℚ) (n : ℕ) (l u : ℚ) :
    (mesh p t n l u).map Bounds.toReal =
      mesh (p.map Step.toReal) (t:ℝ) n (l:ℝ) (u:ℝ) := by
  induction n generalizing l u with
  | zero =>
    simp only [mesh,← checked_at_toReal p l,← checked_at_toReal p u]
    cases checked (Profile.normalize l p) ⟨1,1⟩ <;>
      cases checked (Profile.normalize u p) ⟨1,1⟩ <;>
      simp [cell_toReal]
  | succ n ih =>
    have hmid : (↑((l+u)/2 : ℚ) : ℝ) = ((l:ℝ)+(u:ℝ))/2 := by push_cast; ring
    simp only [mesh,← hmid,← ih l ((l+u)/2),← ih ((l+u)/2) u]
    cases mesh p t n l ((l+u)/2) <;>
      cases mesh p t n ((l+u)/2) u <;> simp [join_toReal]

theorem distance_worst_toReal (l u t : ℚ) (A B : Interval ℚ) :
    distanceWorst (l:ℝ) (u:ℝ) A.toReal B.toReal (t:ℝ) =
      (↑(distanceWorst l u A B t : ℚ) : ℝ) := by
  simp [distanceWorst,Interval.toReal,Rat.cast_max]

/-- Exact rational endpoint certificate, including a *real* attaining
trajectory. The old rectangular width enclosure need not be sharp. -/
theorem rational_distance_exact {p : List (Step ℚ)} {l u t : ℚ} {A B : Interval ℚ}
    (hl : 0 < l) (hu : l ≤ u) (hp : ∀ s ∈ p, s.Valid)
    (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A)
    (hb : checked (Profile.normalize u p) ⟨1,1⟩ = some B) :
    (∀ L d : ℝ, (l:ℝ) ≤ L → L ≤ (u:ℝ) → PhysicalRuns L (p.map Step.toReal) L d →
       |d-(t:ℝ)| ≤ (↑(distanceWorst l u A B t : ℚ) : ℝ)) ∧
    ∃ L d : ℝ, (l:ℝ) ≤ L ∧ L ≤ (u:ℝ) ∧ PhysicalRuns L (p.map Step.toReal) L d ∧
       |d-(t:ℝ)| = (↑(distanceWorst l u A B t : ℚ) : ℝ) := by
  have a := checked_at_toReal p l
  have b := checked_at_toReal p u
  rw [ha] at a; rw [hb] at b
  have h := distance_exact (K := ℝ) (l := (l:ℝ)) (u := (u:ℝ))
    (by exact_mod_cast hl) (by exact_mod_cast hu) (p.map Step.toReal) (profile_valid_toReal hp)
    (by simpa using a.symm) (by simpa using b.symm) (t:ℝ)
  simpa [distance_worst_toReal] using h

/-- Verified real trajectory enclosure and attained lower bound from an exact
rational mesh. Its error gap has the same geometric bound over the reals. -/
theorem rational_mesh_spec {p : List (Step ℚ)} {l u t : ℚ} {z : Bounds ℚ}
    (hl : 0 < l) (hu : l ≤ u) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : ∀ s ∈ p, s.Valid)
    (n : ℕ) (hc : mesh p t n l u = some z) :
    (∀ L d : ℝ, (l:ℝ) ≤ L → L ≤ (u:ℝ) → PhysicalRuns L (p.map Step.toReal) L d →
        |d-L*(t:ℝ)| ≤ (z.upper:ℝ)) ∧
    (∃ L d : ℝ, (l:ℝ) ≤ L ∧ L ≤ (u:ℝ) ∧ PhysicalRuns L (p.map Step.toReal) L d ∧
        |d-L*(t:ℝ)| = (z.lower:ℝ)) ∧
    (z.upper:ℝ) ≤ (z.lower:ℝ)+(t:ℝ)*(1-(t:ℝ))*((u:ℝ)-(l:ℝ))/2^n := by
  have h := mesh_toReal p t n l u
  rw [hc] at h
  have h' := mesh_spec (K := ℝ) (l := (l:ℝ)) (u := (u:ℝ)) (t := (t:ℝ))
    (by exact_mod_cast hl) (by exact_mod_cast hu) (by exact_mod_cast ht) (by exact_mod_cast ht1)
    (p.map Step.toReal) (profile_valid_toReal hp) n (by simpa using h.symm)
  exact h'


/-- For real trajectories the geometric mesh solves the robustness predicate
exactly: it holds iff every attained mesh lower bound is within tolerance.
Finite refinement may be inconclusive exactly at the threshold. -/
theorem fraction_acceptance_iff {l u t tol : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (p : List (Step ℝ)) (hp : ∀ s ∈ p, s.Valid)
    {A : Interval ℝ} (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A) :
    (∀ L d, l ≤ L → L ≤ u → PhysicalRuns L p L d → |d-L*t| ≤ tol) ↔
      ∀ n z, mesh p t n l u = some z → z.lower ≤ tol := by
  constructor
  · intro h n z hz
    obtain ⟨L,d,h1,h2,hr,he⟩ := (mesh_spec hl hu ht ht1 p hp n hz).2.1
    rw [← he]
    exact h L d h1 h2 hr
  · intro h L d h1 h2 hr
    by_contra hno
    have hbad : tol < |d-L*t| := lt_of_not_ge hno
    let G := t*(1-t)*(u-l)
    have hG : 0 ≤ G := by unfold G; positivity
    have hpG : 0 < G+1 := by linarith
    have hdiff : 0 < |d-L*t|-tol := sub_pos.mpr hbad
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hdiff hpG)
        (show (1/2 : ℝ) < 1 by norm_num)
    have hn' := (lt_div_iff₀ hpG).mp hn
    have hn0 : 0 < (1/2 : ℝ)^n := by positivity
    have hsmall : G/(2:ℝ)^n < |d-L*t|-tol := by
      rw [show G/(2:ℝ)^n = (1/2:ℝ)^n*G by rw [div_pow,one_pow]; ring]
      nlinarith
    obtain ⟨z,hz⟩ := mesh_exists hl hu p hp t n ha
    obtain ⟨hs,_,hg⟩ := mesh_spec hl hu ht ht1 p hp n hz
    have hlow := h n z hz
    have hactual := hs L d h1 h2 hr
    change z.upper ≤ z.lower+G/(2:ℝ)^n at hg
    linarith

/-- The exact worst fractional error exists over the compact band. This is
an attaining physical trajectory in the declared model, not a manufactured
sample. -/
noncomputable def fractionAtWidth (p : List (Step ℝ)) (t L : ℝ) : ℝ :=
  ((checked (Profile.normalize L p) ⟨1,1⟩).map (fun I => fractionAt L I t)).getD 0

theorem fraction_at_width_checked {p : List (Step ℝ)} {L t : ℝ} {I : Interval ℝ}
    (hc : checked (Profile.normalize L p) ⟨1,1⟩ = some I) :
    fractionAtWidth p t L = fractionAt L I t := by
  simp [fractionAtWidth,hc]

theorem fraction_width_lipschitz {l u t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (p : List (Step ℝ)) (hp : ∀ s ∈ p, s.Valid) {A : Interval ℝ}
    (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A) :
    LipschitzOnWith 1 (fractionAtWidth p t) (Set.Icc l u) := by
  have ordered (x y : ℝ) (hx : l ≤ x) (hy : x ≤ y) :
      |fractionAtWidth p t y-fractionAtWidth p t x| ≤ y-x := by
    obtain ⟨X,hX,_⟩ := checked_width hl hx p hp ha
    obtain ⟨Y,hY,hpair⟩ := checked_width (hl.trans_le hx) hy p hp hX
    rw [fraction_at_width_checked hY,fraction_at_width_checked hX]
    exact fraction_at_pair (hl.trans_le hx) hy ht ht1 hpair
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change l ≤ x ∧ x ≤ u at hx
  change l ≤ y ∧ y ≤ u at hy
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with h | h
  · rw [abs_sub_comm (fractionAtWidth p t x) (fractionAtWidth p t y),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered x y hx.1 h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered y x hy.1 h

theorem fraction_max_attained {l u t : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (p : List (Step ℝ)) (hp : ∀ s ∈ p, s.Valid)
    {A : Interval ℝ} (ha : checked (Profile.normalize l p) ⟨1,1⟩ = some A) :
    ∃ L d, l ≤ L ∧ L ≤ u ∧ PhysicalRuns L p L d ∧
      ∀ W e, l ≤ W → W ≤ u → PhysicalRuns W p W e → |e-W*t| ≤ |d-L*t| := by
  have hcont : ContinuousOn (fractionAtWidth p t) (Set.Icc l u) :=
    (fraction_width_lipschitz hl ht ht1 p hp ha).continuousOn
  obtain ⟨L,hL,hmax⟩ := (isCompact_Icc : IsCompact (Set.Icc l u)).exists_isMaxOn
    ⟨l,le_rfl,hu⟩ hcont
  obtain ⟨I,hI,_⟩ := checked_width hl hL.1 p hp ha
  obtain ⟨d,hr,he⟩ := fraction_at_attained (hl.trans_le hL.1) hI t
  refine ⟨L,d,hL.1,hL.2,hr,?_⟩
  intro W e hw hw' hr'
  obtain ⟨J,hJ,_⟩ := checked_width hl hw p hp ha
  have h := fixed_fraction_bound (t := t) (hl.trans_le hw) hJ hr'
  have hmax' : fractionAtWidth p t W ≤ fractionAtWidth p t L :=
    hmax (show W ∈ Set.Icc l u from ⟨hw,hw'⟩)
  rw [fraction_at_width_checked hJ,fraction_at_width_checked hI] at hmax'
  rw [he]
  exact h.trans hmax'

end Fujimoto.Calibration.Width
end
