module

public import FujimotoOrigami.ReferenceMarks

/-! Nonuniform residual profiles and one fixed but uncertain positive strip length.
The accepted normalized interval is sharp for its own residual box. Width transfer
using the lower and upper length bounds separately is conservative. -/
@[expose] public section
namespace Fujimoto.Calibration.Profile

structure Step (K : Type*) where
  op : Op
  error : K
  deriving DecidableEq, Repr

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Step.Valid (s : Step K) : Prop := 0 ≤ s.error ∧ (s.op = .flip → s.error = 0)
instance (s : Step K) : Decidable s.Valid := by unfold Step.Valid; infer_instance
def Step.allowance (s : Step K) : K := s.op.allowance s.error s.error
def Step.advance (s : Step K) (I : Interval K) : Interval K := I.step s.op s.error s.error

def checked : List (Step K) → Interval K → Option (Interval K)
  | [], I => if I.Valid then some I else none
  | s :: p, I => if I.Valid ∧ s.Valid then checked p (s.advance I) else none

inductive Runs : List (Step K) → K → K → Prop
  | nil (x : K) : Runs [] x x
  | cons {s p x y z} (h : |y - s.op.eval x| ≤ s.allowance)
      (ht : Runs p y z) : Runs (s :: p) x z

theorem checked_sound {p : List (Step K)} {I J : Interval K} {x y : K}
    (hc : checked p I = some J) (hx : I.Contains x) (hr : Runs p x y) :
    J.Valid ∧ J.Contains y := by
  induction p generalizing I x y with
  | nil =>
    simp only [checked] at hc
    split_ifs at hc with hv
    · cases hc; cases hr; exact ⟨hv, hx⟩
  | cons s p ih =>
    simp only [checked] at hc
    split_ifs at hc with hv
    · cases hr with
      | cons hstep htail => exact ih hc (Interval.step_contains hv.1 hx hstep) htail

theorem step_endpoints (s : Step K) (I : Interval K) (hv : s.Valid) :
    (|(s.advance I).lo - s.op.eval I.lo| ≤ s.allowance ∨
     |(s.advance I).lo - s.op.eval I.hi| ≤ s.allowance) ∧
    (|(s.advance I).hi - s.op.eval I.lo| ≤ s.allowance ∨
     |(s.advance I).hi - s.op.eval I.hi| ≤ s.allowance) := by
  have hm (a : K) : |(a - s.error) - a| ≤ s.error := by
    rw [show (a - s.error) - a = -s.error by ring, abs_neg, abs_of_nonneg hv.1]
  have hp (a : K) : |(a + s.error) - a| ≤ s.error := by
    rw [show (a + s.error) - a = s.error by ring, abs_of_nonneg hv.1]
  rcases s with ⟨op, err⟩
  cases op with
  | half =>
    exact ⟨Or.inl (by simpa [Step.advance, Step.allowance, Interval.step, Op.allowance] using hm (Op.half.eval I.lo)),
      Or.inr (by simpa [Step.advance, Step.allowance, Interval.step, Op.allowance] using hp (Op.half.eval I.hi))⟩
  | near =>
    exact ⟨Or.inl (by simpa [Step.advance, Step.allowance, Interval.step, Op.allowance] using hm (Op.near.eval I.lo)),
      Or.inr (by simpa [Step.advance, Step.allowance, Interval.step, Op.allowance] using hp (Op.near.eval I.hi))⟩
  | far =>
    exact ⟨Or.inr (by simpa [Step.advance, Step.allowance, Interval.step, Op.allowance] using hm (Op.far.eval I.hi)),
      Or.inl (by simpa [Step.advance, Step.allowance, Interval.step, Op.allowance] using hp (Op.far.eval I.lo))⟩
  | flip =>
    exact ⟨Or.inr (by simp [Step.advance, Step.allowance, Interval.step, Op.allowance]),
      Or.inl (by simp [Step.advance, Step.allowance, Interval.step, Op.allowance])⟩

/-- Both extremes admit paths from initial endpoints. -/
theorem checked_endpoints {p : List (Step K)} {I J : Interval K}
    (hc : checked p I = some J) :
    (Runs p I.lo J.lo ∨ Runs p I.hi J.lo) ∧
    (Runs p I.lo J.hi ∨ Runs p I.hi J.hi) := by
  induction p generalizing I with
  | nil =>
    simp only [checked] at hc
    split_ifs at hc
    · cases hc; exact ⟨Or.inl (.nil _), Or.inr (.nil _)⟩
  | cons s p ih =>
    simp only [checked] at hc
    split_ifs at hc with hv
    · obtain ⟨hl, hh⟩ := step_endpoints s I hv.2
      have lift (a : K) (h : Runs p (s.advance I).lo a ∨ Runs p (s.advance I).hi a) :
          Runs (s :: p) I.lo a ∨ Runs (s :: p) I.hi a := by
        rcases h with h | h
        · rcases hl with hl | hl
          · exact Or.inl (.cons hl h)
          · exact Or.inr (.cons hl h)
        · rcases hh with hh | hh
          · exact Or.inl (.cons hh h)
          · exact Or.inr (.cons hh h)
      exact ⟨lift _ (ih hc).1, lift _ (ih hc).2⟩

theorem checked_edge_worst {p : List (Step K)} {J : Interval K}
    (hc : checked p ⟨1, 1⟩ = some J) (t : K) :
    ∃ y, Runs p 1 y ∧ |y - t| = J.worst t := by
  obtain ⟨hl, hh⟩ := checked_endpoints hc
  have hlow : Runs p 1 J.lo := hl.elim id id
  have hhigh : Runs p 1 J.hi := hh.elim id id
  have hj := (checked_sound hc ⟨le_rfl, le_rfl⟩ hlow).1.2.1
  rcases le_total (t - J.lo) (J.hi - t) with h | h
  · refine ⟨J.hi, hhigh, ?_⟩
    rw [Interval.worst, max_eq_right h, abs_of_nonneg]
    linarith
  · refine ⟨J.lo, hlow, ?_⟩
    rw [Interval.worst, max_eq_left h, abs_of_nonpos]
    · ring
    · linarith

def uniform (εh εd : K) (w : List Op) : List (Step K) :=
  w.map fun s => ⟨s, s.allowance εh εd⟩

omit [IsStrictOrderedRing K] in
/-- Compatibility with the already audited uniform interval evaluator. -/
theorem checked_uniform (εh εd : K) (hh : 0 ≤ εh) (hd : 0 ≤ εd)
    (w : List Op) (I : Interval K) :
    checked (uniform εh εd w) I = Interval.checked εh εd w I := by
  induction w generalizing I with
  | nil => simp [uniform, checked, Interval.checked, hh, hd]
  | cons s w ih =>
    have hs : (⟨s, s.allowance εh εd⟩ : Step K).Valid := by
      cases s <;> simp [Step.Valid, Op.allowance, hh, hd]
    have he : (⟨s, s.allowance εh εd⟩ : Step K).advance I = I.step s εh εd := by
      cases s <;> rfl
    simp only [uniform, List.map_cons, checked, Interval.checked, hh, hd, and_self, and_true, hs, he]
    split_ifs
    · exact ih _
    · rfl

def normalize (L : K) (p : List (Step K)) : List (Step K) :=
  p.map fun s => ⟨s.op, s.error / L⟩

theorem normalize_residual_iff (L δ x y : K) (s : Op) (hL : 0 < L) :
    |L * y - L * s.eval x| ≤ δ ↔ |y - s.eval x| ≤ δ / L := by
  rw [← mul_sub, abs_mul, abs_of_pos hL, le_div_iff₀ hL, mul_comm L]

theorem normalize_runs_mono {l L : K} (hl : 0 < l) (hL : l ≤ L)
    (p : List (Step K)) (hp : ∀ s ∈ p, 0 ≤ s.error) {x y : K}
    (hr : Runs (normalize L p) x y) : Runs (normalize l p) x y := by
  induction p generalizing x y with
  | nil => simpa [normalize] using hr
  | cons s p ih =>
    simp only [normalize, List.map_cons] at hr ⊢
    cases hr with
    | cons hstep htail =>
      apply Runs.cons _ (ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)) htail)
      apply hstep.trans
      have he : s.error / L ≤ s.error / l :=
        div_le_div_of_nonneg_left (hp s (List.mem_cons_self ..)) hl hL
      cases s with
      | mk op err =>
        cases op with
        | half | near | far => exact he
        | flip => exact le_rfl

def fractionBound (u : K) (I : Interval K) (t : K) : K := u * I.worst t

theorem fraction_bound {l L u x t : K} {I : Interval K}
    (hl : 0 < l) (hL : l ≤ L) (hu : L ≤ u) (hx : I.Contains x) :
    |L * x - L * t| ≤ fractionBound u I t := by
  have hp : 0 < L := hl.trans_le hL
  rw [← mul_sub, abs_mul, abs_of_pos hp, fractionBound]
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (Interval.worst_bound hx) (hp.le.trans hu))

def distanceBox (l u : K) (I : Interval K) : Interval K := ⟨l * I.lo, u * I.hi⟩

theorem distance_contains {l L u x : K} {I : Interval K}
    (hl : 0 < l) (hL : l ≤ L) (hu : L ≤ u) (hv : I.Valid) (hx : I.Contains x) :
    (distanceBox l u I).Contains (L * x) := by
  have hp : 0 ≤ L := hl.le.trans hL
  have hhi : 0 ≤ I.hi := hv.1.trans hv.2.1
  exact ⟨(mul_le_mul_of_nonneg_right hL hv.1).trans (mul_le_mul_of_nonneg_left hx.1 hp),
    (mul_le_mul_of_nonneg_left hx.2 hp).trans (mul_le_mul_of_nonneg_right hu hhi)⟩

/-- Source normalized map transported by one exact scale, not unequal rectangular sides. -/
def physicalEval (L : K) (s : Op) (d : K) : K := L * s.eval (d / L)

inductive PhysicalRuns (L : K) : List (Step K) → K → K → Prop
  | nil (d : K) : PhysicalRuns L [] d d
  | cons {s p d e f} (h : |e - physicalEval L s.op d| ≤ s.allowance)
      (ht : PhysicalRuns L p e f) : PhysicalRuns L (s :: p) d f

theorem physical_runs_normalize {L : K} (hL : 0 < L)
    {p : List (Step K)} {d e : K} (hr : PhysicalRuns L p d e) :
    Runs (normalize L p) (d / L) (e / L) := by
  induction hr with
  | nil d => exact .nil _
  | @cons s p d e f hstep htail ih =>
    simp only [normalize, List.map_cons]
    apply Runs.cons _ ih
    have h : |e / L - s.op.eval (d / L)| ≤ s.allowance / L := by
      apply (normalize_residual_iff L s.allowance (d/L) (e/L) s.op hL).mp
      simpa [physicalEval, mul_div_cancel₀, hL.ne'] using hstep
    cases s with
    | mk op err => cases op <;> simpa [Step.allowance, Op.allowance] using h

theorem nominal_width_floor {l u d x : K} (hl : 0 < l) (hu : l ≤ u) :
    d * (u-l) / (u+l) ≤ (distanceBox l u ⟨x,x⟩).worst d := by
  have hu0 : 0 ≤ u := hl.le.trans hu
  let E := max (d-l*x) (u*x-d)
  have h1 : d-l*x ≤ E := le_max_left _ _
  have h2 : u*x-d ≤ E := le_max_right _ _
  change d * (u-l) / (u+l) ≤ E
  apply (div_le_iff₀ (show 0 < u+l by positivity)).mpr
  have a := mul_le_mul_of_nonneg_left h1 hu0
  have b := mul_le_mul_of_nonneg_left h2 hl.le
  nlinarith

theorem nominal_width_floor_attains {l u d : K} (hl : 0 < l) (hu : l ≤ u) :
    (distanceBox l u ⟨2*d/(u+l),2*d/(u+l)⟩).worst d = d * (u-l) / (u+l) := by
  have h : u + l ≠ 0 := by have := hl.trans_le hu; positivity
  change max (d-l*(2*d/(u+l))) (u*(2*d/(u+l))-d) = _
  have ha : d-l*(2*d/(u+l)) = d*(u-l)/(u+l) := by field_simp; ring
  have hb : u*(2*d/(u+l))-d = d*(u-l)/(u+l) := by field_simp; ring
  rw [ha, hb, max_self]

theorem nominal_width_unavoidable {l u d x tol : K} (hl : 0 < l) (hu : l ≤ u)
    (h : ∀ L, l ≤ L → L ≤ u → |L*x-d| ≤ tol) :
    d * (u-l) / (u+l) ≤ tol := by
  have h1 := (abs_le.mp (h l le_rfl hu)).1
  have h2 := (abs_le.mp (h u hu le_rfl)).2
  apply (nominal_width_floor (x := x) (d := d) hl hu).trans
  change max (d-l*x) (u*x-d) ≤ tol
  exact max_le (by linarith) h2

end Ordered

noncomputable def Step.toReal (s : Step ℚ) : Step ℝ := ⟨s.op, s.error⟩

theorem valid_toReal (s : Step ℚ) : s.toReal.Valid ↔ s.Valid := by simp [Step.Valid, Step.toReal]

theorem advance_toReal (s : Step ℚ) (I : Interval ℚ) :
    (s.advance I).toReal = s.toReal.advance I.toReal := by
  exact Interval.step_toReal I s.op s.error s.error

theorem checked_toReal (p : List (Step ℚ)) (I : Interval ℚ) :
    (checked p I).map Interval.toReal = checked (p.map Step.toReal) I.toReal := by
  induction p generalizing I with
  | nil => simp only [checked, List.map_nil, Interval.valid_toReal]; split_ifs <;> rfl
  | cons s p ih =>
    simp only [List.map_cons, checked, Interval.valid_toReal, valid_toReal]
    split_ifs
    · rw [← advance_toReal, ih]
    · rfl

theorem normalize_toReal (L : ℚ) (p : List (Step ℚ)) :
    (normalize L p).map Step.toReal = normalize (L : ℝ) (p.map Step.toReal) := by
  simp [normalize, List.map_map, Function.comp_def, Step.toReal]

theorem rational_interval_real {p : List (Step ℚ)} {l : ℚ} {J : Interval ℚ}
    (hc : checked (normalize l p) ⟨1, 1⟩ = some J)
    (hl : 0 < l) {L y : ℝ} (hL : (l : ℝ) ≤ L)
    (hp : ∀ s ∈ p.map Step.toReal, 0 ≤ s.error)
    (hr : Runs (normalize L (p.map Step.toReal)) 1 y) :
    J.toReal.Valid ∧ J.toReal.Contains y := by
  have h := checked_toReal (normalize l p) ⟨1, 1⟩
  rw [hc, normalize_toReal] at h
  have hc' : checked (normalize (l : ℝ) (p.map Step.toReal)) ⟨1, 1⟩ = some J.toReal := by
    simpa [Interval.toReal] using h.symm
  exact checked_sound hc' ⟨le_rfl, le_rfl⟩
    (normalize_runs_mono (by exact_mod_cast hl) hL (p.map Step.toReal) hp hr)

theorem rational_fraction_certificate_real {p : List (Step ℚ)} {l u t tol : ℚ}
    {J : Interval ℚ} (hc : checked (normalize l p) ⟨1, 1⟩ = some J)
    (hl : 0 < l) (htol : fractionBound u J t ≤ tol) {L y : ℝ}
    (hL : (l : ℝ) ≤ L) (hu : L ≤ (u : ℝ))
    (hp : ∀ s ∈ p.map Step.toReal, 0 ≤ s.error)
    (hr : Runs (normalize L (p.map Step.toReal)) 1 y) :
    |L * y - L * (t : ℝ)| ≤ (tol : ℝ) := by
  have hj := rational_interval_real hc hl hL hp hr
  have hb := fraction_bound (by exact_mod_cast hl) hL hu hj.2 (t := (t : ℝ))
  have h := (Rat.cast_le (K := ℝ)).mpr htol
  rw [fractionBound] at h
  push_cast at h
  rw [← Interval.worst_toReal] at h
  exact hb.trans h

theorem rational_distance_certificate_real {p : List (Step ℚ)} {l u d tol : ℚ}
    {J : Interval ℚ} (hc : checked (normalize l p) ⟨1, 1⟩ = some J)
    (hl : 0 < l) (htol : (distanceBox l u J).worst d ≤ tol)
    {L y : ℝ} (hL : (l : ℝ) ≤ L) (hu : L ≤ (u : ℝ))
    (hp : ∀ s ∈ p.map Step.toReal, 0 ≤ s.error)
    (hr : Runs (normalize L (p.map Step.toReal)) 1 y) :
    |L * y - (d : ℝ)| ≤ (tol : ℝ) := by
  have hj := rational_interval_real hc hl hL hp hr
  have hb := Interval.worst_bound (target := (d : ℝ))
    (distance_contains (by exact_mod_cast hl) hL hu hj.1 hj.2)
  have hbox : (distanceBox l u J).toReal = distanceBox (l : ℝ) (u : ℝ) J.toReal := by
    simp [distanceBox, Interval.toReal]
  have h := (Rat.cast_le (K := ℝ)).mpr htol
  rw [← Interval.worst_toReal, hbox] at h
  exact hb.trans h

theorem rational_physical_fraction {p : List (Step ℚ)} {l u t tol : ℚ}
    {J : Interval ℚ} (hc : checked (normalize l p) ⟨1,1⟩ = some J)
    (hl : 0 < l) (htol : fractionBound u J t ≤ tol) {L d : ℝ}
    (hL : (l : ℝ) ≤ L) (hu : L ≤ (u : ℝ))
    (hp : ∀ s ∈ p.map Step.toReal, 0 ≤ s.error)
    (hr : PhysicalRuns L (p.map Step.toReal) L d) :
    |d - L * (t : ℝ)| ≤ (tol : ℝ) := by
  have hpos : 0 < L := (show (0 : ℝ) < (l : ℝ) by exact_mod_cast hl).trans_le hL
  have h := physical_runs_normalize hpos hr
  rw [div_self hpos.ne'] at h
  have hb := rational_fraction_certificate_real hc hl htol hL hu hp h
  rwa [mul_div_cancel₀ _ hpos.ne'] at hb

theorem rational_physical_distance {p : List (Step ℚ)} {l u target tol : ℚ}
    {J : Interval ℚ} (hc : checked (normalize l p) ⟨1,1⟩ = some J)
    (hl : 0 < l) (htol : (distanceBox l u J).worst target ≤ tol) {L d : ℝ}
    (hL : (l : ℝ) ≤ L) (hu : L ≤ (u : ℝ))
    (hp : ∀ s ∈ p.map Step.toReal, 0 ≤ s.error)
    (hr : PhysicalRuns L (p.map Step.toReal) L d) :
    |d - (target : ℝ)| ≤ (tol : ℝ) := by
  have hpos : 0 < L := (show (0 : ℝ) < (l : ℝ) by exact_mod_cast hl).trans_le hL
  have h := physical_runs_normalize hpos hr
  rw [div_self hpos.ne'] at h
  have hb := rational_distance_certificate_real hc hl htol hL hu hp h
  rwa [mul_div_cancel₀ _ hpos.ne'] at hb

end Fujimoto.Calibration.Profile
end
