module

public import FujimotoOrigami.ManufacturingCalibration
public import FujimotoOrigami.CalibrationProfiles

/-! Further calibration foundations: signed shared-mark sharpness, the
literal unequal-rectangle transfer geometry and angular uncertainty. These
are conditional mathematical results, not a general shared-mark optimizer
or validation of physical crease execution. -/

@[expose] public section
namespace Fujimoto.Calibration.Geometry
section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A structural midpoint node reuses its input values and its residual.
The error is exactly the same linear recursion as the envelope, before
absolute values. -/
theorem mark_signed_error (m : Mark) (η : Mark → K) (x z : K) :
    markPerturbed z η m-m.eval x = markEnvelope (z-x) η m := by
  induction m with
  | zero => simp [markPerturbed,Mark.eval,markEnvelope]
  | one => simp [markPerturbed,Mark.eval,markEnvelope]
  | guess => rfl
  | mid a b ha hb =>
    simp only [markPerturbed,Mark.eval,markEnvelope]
    linarith

theorem mark_envelope_nonneg (m : Mark) (E : K) (ε : Mark → K)
    (hE : 0 ≤ E) (hε : ∀ s, 0 ≤ ε s) : 0 ≤ markEnvelope E ε m := by
  induction m with
  | zero | one => simp [markEnvelope]
  | guess => exact hE
  | mid a b ha hb =>
    exact add_nonneg (div_nonneg (add_nonneg ha hb) (by norm_num)) (hε _)

/-- The nonnegative aligned-residual trajectory attains the algebraic
envelope, including repeated shared inputs. Legal-domain hypotheses remain
necessary for a physical interpretation. -/
theorem mark_aligned_sharp (m : Mark) (x E : K) (ε : Mark → K)
    (hE : 0 ≤ E) (hε : ∀ s, 0 ≤ ε s) :
    |markPerturbed (x+E) ε m-m.eval x| = markEnvelope E ε m := by
  rw [mark_signed_error,show x+E-x=E by ring,abs_of_nonneg (mark_envelope_nonneg m E ε hE hε)]

/-- Checking all literal crease nodes suffices for their normalized domains
under the original arbitrary-residual tree model. No crease count is inferred
from tree depth or from this domain test. -/
theorem mark_creases_legal (m : Mark) (η ε : Mark → K) (x z E : K)
    (hstart : |z-x| ≤ E) (herr : ∀ s, |η s| ≤ ε s)
    (hbox : ∀ s ∈ m.creases, 0 ≤ s.eval x-markEnvelope E ε s ∧
      s.eval x+markEnvelope E ε s ≤ 1) :
    ∀ s ∈ m.creases, 0 ≤ markPerturbed z η s ∧ markPerturbed z η s ≤ 1 := by
  intro s hs
  obtain ⟨hlo,hhi⟩ := hbox s hs
  obtain ⟨h1,h2⟩ := abs_le.mp (mark_bound s η ε x z E hstart herr)
  exact ⟨by linarith,by linarith⟩

/-- The 45-degree line through the top-left corner is the exact
crease for copying a positive depth from the left edge to the top edge.
For the physical edge interpretation require d ≤ min w h. -/
theorem rectangle_copy_crease {h d x y : K} (hd : 0 < d) :
    OnCrease (0,h-d) (d,h) (x,y) ↔ x+y=h := by
  simp only [OnCrease,d2]
  constructor
  · intro hp
    have he : (2*d)*(x+y-h)=0 := by linear_combination hp
    have hd' : 2*d ≠ 0 := by positivity
    have h0 := (mul_eq_zero.mp he).resolve_left hd'
    linarith
  · intro hp
    linear_combination (2*d)*hp

/-- A depth d from the top of a w×h rectangle is copied at equal physical
distance d onto the top edge by a 45-degree transfer. The diagonal A--F
meets B--E at this point; d must fit on both edges for that interpretation. -/
def rectanglePoint (w h d : K) : K × K := (w*d/(w+d),h*w/(w+d))

theorem rectangle_transfer (w h d : K) (hw : 0 < w) (_hh : 0 < h) (hd : 0 ≤ d) :
    OnLine (0,h) (w,0) (rectanglePoint w h d) ∧
    OnLine (0,0) (d,h) (rectanglePoint w h d) := by
  have hden : w+d ≠ 0 := by positivity
  constructor <;> (simp only [rectanglePoint,OnLine]; field_simp [hden]; ring)

/-- There is exactly one intersection for positive sides and nonnegative
copied depth, so the formula specifies the literal construction. -/
theorem rectangle_transfer_unique {w h d : K} (hw : 0 < w) (hh : 0 < h)
    (hd : 0 ≤ d) {P : K × K}
    (h1 : OnLine (0,h) (w,0) P) (h2 : OnLine (0,0) (d,h) P) :
    P = rectanglePoint w h d := by
  have hden : w+d ≠ 0 := by positivity
  simp only [OnLine] at h1 h2
  have hs : h*P.1+w*P.2=h*w := by linear_combination -h1
  have hp : h*P.1=d*P.2 := by linear_combination h2
  have hy : (w+d)*P.2=h*w := by linear_combination hs-hp
  ext
  · change P.1 = w*d/(w+d)
    apply (eq_div_iff hden).mpr
    apply mul_left_cancel₀ hh.ne'
    linear_combination (w+d)*hp+d*hy
  · change P.2 = h*w/(w+d)
    exact (eq_div_iff hden).mpr (by linear_combination hy)

theorem rectangle_point_inside (w h d : K) (hw : 0 < w) (hh : 0 < h) (hd : 0 ≤ d) :
    0 ≤ (rectanglePoint w h d).1 ∧ (rectanglePoint w h d).1 ≤ w ∧
    0 ≤ (rectanglePoint w h d).2 ∧ (rectanglePoint w h d).2 ≤ h := by
  have hden : 0 < w+d := by positivity
  simp only [rectanglePoint]
  refine ⟨by positivity,?_,by positivity,?_⟩
  · apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg w]
  · apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hh.le hd]

def rectangleFar (w h d : K) : K := h*Op.far.eval (d/w)

theorem rectangle_far_source (w h d : K) (hw : 0 < w) (hd : 0 ≤ d) :
    rectangleFar w h d = (rectanglePoint w h d).2 := by
  have hden : 0 < w+d := by positivity
  have h1 : 0 < 1+d/w := by have := div_nonneg hd hw.le; linarith
  simp only [rectangleFar,rectanglePoint,Op.eval]
  field_simp [hw.ne',hden.ne',h1.ne']

/-- With positive transferred depth, using height rather than width in the
ratio formula is correct exactly when the rectangle is a square. -/
theorem rectangle_square_only {w h d : K} (hw : 0 < w) (hh : 0 < h) (hd : 0 < d) :
    Op.far.eval (d/w) = Op.far.eval (d/h) ↔ w=h := by
  constructor
  · intro he
    have h1 : 0 < 1+d/w := by positivity
    have h2 : 0 < 1+d/h := by positivity
    change 1/(1+d/w) = 1/(1+d/h) at he
    have e := (div_eq_div_iff h1.ne' h2.ne').mp he
    have ed : d/w=d/h := by linarith
    have e' : d*h=d*w := (div_eq_div_iff hw.ne' hh.ne').mp ed
    exact (mul_left_cancel₀ hd.ne' e').symm
  · intro he; rw [he]

/-- Independent rectangular dimensions and copied-depth interval: exact
corner enclosure before any extra physical transfer error. For a true
45-degree transfer also require the depth to fit both minimum side lengths. -/
theorem rectangle_far_bounds {w h d wlo whi hlo hhi dlo dhi : K}
    (hwlo : 0 < wlo) (hw : wlo ≤ w) (hw' : w ≤ whi)
    (hhlo : 0 ≤ hlo) (hh : hlo ≤ h) (hh' : h ≤ hhi)
    (hdlo : 0 ≤ dlo) (hd : dlo ≤ d) (hd' : d ≤ dhi) :
    rectangleFar wlo hlo dhi ≤ rectangleFar w h d ∧
      rectangleFar w h d ≤ rectangleFar whi hhi dlo := by
  have hw0 := hwlo.trans_le hw
  have hw1 := hw0.trans_le hw'
  have hd0 := hdlo.trans hd
  have hd1 := hd0.trans hd'
  have hlow : dlo/whi ≤ d/w :=
    (div_le_div_of_nonneg_left hdlo hw0 hw').trans (div_le_div_of_nonneg_right hd hw0.le)
  have hhigh : d/w ≤ dhi/wlo :=
    (div_le_div_of_nonneg_right hd' hw0.le).trans (div_le_div_of_nonneg_left hd1 hwlo hw)
  have a := far_anti (div_nonneg hd0 hw0.le) hhigh
  have b := far_anti (div_nonneg hdlo hw1.le) hlow
  have nonneg_far (x : K) (hx : 0 ≤ x) : 0 ≤ Op.far.eval x := by
    change 0 ≤ 1/(1+x)
    positivity
  unfold rectangleFar
  exact ⟨(mul_le_mul_of_nonneg_left a hhlo).trans
      (mul_le_mul_of_nonneg_right hh (nonneg_far _ (div_nonneg hd0 hw0.le))),
    (mul_le_mul_of_nonneg_left b (hhlo.trans hh)).trans
      (mul_le_mul_of_nonneg_right hh' (nonneg_far _ (div_nonneg hdlo hw1.le)))⟩

end Ordered

/-- Independent measured width and mark displacement, with a positive lower
width bound. The inequality transfers ideal corner geometry, not an
independent error in making the final crease. -/
theorem ratio_width_bound {w v d e l : ℝ} (hw : 0 < w) (hl : 0 < l) (hv : l ≤ v)
    (hd : 0 ≤ d) :
    |e/v-d/w| ≤ (|e-d|+(d/w)*|v-w|)/l := by
  have hv0 := hl.trans_le hv
  have heq : e/v-d/w = ((e-d)-(d/w)*(v-w))/v := by
    field_simp [hw.ne',hv0.ne']
    ring
  rw [heq,abs_div,abs_of_pos hv0]
  have h := abs_sub (e-d) ((d/w)*(v-w))
  rw [abs_mul,abs_of_nonneg (div_nonneg hd hw.le)] at h
  exact (div_le_div_of_nonneg_right h hv0.le).trans
    (div_le_div_of_nonneg_left (by positivity) hl hv)

theorem corner_angle_width_bound {w v d e l : ℝ} (hw : 0 < w) (hl : 0 < l)
    (hv : l ≤ v) (hd : 0 ≤ d) (he : 0 ≤ e) (hdw : d<w) (hev : e<v) :
    |Real.arctan (e/(v-(v^2+e^2)/(2*v)))-
      Real.arctan (d/(w-(w^2+d^2)/(2*w)))| ≤ 2*(|e-d|+(d/w)*|v-w|)/l := by
  have hv0 := hl.trans_le hv
  rw [(corner_fold hv0 he hev).2,(corner_fold hw hd hdw).2,← mul_sub,abs_mul,
    abs_of_pos (show (2:ℝ)>0 by norm_num),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((arctan_mark_bound (div_nonneg hd hw.le) (div_nonneg he hv0.le)).trans
      (ratio_width_bound hw hl hv hd)) (by norm_num)

end Fujimoto.Calibration.Geometry
end
