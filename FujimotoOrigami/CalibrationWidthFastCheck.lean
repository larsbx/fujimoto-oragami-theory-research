module

public import FujimotoOrigami.CalibrationWidthCatalogue

/-! A computationally cheaper, proved-equivalent sign test, and a sufficient
exact-vector fast path for the ordinary kernel replay. The original checker
remains the acceptance specification. No native evaluator axiom is used. -/
@[expose] public section
namespace Fujimoto.Calibration.WidthSearch

namespace Poly

def affineMul (a b carry : ℚ) : Poly → Poly
  | [] => [carry]
  | c :: p => (carry+a*c) :: affineMul a b (b*c) p

def affineFast (a b : ℚ) : Poly → Poly
  | [] => []
  | c :: p => affineMul a b c (affineFast a b p)

theorem affineMul_eq (a b c : ℚ) (p : Poly) :
    affineMul a b c p = add [c] (add (scale a p) (shift (scale b p))) := by
  induction p generalizing c with
  | nil => simp [affineMul,add,scale,shift]
  | cons x p ih =>
    rw [affineMul,ih]
    cases p with
    | nil => simp [add,scale,shift]
    | cons y p => simp [add,scale,shift,add_comm]

theorem affineFast_eq (a b : ℚ) (p : Poly) :
    affineFast a b p = affine a b p := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [affineFast,ih,affineMul_eq,affine]

def nonnegativeFast (a b : ℚ) (p : Poly) : Bool :=
  decide (0 ≤ lower (b-a) (affineFast a 1 p)) ||
  decide (0 ≤ lower (b-a) (affineFast b (-1) p))

theorem nonnegativeFast_eq (a b : ℚ) (p : Poly) :
    nonnegativeFast a b p = nonnegative a b p := by
  simp [nonnegativeFast,nonnegative,affineFast_eq]

end Poly

def sharpFast (s : Settings) (x : State) (t m : ℚ) : Bool :=
  Poly.nonnegativeFast (1/s.lengthHi) (1/s.lengthLo) (lowPoly x.low t m) &&
  Poly.nonnegativeFast (1/s.lengthHi) (1/s.lengthLo) (highPoly x.high t m)

theorem sharpFast_eq (s : Settings) (x : State) (t m : ℚ) :
    sharpFast s x t m = sharpCheck s x t m := by
  simp [sharpFast,sharpCheck,Poly.nonnegativeFast_eq]

/-- Use the proposed exact values as candidates to check the signs. Check
attainment by independent computation of the two endpoint-width values.
Avoid reevaluating the same sign test inside both enclosure projections. -/
def exactFast (s : Settings) (w : Witness) : Bool :=
  let x := w.state
  let v := w.value
  decide (v.paper = x.base.paper ∧ v.paid = x.base.paid ∧
    v.bias = Search.targetBound s ⟨x.base.ideal,x.base.ideal⟩ ∧
    v.residual = (fractionCell s x x.base.ideal).lower) &&
  sharpFast s x x.base.ideal v.residual &&
  (match s.kind with
   | .actualFraction => decide (v.total = (fractionCell s x s.target).lower) &&
       sharpFast s x s.target v.total
   | .nominalDistance => decide (v.total = distanceValue s x))

theorem exactFast_sound {s : Settings} {w : Witness} (h : exactFast s w = true) :
    valueCheck s w = true := by
  simp only [exactFast,Bool.and_eq_true,decide_eq_true_eq,sharpFast_eq] at h
  obtain ⟨⟨⟨hp,hn,hb,he⟩,hr⟩,ht⟩ := h
  have hres : residualBounds s w.state = ⟨w.value.residual,w.value.residual⟩ := by
    rw [he] at hr
    simp [residualBounds,fractionBounds,hr,he]
  have htot : totalBounds s w.state = ⟨w.value.total,w.value.total⟩ := by
    cases hk : s.kind with
    | actualFraction =>
      simp only [hk,Bool.and_eq_true,decide_eq_true_eq] at ht
      obtain ⟨he',hc⟩ := ht
      rw [he'] at hc
      simp [totalBounds,hk,fractionBounds,hc,he']
    | nominalDistance =>
      simp only [hk,decide_eq_true_eq] at ht
      simp [totalBounds,hk,ht]
  have ho : objective s w.state = w.value := by
    rcases w with ⟨x,word,⟨p,n,i,r,t⟩⟩
    simp_all [objective]
  have hlo : objectiveLower s w.state = w.value := by
    rcases w with ⟨x,word,⟨p,n,i,r,t⟩⟩
    simp_all [objectiveLower]
  simp [valueCheck,ho,hlo]

/-- Fallback retains every exact case of the ordinary checker (including
a degenerate enclosure without a successful polynomial sign proof). -/
def valueCheckFast (s : Settings) (w : Witness) : Bool := exactFast s w || valueCheck s w

theorem valueCheckFast_sound {s : Settings} {w : Witness} (h : valueCheckFast s w = true) :
    valueCheck s w = true := by
  simp only [valueCheckFast,Bool.or_eq_true] at h
  exact h.elim exactFast_sound id

def rowCheckFast (s : Settings) (book : Book) (front : List Witness) (r : Ticket) : Bool :=
  provenanceCheck s book r &&
  ([Op.half, .near, .far, .flip].all fun op => edgeCheck s book r op) &&
  (match front[r.cover]? with
  | some f => decide (Covers f r.entry)
  | none => false) && valueCheckFast s r.entry

theorem rowCheckFast_sound {s : Settings} {book : Book} {front : List Witness} {r : Ticket}
    (h : rowCheckFast s book front r = true) : rowCheck s book front r = true := by
  simp only [rowCheckFast,Bool.and_eq_true] at h
  simp only [rowCheck,Bool.and_eq_true]
  exact ⟨h.1,valueCheckFast_sound h.2⟩

def checkPartFast (s : Settings) (book : Book) (front : List Witness) : Book → Bool
  | .leaf d rows =>
    (rows.all fun r => decide (r.entry.state.base.paid = d) && rowCheckFast s book front r) &&
    decide ((rows.map Ticket.key).IsChain (· < ·))
  | .fork l r => checkPartFast s book front l && checkPartFast s book front r && boundaryCheck l r

theorem checkPartFast_sound {s : Settings} {book : Book} {front : List Witness} {part : Book}
    (h : checkPartFast s book front part = true) : checkPart s book front part = true := by
  induction part with
  | leaf d rows =>
    simp only [checkPartFast,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    simp only [checkPart,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact ⟨fun r hr => ⟨(h.1 r hr).1,rowCheckFast_sound (h.1 r hr).2⟩,h.2⟩
  | fork l r ihl ihr =>
    simp only [checkPartFast,Bool.and_eq_true] at h
    exact check_fork (ihl h.1.1) (ihr h.1.2) h.2

end Fujimoto.Calibration.WidthSearch
end
