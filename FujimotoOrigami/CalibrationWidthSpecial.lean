module

public import FujimotoOrigami.CalibrationWidth

/-! Exact single-division fifths examples. Unlike a mesh enclosure, X5 and X7
have an analytic, attained maximum of their fractional error at the lower
width. These are literal programs with arbitrary nonnegative allowances in
their stated domain, not a new global selector ranking. -/
@[expose] public section
namespace Fujimoto.Calibration.Width
open Profile

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def foldBox (L : K) : List (Step K) → Interval K → Interval K
  | [], I => I
  | s :: p, I => foldBox L p ((normStep L s).advance I)

omit [IsStrictOrderedRing K] in
theorem checked_foldBox {L : K} {p : List (Step K)} {I J : Interval K}
    (h : checked (Profile.normalize L p) I = some J) : foldBox L p I = J := by
  induction p generalizing I with
  | nil =>
    simp only [Profile.normalize,List.map_nil,checked] at h
    split_ifs at h
    exact Option.some.inj h
  | cons s p ih =>
    change checked (normStep L s :: Profile.normalize L p) I = some J at h
    simp only [checked] at h
    split_ifs at h
    exact ih h

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem foldBox_append (L : K) (p q : List (Step K)) (I : Interval K) :
    foldBox L (p++q) I = foldBox L q (foldBox L p I) := by
  induction p generalizing I with
  | nil => rfl
  | cons s p ih => exact ih _

def x5Profile (a b c : K) : List (Step K) :=
  [⟨.half,a⟩,⟨.half,b⟩,⟨.far,c⟩]

def x7Profile (a b c d e : K) : List (Step K) :=
  x5Profile a b c ++ [⟨.half,d⟩,⟨.half,e⟩,⟨.flip,0⟩]

def x5Error (L a b c : K) : K :=
  let E := a/2+b
  E/((5/4)*(5/4-E/L))+c

def x7Error (L a b c d e : K) : K := x5Error L a b c/4+d/2+e

theorem x5_box (L a b c : K) :
    foldBox L (x5Profile a b c) ⟨1,1⟩ =
      ⟨1/(5/4+(a/2+b)/L)-c/L, 1/(5/4-(a/2+b)/L)+c/L⟩ := by
  simp only [x5Profile,foldBox,normStep,Step.advance,Interval.step,Op.eval,Interval.mk.injEq]
  constructor <;> congr 2 <;> ring

theorem x5_fraction_value {L a b c : K} (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (a/2+b)/L ≤ 1/4) :
    fractionAt L (foldBox L (x5Profile a b c) ⟨1,1⟩) (4/5) = x5Error L a b c := by
  let E := a/2+b
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hEdiv : 0 ≤ E/L := div_nonneg hE hL.le
  have hminus : 0 < (5/4:K)-E/L := by change E/L ≤ 1/4 at he; linarith
  have hplus : 0 < (5/4:K)+E/L := by positivity
  have hprod : 0 < (5/4:K)*(5/4-E/L) := mul_pos (by norm_num) hminus
  have hden : (5/4:K)*(5/4-E/L) ≤ (5/4)*(5/4+E/L) := by linarith
  have hdiff : E/((5/4)*(5/4+E/L)) ≤ E/((5/4)*(5/4-E/L)) :=
    div_le_div_of_nonneg_left hE hprod hden
  have low : L*((4/5:K)-(1/(5/4+E/L)-c/L)) = E/((5/4)*(5/4+E/L))+c := by
    field_simp [hL.ne',hplus.ne']
    ring
  have diff (x : K) (hx : 0 < (5/4:K)-x) :
      1/(5/4-x)-4/5 = x/((5/4)*(5/4-x)) := by
    have hd : (5:K)-4*x ≠ 0 := by linarith
    field_simp [hx.ne',hd]; ring
  have high : L*(1/(5/4-E/L)+c/L-(4/5:K)) = E/((5/4)*(5/4-E/L))+c := by
    calc
      _ = L*(1/(5/4-E/L)-4/5)+L*(c/L) := by ring
      _ = L*((E/L)/((5/4)*(5/4-E/L)))+c := by
        rw [diff (E/L) hminus,mul_div_cancel₀ _ hL.ne']
      _ = _ := by rw [← mul_div_assoc,mul_div_cancel₀ _ hL.ne']
  rw [x5_box]
  change L*max (4/5-(1/(5/4+E/L)-c/L)) (1/(5/4-E/L)+c/L-4/5) = _
  rw [mul_max_of_nonneg _ _ hL.le,low,high,max_eq_right (add_le_add hdiff le_rfl)]
  rfl

theorem half_fraction_value {L : K} (hL : 0 < L) (I : Interval K) (t δ : K) :
    fractionAt L ((normStep L ⟨.half,δ⟩).advance I) (t/2) = fractionAt L I t/2+δ := by
  have he : L*(δ/L)=δ := mul_div_cancel₀ _ hL.ne'
  change L*max (t/2-(I.lo/2-δ/L)) (I.hi/2+δ/L-t/2) = L*max (t-I.lo) (I.hi-t)/2+δ
  rcases le_total (t-I.lo) (I.hi-t) with h | h
  · rw [max_eq_right (by linarith : t/2-(I.lo/2-δ/L) ≤ I.hi/2+δ/L-t/2),max_eq_right h]
    linear_combination he
  · rw [max_eq_left (by linarith : I.hi/2+δ/L-t/2 ≤ t/2-(I.lo/2-δ/L)),max_eq_left h]
    linear_combination he

omit [IsStrictOrderedRing K] in
theorem flip_fraction_value (L : K) (I : Interval K) (t : K) :
    fractionAt L ((normStep L ⟨.flip,0⟩).advance I) (1-t) = fractionAt L I t := by
  change L*max (1-t-(1-I.hi)) (1-I.lo-(1-t)) = L*max (t-I.lo) (I.hi-t)
  rw [show 1-t-(1-I.hi)=I.hi-t by ring,show 1-I.lo-(1-t)=t-I.lo by ring,max_comm]

theorem x7_fraction_value {L a b c d e : K} (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (a/2+b)/L ≤ 1/4) :
    fractionAt L (foldBox L (x7Profile a b c d e) ⟨1,1⟩) (4/5) = x7Error L a b c d e := by
  let I := foldBox L (x5Profile a b c) ⟨1,1⟩
  unfold x7Profile
  rw [foldBox_append]
  change fractionAt L ((normStep L ⟨.flip,0⟩).advance
    ((normStep L ⟨.half,e⟩).advance ((normStep L ⟨.half,d⟩).advance I))) (4/5) = _
  have h : (4/5:K) = 1-((4/5)/2)/2 := by ring
  conv_lhs => rw [h]
  rw [flip_fraction_value,half_fraction_value hL,half_fraction_value hL]
  change (fractionAt L (foldBox L (x5Profile a b c) ⟨1,1⟩) (4/5)/2+d)/2+e = _
  -- The first two new allowances enter in chronological order.
  rw [x5_fraction_value hL ha hb he,x7Error]
  ring

theorem x5_error_mono {l L a b c : K} (hl : 0 < l) (hL : l ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : (a/2+b)/l ≤ 1/4) :
    x5Error L a b c ≤ x5Error l a b c := by
  let E := a/2+b
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hu := div_le_div_of_nonneg_left hE hl hL
  have hd : 0 < (5/4:K)*(5/4-E/l) := by
    apply mul_pos (by norm_num)
    change E/l ≤ 1/4 at he
    linarith
  have hden : (5/4:K)*(5/4-E/l) ≤ (5/4)*(5/4-E/L) := by linarith
  exact add_le_add (div_le_div_of_nonneg_left hE hd hden) le_rfl

/-- The actual-fraction maximum for X5 is attained at the smallest width. -/
theorem x5_exact {l u a b c : K} (hl : 0 < l) (_hu : l ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : (a/2+b)/l ≤ 1/4)
    {A : Interval K} (hcheck : checked (Profile.normalize l (x5Profile a b c)) ⟨1,1⟩ = some A) :
    (∀ L x, l ≤ L → L ≤ u → PhysicalRuns L (x5Profile a b c) L x → |x-L*(4/5)| ≤ x5Error l a b c) ∧
    ∃ x, PhysicalRuns l (x5Profile a b c) l x ∧ |x-l*(4/5)| = x5Error l a b c := by
  have hp : ∀ s ∈ x5Profile a b c, s.Valid := by
    simp [x5Profile,Step.Valid,ha,hb,hc]
  constructor
  · intro L x hL _ hr
    obtain ⟨B,hB,_⟩ := checked_width hl hL _ hp hcheck
    have hE : 0 ≤ a/2+b := by positivity
    have he' := (div_le_div_of_nonneg_left hE hl hL).trans he
    have h := fixed_fraction_bound (t := (4/5:K)) (hl.trans_le hL) hB hr
    rw [← checked_foldBox hB,x5_fraction_value (hl.trans_le hL) ha hb he'] at h
    exact h.trans (x5_error_mono hl hL ha hb he)
  · obtain ⟨x,hx,heq⟩ := fraction_at_attained hl hcheck (4/5)
    rw [← checked_foldBox hcheck,x5_fraction_value hl ha hb he] at heq
    exact ⟨x,hx,heq⟩

/-- X7 adds two halves and an exact read-end change to X5. Its worst
fractional error is likewise attained at the smallest width. -/
theorem x7_exact {l u a b c d e : K} (hl : 0 < l) (_hu : l ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hE : (a/2+b)/l ≤ 1/4) {A : Interval K}
    (hcheck : checked (Profile.normalize l (x7Profile a b c d e)) ⟨1,1⟩ = some A) :
    (∀ L x, l ≤ L → L ≤ u → PhysicalRuns L (x7Profile a b c d e) L x → |x-L*(4/5)| ≤ x7Error l a b c d e) ∧
    ∃ x, PhysicalRuns l (x7Profile a b c d e) l x ∧ |x-l*(4/5)| = x7Error l a b c d e := by
  have hp : ∀ s ∈ x7Profile a b c d e, s.Valid := by
    simp [x7Profile,x5Profile,Step.Valid,ha,hb,hc,hd,he]
  constructor
  · intro L x hL _ hr
    obtain ⟨B,hB,_⟩ := checked_width hl hL _ hp hcheck
    have ht : 0 ≤ a/2+b := by positivity
    have hE' := (div_le_div_of_nonneg_left ht hl hL).trans hE
    have h := fixed_fraction_bound (t := (4/5:K)) (hl.trans_le hL) hB hr
    rw [← checked_foldBox hB,x7_fraction_value (hl.trans_le hL) ha hb hE'] at h
    apply h.trans
    unfold x7Error
    linarith [x5_error_mono (c := c) hl hL ha hb hE]
  · obtain ⟨x,hx,heq⟩ := fraction_at_attained hl hcheck (4/5)
    rw [← checked_foldBox hcheck,x7_fraction_value hl ha hb hE] at heq
    exact ⟨x,hx,heq⟩

end Ordered

theorem x5_profile_toReal (a b c : ℚ) :
    (x5Profile a b c).map Step.toReal = x5Profile (a:ℝ) (b:ℝ) (c:ℝ) := by
  simp [x5Profile,Step.toReal]

theorem x7_profile_toReal (a b c d e : ℚ) :
    (x7Profile a b c d e).map Step.toReal =
      x7Profile (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) (e:ℝ) := by
  simp [x7Profile,x5Profile,Step.toReal]

theorem x5_error_toReal (L a b c : ℚ) :
    x5Error (L:ℝ) (a:ℝ) (b:ℝ) (c:ℝ) = (↑(x5Error L a b c : ℚ):ℝ) := by
  simp [x5Error]

theorem x7_error_toReal (L a b c d e : ℚ) :
    x7Error (L:ℝ) (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) (e:ℝ) =
      (↑(x7Error L a b c d e : ℚ):ℝ) := by
  simp [x7Error,x5_error_toReal]

theorem rational_x5_exact {l u a b c : ℚ} (hl : 0 < l) (hu : l ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : (a/2+b)/l ≤ 1/4)
    {A : Interval ℚ} (hcheck : checked (Profile.normalize l (x5Profile a b c)) ⟨1,1⟩ = some A) :
    (∀ L x : ℝ, (l:ℝ) ≤ L → L ≤ (u:ℝ) →
      PhysicalRuns L ((x5Profile a b c).map Step.toReal) L x →
      |x-L*(4/5)| ≤ (↑(x5Error l a b c : ℚ):ℝ)) ∧
    ∃ x : ℝ, PhysicalRuns (l:ℝ) ((x5Profile a b c).map Step.toReal) (l:ℝ) x ∧
      |x-(l:ℝ)*(4/5)| = (↑(x5Error l a b c : ℚ):ℝ) := by
  have h := checked_at_toReal (x5Profile a b c) l
  rw [hcheck,x5_profile_toReal] at h
  have hel : ((a:ℝ)/2+(b:ℝ))/(l:ℝ) ≤ 1/4 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr he
    push_cast at hh
    exact hh
  have hh := x5_exact (K := ℝ) (l := (l:ℝ)) (u := (u:ℝ)) (a := (a:ℝ))
    (b := (b:ℝ)) (c := (c:ℝ))
    (by exact_mod_cast hl) (by exact_mod_cast hu) (by exact_mod_cast ha)
    (by exact_mod_cast hb) (by exact_mod_cast hc) hel (by simpa using h.symm)
  simpa [x5_profile_toReal,x5_error_toReal] using hh

theorem rational_x7_exact {l u a b c d e : ℚ} (hl : 0 < l) (hu : l ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hE : (a/2+b)/l ≤ 1/4) {A : Interval ℚ}
    (hcheck : checked (Profile.normalize l (x7Profile a b c d e)) ⟨1,1⟩ = some A) :
    (∀ L x : ℝ, (l:ℝ) ≤ L → L ≤ (u:ℝ) →
      PhysicalRuns L ((x7Profile a b c d e).map Step.toReal) L x →
      |x-L*(4/5)| ≤ (↑(x7Error l a b c d e : ℚ):ℝ)) ∧
    ∃ x : ℝ, PhysicalRuns (l:ℝ) ((x7Profile a b c d e).map Step.toReal) (l:ℝ) x ∧
      |x-(l:ℝ)*(4/5)| = (↑(x7Error l a b c d e : ℚ):ℝ) := by
  have h := checked_at_toReal (x7Profile a b c d e) l
  rw [hcheck,x7_profile_toReal] at h
  have hel : ((a:ℝ)/2+(b:ℝ))/(l:ℝ) ≤ 1/4 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hE
    push_cast at hh
    exact hh
  have hh := x7_exact (K := ℝ) (l := (l:ℝ)) (u := (u:ℝ)) (a := (a:ℝ))
    (b := (b:ℝ)) (c := (c:ℝ)) (d := (d:ℝ)) (e := (e:ℝ))
    (by exact_mod_cast hl) (by exact_mod_cast hu) (by exact_mod_cast ha)
    (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast hd)
    (by exact_mod_cast he) hel (by simpa using h.symm)
  simpa [x7_profile_toReal,x7_error_toReal] using hh

end Fujimoto.Calibration.Width
end
