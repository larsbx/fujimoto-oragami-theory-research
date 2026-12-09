module

public import FujimotoOrigami.CalibrationWidth
public import FujimotoOrigami.CalibrationSearch

/-! A continuation-preserving symbolic state for the whole fixed-width band.
A list of coefficient pairs represents P(q)/D(q), q = 1/L, padding the two
polynomials together. No cancellation, hashing, sampled equality or
division by a symbolic polynomial occurs in the state transition. The
representation may distinguish extensionally equal functions; equality is
sufficient, not claimed necessary, for equality of continuations.

The lower-width Search.State controls legality and charges exactly as before.
For admitted words every denominator is strictly positive on the whole
width band, and the two quotients are the actual normalized interval endpoints.
-/
@[expose] public section
namespace Fujimoto.Calibration.WidthSearch

set_option maxHeartbeats 2000000

abbrev Poly := List ℚ
abbrev RF := List (ℚ × ℚ)

namespace Poly
def eval {K : Type*} [Field K] (q : K) : Poly → K
  | [] => 0
  | a :: p => (a : K) + q * eval q p

def add : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: add as bs

def scale (c : ℚ) (p : Poly) : Poly := p.map (c * ·)
def shift (p : Poly) : Poly := 0 :: p

/-- Exact affine substitution, with coefficients in ascending order. -/
def affine (a b : ℚ) : Poly → Poly
  | [] => []
  | c :: p =>
    let z := affine a b p
    add [c] (add (scale a z) (shift (scale b z)))

/-- A rational lower bound for Horner evaluation over 0 ≤ x ≤ h.
Negative coefficients are allowed; no coefficientwise positivity assumption. -/
def lower (h : ℚ) : Poly → ℚ
  | [] => 0
  | c :: p => c + min 0 (h * lower h p)

def nonnegative (a b : ℚ) (p : Poly) : Bool :=
  decide (0 ≤ lower (b-a) (affine a 1 p)) ||
  decide (0 ≤ lower (b-a) (affine b (-1) p))

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem eval_add (q : K) (p r : Poly) :
    eval q (add p r) = eval q p + eval q r := by
  induction p generalizing r with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases r with
    | nil => simp [add,eval]
    | cons b r => simp [add,eval,ih]; ring

theorem eval_scale (q : K) (c : ℚ) (p : Poly) :
    eval q (scale c p) = (c:K) * eval q p := by
  induction p with
  | nil => simp [scale,eval]
  | cons a p ih =>
    change (↑(c*a):K)+q*eval q (scale c p) = (c:K)*((a:K)+q*eval q p)
    rw [ih]
    push_cast
    ring

theorem eval_shift (q : K) (p : Poly) : eval q (shift p) = q * eval q p := by
  simp [shift,eval]

theorem eval_affine (q : K) (a b : ℚ) (p : Poly) :
    eval q (affine a b p) = eval ((a:K)+(b:K)*q) p := by
  induction p with
  | nil => simp [affine,eval]
  | cons c p ih =>
    simp only [affine,eval_add,eval_scale,eval_shift,ih]
    simp only [eval,mul_zero,add_zero]
    ring

theorem lower_sound (p : Poly) {h : ℚ} {q : K} (hq : 0 ≤ q) (hh : q ≤ (h:K)) :
    (lower h p : K) ≤ eval q p := by
  induction p with
  | nil => simp [lower,eval]
  | cons c p ih =>
    simp only [lower,eval,Rat.cast_add,Rat.cast_min,Rat.cast_zero,Rat.cast_mul]
    apply add_le_add_right
    have hp := mul_le_mul_of_nonneg_left ih hq
    rcases le_total 0 (lower h p : K) with hpos | hneg
    · exact (min_le_left _ _).trans ((mul_nonneg hq hpos).trans hp)
    · exact (min_le_right _ _).trans ((mul_le_mul_of_nonpos_right hh hneg).trans hp)

theorem nonnegative_sound {a b : ℚ} {p : Poly} (h : nonnegative a b p = true)
    {q : K} (ha : (a:K) ≤ q) (hb : q ≤ (b:K)) : 0 ≤ eval q p := by
  simp only [nonnegative,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | h
  · have hq : q-(a:K) ≤ ((b-a:ℚ):K) := by push_cast; linarith
    have hh := lower_sound (K := K) (affine a 1 p) (sub_nonneg.mpr ha) hq
    rw [eval_affine] at hh
    have he : (a:K)+(↑(1:ℚ):K)*(q-(a:K)) = q := by push_cast; ring
    rw [he] at hh
    exact (by exact_mod_cast h : (0:K) ≤ (lower (b-a) (affine a 1 p):K)).trans hh
  · have hq : (b:K)-q ≤ ((b-a:ℚ):K) := by push_cast; linarith
    have hh := lower_sound (K := K) (affine b (-1) p) (sub_nonneg.mpr hb) hq
    rw [eval_affine] at hh
    have he : (b:K)+(↑(-1:ℚ):K)*((b:K)-q) = q := by push_cast; ring
    rw [he] at hh
    exact (by exact_mod_cast h : (0:K) ≤ (lower (b-a) (affine b (-1) p):K)).trans hh

end Ordered
end Poly

namespace RF
def num (f : RF) : Poly := f.map Prod.fst
def den (f : RF) : Poly := f.map Prod.snd
def value {K : Type*} [Field K] (f : RF) (q : K) : K :=
  Poly.eval q (num f) / Poly.eval q (den f)

def linear (op : Op) (f : RF) : RF :=
  f.map fun (p,d) => match op with
    | .half => (p/2,d)
    | .near => (p,p+d)
    | .far => (d,p+d)
    | .flip => (d-p,d)

/-- Add e*q*D to P, with an incoming coefficient carry.
Keeping a single list of pairs avoids mismatched polynomial lengths. -/
def inject (e carry : ℚ) : RF → RF
  | [] => [(carry,0)]
  | (p,d) :: f => (p+carry,d) :: inject e (e*d) f

def advance (f : RF) (op : Op) (e : ℚ) : RF :=
  if op = .flip then linear op f else inject e 0 (linear op f)

def one : RF := [(1,1)]

theorem flip_twice (f : RF) : linear .flip (linear .flip f) = f := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rcases a with ⟨p,d⟩
    change (d-(d-p),d) :: linear .flip (linear .flip f) = (p,d) :: f
    rw [ih]
    simp

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem linear_eval (q : K) (f : RF) (op : Op) :
    let P := Poly.eval q (num f)
    let D := Poly.eval q (den f)
    (Poly.eval q (linear op f).num, Poly.eval q (linear op f).den) =
      match op with
      | .half => (P/2,D)
      | .near => (P,P+D)
      | .far => (D,P+D)
      | .flip => (D-P,D) := by
  induction f with
  | nil => cases op <;> simp [linear,num,den,Poly.eval]
  | cons a f ih =>
    rcases a with ⟨p,d⟩
    cases op <;>
      simp only [linear,num,den,List.map_cons,Poly.eval,Prod.mk.injEq] at ih ⊢ <;>
      constructor <;> push_cast <;> simp only [ih.1,ih.2] <;> ring

theorem inject_eval (q : K) (f : RF) (e carry : ℚ) :
    Poly.eval q (inject e carry f).num =
      Poly.eval q (num f) + (carry:K) + (e:K)*q*Poly.eval q (den f) ∧
    Poly.eval q (inject e carry f).den = Poly.eval q (den f) := by
  induction f generalizing carry with
  | nil => simp [inject,num,den,Poly.eval]
  | cons a f ih =>
    rcases a with ⟨p,d⟩
    obtain ⟨h₁,h₂⟩ := ih (e*d)
    simp only [inject,num,den,List.map_cons,Poly.eval,Rat.cast_add,Rat.cast_mul]
    change (p:K)+(carry:K)+q*Poly.eval q (inject e (e*d) f).num =
      (p:K)+q*Poly.eval q (num f)+(carry:K)+(e:K)*q*((d:K)+q*Poly.eval q (den f)) ∧
      (d:K)+q*Poly.eval q (inject e (e*d) f).den = (d:K)+q*Poly.eval q (den f)
    rw [h₁,h₂]
    push_cast
    exact ⟨by ring,rfl⟩

theorem advance_eval (q : K) (f : RF) (op : Op) (e : ℚ)
    (hd : 0 < Poly.eval q (den f)) (hn : 0 ≤ value f q) :
    0 < Poly.eval q (advance f op e).den ∧
    value (advance f op e) q = op.eval (value f q) + (op.allowance e e : ℚ) * q := by
  have hp : 0 ≤ Poly.eval q (num f) := by
    simpa using (le_div_iff₀ hd).mp hn
  have hs : 0 < Poly.eval q (num f) + Poly.eval q (den f) := by linarith
  have hlin := linear_eval q f op
  have hval (g : RF) (hg : 0 < Poly.eval q g.den) :
      value (inject e 0 g) q = value g q + (e:K)*q := by
    obtain ⟨h₁,h₂⟩ := inject_eval q g e 0
    simp only [value,h₁,h₂,Rat.cast_zero,add_zero]
    field_simp [hg.ne']
  cases op <;> simp only [advance,Op.allowance,Op.eval,reduceCtorEq,ite_true,ite_false] at *
  · have h₁ := congrArg Prod.fst hlin
    have h₂ := congrArg Prod.snd hlin
    simp only at h₁ h₂
    have hg : 0 < Poly.eval q (linear .half f).den := h₂.symm ▸ hd
    refine ⟨(inject_eval q (linear .half f) e 0).2.symm ▸ hg,?_⟩
    rw [hval _ hg]
    simp only [value,h₁,h₂]
    ring
  · have h₁ := congrArg Prod.fst hlin
    have h₂ := congrArg Prod.snd hlin
    simp only at h₁ h₂
    have hg : 0 < Poly.eval q (linear .near f).den := h₂.symm ▸ hs
    refine ⟨(inject_eval q (linear .near f) e 0).2.symm ▸ hg,?_⟩
    rw [hval _ hg]
    simp only [value,h₁,h₂]
    have hsum : 1 + Poly.eval q (num f) / Poly.eval q (den f) ≠ 0 := by
      change 1 + value f q ≠ 0
      linarith
    field_simp [hd.ne',hs.ne',hsum]
    ring
  · have h₁ := congrArg Prod.fst hlin
    have h₂ := congrArg Prod.snd hlin
    simp only at h₁ h₂
    have hg : 0 < Poly.eval q (linear .far f).den := h₂.symm ▸ hs
    refine ⟨(inject_eval q (linear .far f) e 0).2.symm ▸ hg,?_⟩
    rw [hval _ hg]
    simp only [value,h₁,h₂]
    have hsum : 1 + Poly.eval q (num f) / Poly.eval q (den f) ≠ 0 := by
      change 1 + value f q ≠ 0
      linarith
    field_simp [hd.ne',hs.ne',hsum]
    ring
  · have h₁ := congrArg Prod.fst hlin
    have h₂ := congrArg Prod.snd hlin
    simp only at h₁ h₂
    refine ⟨h₂.symm ▸ hd,?_⟩
    simp only [value,h₁,h₂,Rat.cast_zero,zero_mul,add_zero]
    field_simp [hd.ne']
end Ordered
end RF

structure State where
  base : Search.State
  low : RF
  high : RF
  deriving DecidableEq, Repr

def State.initial : State := ⟨Search.State.initial,RF.one,RF.one⟩

def State.raw (s : Search.Settings) (x : State) (y : Search.State) (op : Op) : State :=
  let (a,b) := match op with
    | .half | .near => (x.low,x.high)
    | .far | .flip => (x.high,x.low)
  let eps := s.residual x.base.paid op
  ⟨y, RF.advance a op (-eps), RF.advance b op eps⟩

def advance (s : Search.Settings) (x : State) (op : Op) : Option State :=
  (Search.advance s x.base op).map fun y => x.raw s y op

def run (s : Search.Settings) : State → List Op → Option State
  | x, [] => some x
  | x, a :: w => (advance s x a).bind fun y => run s y w

def State.key (x : State) : List (List ℚ) :=
  [x.base.key,x.low.num,x.low.den,x.high.num,x.high.den]

theorem rf_key_injective {a b : RF} (hp : a.num = b.num) (hd : a.den = b.den) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [RF.num]
  | cons a as ih =>
    cases b with
    | nil => simp [RF.num] at hp
    | cons b bs =>
      have hp' := List.cons.inj hp
      have hd' := List.cons.inj hd
      have e : a=b := Prod.ext hp'.1 hd'.1
      exact congrArg₂ List.cons e (ih hp'.2 hd'.2)

theorem state_key_injective : Function.Injective State.key := by
  rintro ⟨x,l,h⟩ ⟨y,l',h'⟩ he
  simp only [State.key,List.cons.injEq,and_true] at he
  obtain ⟨hx,hl,hd,hh,hd'⟩ := he
  rw [Search.state_key_injective hx,rf_key_injective hl hd,rf_key_injective hh hd']

theorem advance_base (s : Search.Settings) (x : State) (op : Op) :
    (advance s x op).map State.base = Search.advance s x.base op := by
  cases h : Search.advance s x.base op <;> simp [advance,h,State.raw]

theorem run_base (s : Search.Settings) (x : State) (w : List Op) :
    (run s x w).map State.base = Search.run s x.base w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have h := advance_base s x a
    cases e : advance s x a with
    | none => simp [e] at h; simp [run,Search.run,e,← h]
    | some y =>
      have hy : Search.advance s x.base a = some y.base := by simpa [e] using h.symm
      simp [run,Search.run,e,hy,ih]

theorem run_append (s : Search.Settings) (x : State) (u v : List Op) :
    run s x (u ++ v) = (run s x u).bind fun y => run s y v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append,run]
    cases advance s x a <;> simp [ih]

theorem run_singleton (s : Search.Settings) (x : State) (op : Op) :
    run s x [op] = advance s x op := by
  cases e : advance s x op <;> simp [run,e]

/-- Equality of the full coefficient key, not equality at a sample width,
preserves every continuation, free flips, allowance index and cost. -/
theorem continuation {s : Search.Settings} {u v w : List Op} {x y : State}
    (hu : run s State.initial u = some x) (hv : run s State.initial v = some y)
    (he : x.key = y.key) :
    run s State.initial (u ++ w) = run s State.initial (v ++ w) := by
  rw [state_key_injective he] at hu
  simp [run_append,hu,hv]

theorem advance_spec {s : Search.Settings} {x y : State} {op : Op}
    (h : advance s x op = some y) :
    Search.advance s x.base op = some y.base ∧ y = x.raw s y.base op := by
  have hb := advance_base s x op
  rw [h] at hb
  have hb' : Search.advance s x.base op = some y.base := hb.symm
  exact ⟨hb', (Option.some.inj (by simpa [advance,hb'] using h)).symm⟩

def State.mirror (x : State) : State :=
  ⟨x.base.mirror,RF.linear .flip x.high,RF.linear .flip x.low⟩

theorem mirror_involution (x : State) : x.mirror.mirror = x := by
  cases x
  simp [State.mirror,Search.mirror_involution,RF.flip_twice]

theorem advance_flip {s : Search.Settings} {x : State} (h : x.base.Valid s) :
    advance s x .flip = some x.mirror := by
  simp [advance,Search.advance_flip h,State.raw,State.mirror,RF.advance]

theorem run_valid {s : Search.Settings} {x y : State} {w : List Op}
    (hx : x.base.Valid s) (h : run s x w = some y) : y.base.Valid s := by
  have hb := run_base s x w
  rw [h] at hb
  exact Search.run_valid hx hb.symm

theorem cancel_flip_pair {s : Search.Settings} {x : State} (hx : x.base.Valid s) (u v : List Op) :
    run s x (u ++ [.flip,.flip] ++ v) = run s x (u ++ v) := by
  simp only [List.append_assoc,run_append]
  cases h : run s x u with
  | none => rfl
  | some y =>
    have hy := run_valid hx h
    have hm : advance s y.mirror .flip = some y.mirror.mirror :=
      advance_flip (x := y.mirror) (Search.mirror_valid hy)
    simp [run,advance_flip hy,hm,mirror_involution]

theorem run_lift {s : Search.Settings} {x : State} {y : Search.State} {w : List Op}
    (h : Search.run s x.base w = some y) :
    ∃ z, run s x w = some z ∧ z.base = y := by
  have hb := run_base s x w
  rw [h] at hb
  cases hz : run s x w with
  | none => simp [hz] at hb
  | some z => exact ⟨z,rfl,Option.some.inj (show some z.base = some y from by simpa only [hz,Option.map_some] using hb)⟩

/-- At a fixed width use both evaluated endpoint functions. -/
def State.boxAt {K : Type*} [Field K] (x : State) (L : K) : Interval K :=
  ⟨x.low.value (1/L),x.high.value (1/L)⟩

def State.Positive {K : Type*} [Field K] [LinearOrder K] (x : State) (L : K) : Prop :=
  0 < Poly.eval (1/L) x.low.den ∧ 0 < Poly.eval (1/L) x.high.den

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def castStep (st : Profile.Step ℚ) : Profile.Step K := ⟨st.op,st.error⟩

theorem raw_at (s : Search.Settings) (x : State) (y : Search.State) (op : Op)
    {L : K} (hp : x.Positive L) (hv : (x.boxAt L).Valid) :
    (x.raw s y op).Positive L ∧
    (x.raw s y op).boxAt L = (Width.normStep L (castStep (s.mmStep x.base.paid op))).advance (x.boxAt L) := by
  have hlo : 0 ≤ x.low.value (1/L) := hv.1
  have hhi : 0 ≤ x.high.value (1/L) := hv.1.trans hv.2.1
  let e := s.residual x.base.paid op
  have a := RF.advance_eval (1/L) x.low op (-e) hp.1 hlo
  have b := RF.advance_eval (1/L) x.high op e hp.2 hhi
  have c := RF.advance_eval (1/L) x.high op (-e) hp.2 hhi
  have d := RF.advance_eval (1/L) x.low op e hp.1 hlo
  cases op <;> simp only [State.raw,State.Positive,State.boxAt,castStep,Search.Settings.mmStep,
    Width.normStep,Profile.Step.advance,Interval.step] at * <;>
    simp only [Op.allowance,Rat.cast_neg,Rat.cast_zero,zero_mul,add_zero] at * <;>
    constructor
  · exact ⟨a.1,b.1⟩
  · congr 1 <;> dsimp [e] at * <;> (first | rw [a.2] | rw [b.2]) <;> ring
  · exact ⟨a.1,b.1⟩
  · congr 1 <;> dsimp [e] at * <;> (first | rw [a.2] | rw [b.2]) <;> ring
  · exact ⟨c.1,d.1⟩
  · congr 1 <;> dsimp [e] at * <;> (first | rw [c.2] | rw [d.2]) <;> ring
  · exact ⟨c.1,d.1⟩
  · congr 1 <;> (first | rw [c.2] | rw [d.2])

/-- Correspondence for *any* width at which the literal profile checks.
All intermediate denominators are positive because every input is legal. -/
theorem run_at {s : Search.Settings} {x y : State} {w : List Op} {L : K} {J : Interval K}
    (hp : x.Positive L)
    (hr : run s x w = some y)
    (hc : Profile.checked (Profile.normalize L ((s.steps x.base.paid w).map castStep))
      (x.boxAt L) = some J) :
    y.Positive L ∧ y.boxAt L = J := by
  induction w generalizing x with
  | nil =>
    have e := Option.some.inj hr
    subst y
    simp only [Search.Settings.steps,List.map_nil,Profile.normalize,Profile.checked] at hc
    split_ifs at hc
    exact ⟨hp,Option.some.inj hc⟩
  | cons op w ih =>
    cases hz : advance s x op with
    | none => simp [run,hz] at hr
    | some z =>
      obtain ⟨hb,he⟩ := advance_spec hz
      have hcount : z.base.paid = x.base.paid + op.charge 1 1 :=
        congrArg Search.State.paid (Search.advance_spec hb).2.2.2
      change Profile.checked (Width.normStep L (castStep (s.mmStep x.base.paid op)) ::
        Profile.normalize L ((s.steps (x.base.paid + op.charge 1 1) w).map castStep))
        (x.boxAt L) = some J at hc
      simp only [Profile.checked] at hc
      split_ifs at hc with hv
      have hh := raw_at s x z.base op hp hv.1
      rw [← he] at hh
      apply ih hh.1 (by simpa [run,hz] using hr)
      rw [hcount,hh.2]
      exact hc

theorem initial_positive (L : K) : State.initial.Positive L := by
  simp [State.Positive,State.initial,RF.one,RF.den,Poly.eval]

theorem initial_box (L : K) : State.initial.boxAt L = ⟨1,1⟩ := by
  simp [State.boxAt,State.initial,RF.one,RF.value,RF.num,RF.den,Poly.eval]

end Ordered

theorem steps_valid {s : Search.Settings} (hs : s.Valid) (n : ℕ) (w : List Op) :
    ∀ st ∈ s.steps n w, st.Valid := by
  induction w generalizing n with
  | nil => simp [Search.Settings.steps]
  | cons op w ih =>
    intro st h
    simp only [Search.Settings.steps,List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨Search.residual_nonneg hs n op,?_⟩
      intro he
      cases op <;> simp_all [Search.Settings.mmStep,Search.Settings.residual]
    · exact ih _ st h

theorem castStep_rat (st : Profile.Step ℚ) : castStep (K := ℚ) st = st := by
  cases st; rfl

theorem castStep_real (st : Profile.Step ℚ) : castStep (K := ℝ) st = st.toReal := rfl

/-- Every legal source word lifts and all width evaluations agree with
the source checked profile. In particular no polynomial pole is hidden
by Lean's totalized division operation. -/
theorem reached_at_rat {s : Search.Settings} {x : State} {w : List Op}
    (hs : s.Valid) (hw : run s State.initial w = some x) {L : ℚ} (hL : s.lengthLo ≤ L) :
    x.Positive L ∧ Profile.checked (Profile.normalize L (s.steps 0 w)) ⟨1,1⟩ =
      some (x.boxAt L) := by
  have hb := run_base s State.initial w
  rw [hw] at hb
  have hc := (Search.run_spec (Search.initial_valid s) hb.symm).2.2.2.2
  change Profile.checked (Profile.normalize s.lengthLo (s.steps 0 w)) ⟨1,1⟩ = some x.base.box at hc
  obtain ⟨B,hB,_⟩ := Width.checked_width hs.2.2.1 hL (s.steps 0 w) (steps_valid hs 0 w) hc
  have h := run_at (K := ℚ) (initial_positive L) hw
    (J := B) (by
      rw [initial_box,show State.initial.base.paid = 0 from rfl]
      have hm : (s.steps 0 w).map (castStep (K := ℚ)) = s.steps 0 w := by
        rw [show castStep (K := ℚ) = id from funext castStep_rat,List.map_id]
      rwa [hm])
  exact ⟨h.1,h.2 ▸ hB⟩

theorem reached_at_real {s : Search.Settings} {x : State} {w : List Op}
    (hs : s.Valid) (hw : run s State.initial w = some x) {L : ℝ} (hL : (s.lengthLo:ℝ) ≤ L) :
    x.Positive L ∧ Profile.checked (Profile.normalize L ((s.steps 0 w).map Profile.Step.toReal))
      ⟨1,1⟩ = some (x.boxAt L) := by
  have hb := run_base s State.initial w
  rw [hw] at hb
  have hc := (Search.run_spec (Search.initial_valid s) hb.symm).2.2.2.2
  change Profile.checked (Profile.normalize s.lengthLo (s.steps 0 w)) ⟨1,1⟩ = some x.base.box at hc
  have hr := Width.checked_at_toReal (s.steps 0 w) s.lengthLo
  rw [hc] at hr
  obtain ⟨B,hB,_⟩ := Width.checked_width (show (0:ℝ) < (s.lengthLo:ℝ) by exact_mod_cast hs.2.2.1)
    hL ((s.steps 0 w).map Profile.Step.toReal) (Width.profile_valid_toReal (steps_valid hs 0 w))
    (by simpa using hr.symm)
  have h := run_at (K := ℝ) (initial_positive L) hw
    (J := B) (by
      rw [initial_box,show State.initial.base.paid = 0 from rfl]
      rw [show castStep (K := ℝ) = Profile.Step.toReal from funext castStep_real]
      exact hB)
  exact ⟨h.1,h.2 ▸ hB⟩

theorem poly_cast (L : ℚ) (p : Poly) :
    Poly.eval (L:ℝ) p = (Poly.eval L p : ℚ) := by
  induction p with
  | nil => simp [Poly.eval]
  | cons c p ih => simp [Poly.eval,ih]

theorem boxAt_cast (x : State) (L : ℚ) :
    x.boxAt (L:ℝ) = (x.boxAt L).toReal := by
  have hq : (1/(L:ℝ)) = ((1/L:ℚ):ℝ) := by push_cast; rfl
  simp only [State.boxAt,RF.value,Interval.toReal,hq,poly_cast]
  simp only [Rat.cast_div]

end Fujimoto.Calibration.WidthSearch
end
