module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shuzo Fujimoto, *Twist Origami (ねじり折り) I* — verified folding geometry

Every quantitative claim in the "foundations of folding" chapters (pp. 39–55 of the
booklet, plus the 3/8-shift on p. 12) is stated and proved here.

Coordinates: points are `K × K` over an arbitrary field `K` (an ordered field where
order matters). Irrationals enter only through hypotheses `s ^ 2 = 2` / `s ^ 2 = 3`, so
every result holds in *any* field containing the relevant square root — in particular
in ℝ and in the field of origami-constructible numbers.

Folding primitives, as predicates:
* `OnLine a b p`   — `p` is on the line `ab` (2×2 determinant);
* `OnCrease p q x` — `x` is on the crease that folds `p` onto `q`
  (the perpendicular bisector: `|xp| = |xq|`).

## Contents
1. **The Fujimoto division map** `φ(a) = 1/(1+a)`, realised by three folding methods
   (inner-point 内分点法, 45°-line 45°線法, increasing 増加等分法); `a = k/n ↦ n/(n+k)`.
   The half-turn of the square carries method I onto method II ("一つの方法になる").
2. **Convergent method** 漸近法: thirds and fifths are attracting fixed points of
   affine contractions with ratios `1/4`, `3/8`; explicit error law and convergence.
3. **√2 family**: the exact octagon fold (p. 43), 1:√2 paper (p. 52), √2-paper thirds.
4. **√3 family**: the largest equilateral triangle (p. 47) and the largest regular
   hexagon in a square (pp. 3–4), and the 60° fold.
5. **Side-division method** 辺分割法 (pp. 45–46): exact tangents `3, 5/3, 9/7, 1` of the
   polygon-approximation angles, and the sign of each approximation error.
-/

@[expose] public section

namespace Fujimoto

open Filter Topology

-- Sections fix `[CharZero K]` (needed to normalise `1/2`, `1/4`, …) once, for all lemmas.
set_option linter.unusedSectionVars false

/-- Close a polynomial identity modulo one quadratic relation `h : s ^ 2 = q`
(the certificate is a constant multiple of `h`; we search a small set of them). -/
syntax "quad_close " term : tactic
macro_rules
  | `(tactic| quad_close $h) => `(tactic| first
      | linear_combination (1) * ($h)
      | linear_combination (-1) * ($h)
      | linear_combination (1/2) * ($h)
      | linear_combination (-1/2) * ($h)
      | linear_combination (1/4) * ($h)
      | linear_combination (-1/4) * ($h)
      | linear_combination (3/4) * ($h)
      | linear_combination (-3/4) * ($h)
      | linear_combination (2) * ($h)
      | linear_combination (-2) * ($h)
      | linear_combination (0) * ($h))

/-! ## 0. Primitives -/

section Primitives
variable {K : Type*} [Field K]

/-- `p` lies on the line through `a` and `b`. -/
def OnLine (a b p : K × K) : Prop :=
  (p.1 - a.1) * (b.2 - a.2) = (p.2 - a.2) * (b.1 - a.1)

/-- Squared Euclidean distance. -/
def d2 (p q : K × K) : K := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `x` is on the crease of the fold that lays `p` onto `q`. -/
def OnCrease (p q x : K × K) : Prop := d2 x p = d2 x q

/-- `⟪p - o, q - o⟫`. -/
def dot (o p q : K × K) : K := (p.1 - o.1) * (q.1 - o.1) + (p.2 - o.2) * (q.2 - o.2)

/-- The half-turn of the unit square about its centre. -/
def halfTurn (p : K × K) : K × K := (1 - p.1, 1 - p.2)

/-- Collinearity is invariant under the half-turn. -/
theorem onLine_halfTurn {a b p : K × K} :
    OnLine (halfTurn a) (halfTurn b) (halfTurn p) ↔ OnLine a b p := by
  unfold OnLine halfTurn
  constructor <;> intro h <;> linear_combination h

end Primitives

/-! ## 1. The Fujimoto division map `φ(a) = 1 / (1 + a)` -/

section Division
variable {K : Type*} [Field K] [CharZero K]

/-- **Inner-point method (内分点法, p. 53).** In a `w × h` rectangle with
`A = (0,0), B = (w,0), E = (0,h), F = (w,h)`, put `C` on `AB` at distance `a·w` from `B`.
The diagonal `EB` and the line `FC` meet at `P = (w/(1+a), h·a/(1+a))`. -/
theorem innerPoint (w h a : K) (ha : 1 + a ≠ 0) :
    let P : K × K := (w / (1 + a), h * a / (1 + a))
    OnLine (0, h) (w, 0) P ∧ OnLine ((1 - a) * w, 0) (w, h) P := by
  intro P
  constructor <;> (simp only [OnLine, P]; field_simp; ring)

/-- …and `P` is the *only* common point of the two creases (for a genuine rectangle). -/
theorem innerPoint_unique {w h a : K} (hw : w ≠ 0) (hh : h ≠ 0) (ha : 1 + a ≠ 0)
    {P : K × K} (h₁ : OnLine (0, h) (w, 0) P) (h₂ : OnLine ((1 - a) * w, 0) (w, h) P) :
    P = (w / (1 + a), h * a / (1 + a)) := by
  simp only [OnLine] at h₁ h₂
  have hx : (1 + a) * P.1 = w := by
    have key : (h * w) * ((1 + a) * P.1 - w) = 0 := by
      linear_combination (-(a * w)) * h₁ + w * h₂
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 (mul_ne_zero hh hw)
    · linear_combination h0
  have hy : (1 + a) * P.2 = h * a := by
    have key : w * ((1 + a) * P.2 - h * a) = 0 := by
      linear_combination (-1 - a) * h₁ - h * hx
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 hw
    · linear_combination h0
  ext
  · field_simp; linear_combination hx
  · field_simp; linear_combination hy

/-- **45°-line method (45°線法, pp. 53–54).** Unit square `B = (0,0)`, `A = (0,1)`.
Transfer a point at depth `a` below `A` onto the top edge along the 45° line,
giving `E' = (a, 1)`. The line `BE'` meets the diagonal `AF : x + y = 1` at height `1/(1+a)`. -/
theorem fortyFive (a : K) (ha : 1 + a ≠ 0) :
    let P : K × K := (a / (1 + a), 1 / (1 + a))
    OnLine (0, 1) (1, 0) P ∧ OnLine (0, 0) (a, 1) P := by
  intro P
  constructor <;> (simp only [OnLine, P]; field_simp; ring)

/-- **"If the paper is a square, methods I and II are one method"** (p. 54).
The half-turn of the square carries both construction lines of the inner-point method
onto those of the 45°-line method, and its division point onto theirs. -/
theorem innerPoint_eq_fortyFive (a : K) (ha : 1 + a ≠ 0) :
    halfTurn ((0 : K), (1 : K)) = (1, 0) ∧ halfTurn ((1 : K), (0 : K)) = (0, 1) ∧
    halfTurn ((1 - a) * 1, (0 : K)) = (a, 1) ∧ halfTurn ((1 : K), (1 : K)) = (0, 0) ∧
    halfTurn ((1 : K) / (1 + a), 1 * a / (1 + a)) = (a / (1 + a), 1 / (1 + a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [halfTurn, Prod.mk.injEq] <;>
    refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- **Increasing method (増加等分法, p. 54).** Unit-height strip, `B = (0,0)`, `A = (0,1)`.
Fold through `B` so that `A` lands on the horizontal line `y = c` (`0 ≤ c < 1`);
the crease meets the top edge at `E = (e, 1)` with `e² = (1-c)/(1+c)`.
Then fold `B` onto `E`: the crease cuts `AB` at `P` with `BP = 1/(1+c)`.

* `(1)` the reflection of `A` in `BE` is `A' = (2e, 1-e²)/(1+e²)`, which is at unit
  distance from `B` and lies on `y = c`;
* `(2)` `P = (0, 1/(1+c))` lies on the crease folding `B` onto `E`. -/
theorem increasing (c e : K) (hc : 1 + c ≠ 0) (he : e ^ 2 * (1 + c) = 1 - c)
    (he' : 1 + e ^ 2 ≠ 0) :
    let A' : K × K := (2 * e / (1 + e ^ 2), (1 - e ^ 2) / (1 + e ^ 2))
    d2 A' (0, 0) = 1 ∧ A'.2 = c ∧ OnCrease (0, 0) (e, 1) ((0 : K), 1 / (1 + c)) := by
  intro A'
  refine ⟨?_, ?_, ?_⟩
  · simp only [d2, A']; field_simp; ring
  · simp only [A']; rw [div_eq_iff he']; linear_combination -he
  · have hp : (1 + c) * (1 / (1 + c)) = 1 := by field_simp
    simp only [OnCrease, d2]
    linear_combination (-(1 / (1 + c))) * he + (1 + e ^ 2) * hp

/-- **The Fujimoto map on fractions.** With `a = k/n` every method above produces the
`n/(n+k)` point — "with `n`-division points one gets `(n+k)`-divisions". -/
theorem fujimoto_ratio (n k : ℕ) (hn : n ≠ 0) :
    (1 : K) / (1 + (k : K) / n) = n / (n + k) := by
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnk : (n : K) + k ≠ 0 := by exact_mod_cast (by omega : n + k ≠ 0)
  field_simp

/-- p. 53, worked cases: thirds from halves, fifths and sevenths from quarters. -/
example : (1 : ℚ) / (1 + 1 / 2) = 2 / 3 ∧ (1 : ℚ) / (1 + 1 / 4) = 4 / 5 ∧
    (1 : ℚ) / (1 + 3 / 4) = 4 / 7 ∧ (1 : ℚ) / (1 + 1 / 8) = 8 / 9 := by norm_num

/-- **3/8-shift (3/8ずれ, p. 12).** On the segment `ア = 0, ウ = 1`:
`A = mid(ア,ウ)`, `B = mid(ウ,A)`, `C = mid(ア,B)`; then `C = 3/8`. -/
example : let A : ℚ := (0 + 1) / 2; let B := (1 + A) / 2; (0 + B) / 2 = 3 / 8 := by norm_num

end Division

/-! ## 2. Convergent method (漸近法, p. 55) -/

section Convergent
variable {K : Type*} [Field K] [CharZero K]

/-- Affine iteration with a fixed point `p`: the error is multiplied by `m` each round. -/
theorem iterate_affine {m b p : K} (hp : m * p + b = p) (x : K) (n : ℕ) :
    (fun y => m * y + b)^[n] x - p = m ^ n * (x - p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    linear_combination m * ih + hp

/-- Folding endpoint `A = 0` onto `y` leaves a crease at `y/2`. -/
def foldA (y : K) : K := y / 2
/-- Folding endpoint `B = 1` onto `y` leaves a crease at `(1+y)/2`. -/
def foldB (y : K) : K := (1 + y) / 2

/-- One round of the thirds procedure: `A → Bᵢ`, then `B → Aᵢ`. -/
def thirdsRound (y : K) : K := foldB (foldA y)
/-- One round of the fifths procedure: `A → Bᵢ`, halve the flap onto `Bᵢ`, then `B → Aᵢ`. -/
def fifthsRound (y : K) : K := foldB ((foldA y + y) / 2)

theorem thirdsRound_eq : (thirdsRound : K → K) = fun y => (1 / 4) * y + 1 / 2 := by
  funext y; simp only [thirdsRound, foldA, foldB]; ring

theorem fifthsRound_eq : (fifthsRound : K → K) = fun y => (3 / 8) * y + 1 / 2 := by
  funext y; simp only [fifthsRound, foldA, foldB]; ring

/-- Thirds: the error from the `1/3` point (measured from `B`) shrinks by `4` per round. -/
theorem thirds_error (x : K) (n : ℕ) :
    thirdsRound^[n] x - 2 / 3 = (1 / 4) ^ n * (x - 2 / 3) := by
  rw [thirdsRound_eq]; exact iterate_affine (by ring) x n

/-- Fifths: the error from the `1/5` point (measured from `B`) shrinks by `8/3` per round. -/
theorem fifths_error (x : K) (n : ℕ) :
    fifthsRound^[n] x - 4 / 5 = (3 / 8) ^ n * (x - 4 / 5) := by
  rw [fifthsRound_eq]; exact iterate_affine (by ring) x n

/-- Convergence, for any starting guess. -/
theorem tendsto_affine {m b p : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) (hp : m * p + b = p) (x : ℝ) :
    Tendsto (fun n : ℕ => (fun y => m * y + b)^[n] x) atTop (𝓝 p) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (x - p)).add_const p
  rw [zero_mul, zero_add] at h
  refine h.congr fun n => ?_
  have := iterate_affine hp x n
  linarith

theorem thirds_tendsto (x : ℝ) : Tendsto (fun n => thirdsRound^[n] x) atTop (𝓝 (2 / 3)) := by
  rw [thirdsRound_eq]; exact tendsto_affine (by norm_num) (by norm_num) (by norm_num) x

theorem fifths_tendsto (x : ℝ) : Tendsto (fun n => fifthsRound^[n] x) atTop (𝓝 (4 / 5)) := by
  rw [fifthsRound_eq]; exact tendsto_affine (by norm_num) (by norm_num) (by norm_num) x

/-- "Usually fixed after about two rounds": a guess within `ε` is within `ε/16` after two. -/
theorem thirds_two_rounds {x ε : ℝ} (h : |x - 2 / 3| ≤ ε) :
    |thirdsRound^[2] x - 2 / 3| ≤ ε / 16 := by
  rw [thirds_error, abs_mul]; norm_num; linarith

end Convergent

/-! ## 3. The √2 family -/

section Sqrt2
variable {K : Type*} [Field K] [CharZero K] {s : K}

/-- Corner-cut of the octagon: `t = 1 - √2/2`. -/
def tOct (s : K) : K := 1 - s / 2

/-- The eight vertices of the octagon cut from the unit square (p. 43). -/
def octV (s : K) : Fin 8 → K × K :=
  let t := tOct s
  ![(t, 0), (1 - t, 0), (1, t), (1, 1 - t), (1 - t, 1), (t, 1), (0, 1 - t), (0, t)]

/-- **Octagon (正八角形, p. 43): it is regular.** All eight sides have length `√2 - 1` … -/
theorem oct_sides (hs : s ^ 2 = 2) (i : Fin 8) :
    d2 (octV s i) (octV s (i + 1)) = (s - 1) ^ 2 := by
  fin_cases i <;> simp [octV, tOct, d2] <;> quad_close hs

/-- … and all eight vertices lie on one circle about the centre `O`, with `|OV|² = 1 - √2/2`. -/
theorem oct_radii (hs : s ^ 2 = 2) (i : Fin 8) :
    d2 (octV s i) (1 / 2, 1 / 2) = 1 - s / 2 := by
  fin_cases i <;> simp [octV, tOct, d2] <;> quad_close hs

/-- The central angle `∠FOG` is exactly `45°`: `cos ∠ = √2/2` (no crease through `O` needed). -/
theorem oct_central (hs : s ^ 2 = 2) :
    2 * dot (1 / 2, 1 / 2) (octV s 0) (octV s 1) = s * d2 (octV s 0) (1 / 2, 1 / 2) := by
  simp [octV, tOct, dot, d2]; linear_combination (-s / 4) * hs

/-- The folds that realise it: `B` on the diagonal `アウ` with `|アB| = √2 - 1`; folding
`ア` onto `B` creases through `(t,1)` and `(0,1-t)` — exactly two octagon vertices. -/
theorem oct_fold (hs : s ^ 2 = 2) :
    let B : K × K := (tOct s, 1 - tOct s)
    d2 ((0 : K), (1 : K)) B = (s - 1) ^ 2 ∧
    OnCrease (0, 1) B (tOct s, 1) ∧ OnCrease (0, 1) B (0, 1 - tOct s) := by
  intro B
  refine ⟨?_, ?_, ?_⟩ <;> simp only [OnCrease, d2, B, tOct] <;> quad_close hs

/-- The 22.5° crease from `ウ = (1,0)` (edge `ウイ` folded onto diagonal `ウア`) meets the
diagonal `イエ` at `A = (t,t)`: `A` is equidistant from both lines (signed distances). -/
theorem oct_bisector (hs : s ^ 2 = 2) :
    tOct s * s = 1 - 2 * tOct s := by
  simp only [tOct]; linear_combination (-1 / 2) * hs

/-- **1:√2 paper from a short rectangle (p. 52).** `B` is the quarter point of the bottom
edge `イウ` (length `w`). Swinging `ウ` about `B` onto the left edge lands at height `y`
with `2y² = w²`, so the cut-off rectangle is `w : y = √2 : 1`. -/
theorem sqrt2_paper (w y : K) :
    d2 ((0 : K), y) (w / 4, 0) = d2 (w, (0 : K)) (w / 4, 0) ↔ 2 * y ^ 2 = w ^ 2 := by
  simp only [d2]
  constructor
  · intro h; linear_combination (2 : K) * h
  · intro h; linear_combination (1 / 2 : K) * h

/-- **√2 paper gives thirds (p. 52, 参考).** In a `w × h` sheet with `w² = 2h²`, the foot of
the perpendicular from a corner to the opposite diagonal is `(w/3, 2h/3)`. -/
theorem sqrt2_thirds (w h : K) (hw : w ^ 2 = 2 * h ^ 2) :
    let F : K × K := (w / 3, 2 * h / 3)
    OnLine (0, h) (w, 0) F ∧ dot (0, 0) F (w, -h) = 0 := by
  intro F
  constructor
  · simp only [OnLine, F]; ring
  · simp only [dot, F]; linear_combination (1 / 3) * hw

end Sqrt2

/-! ## 4. The √3 family -/

section Sqrt3
variable {K : Type*} [Field K] [CharZero K] {s : K}

/-- **Largest equilateral triangle in a square (p. 47).** With `ア = (0,1)`,
`E = (2-√3, 0)`, `C = (1, √3-1)`, the triangle `アEC` is equilateral. -/
theorem equilateral (hs : s ^ 2 = 3) :
    let A : K × K := (0, 1); let E : K × K := (2 - s, 0); let C : K × K := (1, s - 1)
    d2 A E = d2 E C ∧ d2 E C = d2 A C := by
  intro A E C
  constructor <;> simp only [d2, A, E, C] <;> quad_close hs

/-- **The 60° fold (pp. 41, 49, 54).** The `c = 1/2` case of the increasing method:
folding `A` onto the midline through `B` creases at `E = (e,1)` with `3e² = 1`,
i.e. the crease makes 60° with the base. -/
theorem sixty (e : K) (he : 3 * e ^ 2 = 1) : e ^ 2 * (1 + 1 / 2) = 1 - 1 / 2 := by
  linear_combination (1 / 2) * he

/-- Rotation by `+60°` about the centre of the unit square. -/
def rot60 (s : K) (p : K × K) : K × K :=
  (1 / 2 + (p.1 - 1 / 2) / 2 - s * (p.2 - 1 / 2) / 2,
   1 / 2 + s * (p.1 - 1 / 2) / 2 + (p.2 - 1 / 2) / 2)

/-- The six vertices of the largest regular hexagon in the unit square (pp. 3–4). -/
def hexV (s : K) : Fin 6 → K × K :=
  ![((s - 1) / 2, 0), (s / 2, 1 - s / 2), (1, (3 - s) / 2),
    ((3 - s) / 2, 1), (1 - s / 2, s / 2), (0, (s - 1) / 2)]

/-- **Hexagon from a square (風車 No. 1, pp. 3–4).** Each vertex is the previous one turned
by 60° about `O`, so the hexagon is regular; its side is `√(2-√3)`. -/
theorem hex_rot (hs : s ^ 2 = 3) (i : Fin 6) : hexV s (i + 1) = rot60 s (hexV s i) := by
  fin_cases i <;> simp [hexV, rot60, Prod.mk.injEq] <;> constructor <;>
    quad_close hs

theorem hex_side (hs : s ^ 2 = 3) : d2 (hexV s 0) (hexV s 1) = 2 - s := by
  simp [hexV, d2]; quad_close hs

/-- It is inscribed: every vertex lies in the closed square and it touches all four
sides; on the bottom edge `BG = (√3 - 1)/2 · a` (question (c), p. 4, with `a = 1`). -/
theorem hex_inscribed [LinearOrder K] [IsStrictOrderedRing K] (hs : s ^ 2 = 3) (hs0 : 0 < s)
    (i : Fin 6) :
    0 ≤ (hexV s i).1 ∧ (hexV s i).1 ≤ 1 ∧ 0 ≤ (hexV s i).2 ∧ (hexV s i).2 ≤ 1 := by
  have h1 : 1 < s := by nlinarith
  have h2 : s < 2 := by nlinarith
  fin_cases i <;> simp [hexV] <;> constructorm* _ ∧ _ <;> linarith

theorem hex_touches (s : K) :
    (hexV s 0).2 = 0 ∧ (hexV s 2).1 = 1 ∧ (hexV s 3).2 = 1 ∧ (hexV s 5).1 = 0 := by
  simp [hexV]

end Sqrt3

/-! ## 5. Side-division method (辺分割法, pp. 45–46) -/

section SideDivision
variable {K : Type*} [Field K] [CharZero K]

/-- Right isosceles triangle, `O = (0,0)` the midpoint of the hypotenuse, `B = (-1,0)`,
apex `(0,1)`. The point at fraction `f` along the leg from `B` is `(f-1, f)`, and the
angle `∠POB` has `tan = cross/dot = f/(1-f)`. -/
theorem side_tan (f : K) :
    let P : K × K := (f - 1, f)
    dot (0, 0) (-1, 0) P = 1 - f ∧ (-1 : K) * P.2 - 0 * P.1 = -f := by
  intro P; constructor <;> simp only [dot, P] <;> ring

/-- The fold points: `C = 1/2`, then `D, E, F, …` at `1/2 + 1/2^k` (each one halving toward
`C`), with tangent `(2^k + 2)/(2^k - 2)`: `3` (pentagon), `5/3` (hexagon), `9/7` (heptagon);
`C` itself gives `1` (octagon, exact). -/
theorem side_points :
    ((1 : ℚ) / 2) / (1 - 1 / 2) = 1 ∧
    ((1 : ℚ) / 2 + 1 / 4) / (1 - (1 / 2 + 1 / 4)) = 3 ∧
    ((1 : ℚ) / 2 + 1 / 8) / (1 - (1 / 2 + 1 / 8)) = 5 / 3 ∧
    ((1 : ℚ) / 2 + 1 / 16) / (1 - (1 / 2 + 1 / 16)) = 9 / 7 := by norm_num

/-- Sign of the pentagon error: `tan 72° = √(5 + 2√5)` exceeds `3`, so the fold angle
`arctan 3 ≈ 71.57°` undershoots `72°` (Fujimoto's table, p. 46). -/
theorem pentagon_under [LinearOrder K] [IsStrictOrderedRing K] {r T : K}
    (hr : r ^ 2 = 5) (hr0 : 0 < r) (hT : T ^ 2 = 5 + 2 * r) (hT0 : 0 < T) : 3 < T := by
  have hr2 : 2 < r := by nlinarith
  nlinarith

/-- Sign of the hexagon error: `tan 60° = √3 > 5/3`, so `arctan(5/3) ≈ 59.04° < 60°`. -/
theorem hexagon_under [LinearOrder K] [IsStrictOrderedRing K] {T : K}
    (hT : T ^ 2 = 3) (hT0 : 0 < T) : 5 / 3 < T := by
  nlinarith

end SideDivision

/-! ## Audit -/
#print axioms innerPoint_unique
#print axioms increasing
#print axioms fifths_tendsto
#print axioms oct_sides
#print axioms hex_rot
#print axioms hex_inscribed

end Fujimoto

end
