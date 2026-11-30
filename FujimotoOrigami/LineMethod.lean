module

public import FujimotoOrigami.TwistOrigami

/-!
# The 22.5°-line method (pp. 39–43) and the windmill questions (pp. 3–4)

Unit square `イ = (0,0)`, `ウ = (1,0)`, `エ = (1,1)`, `ア = (0,1)`, centre `O = (½,½)`.
Lines through `O` at 22.5° steps carry the polygon numbers 5–8 (line 6 is vertical,
line 8 the diagonal `Oア`, lines 7 and 5 at 22.5° on either side of line 6). With `ウ` as
pivot, fold `イ` onto a line; it lands at `I' = (p, q)` with `|ウI'| = 1`. The crease
meets the diagonal `イエ` at `A = (a, a)`. Folding `イ` onto `A` creases `BC` with
`C = (a, 0)` and `D = (a/2, a/2)`; `∠DOC` is half the polygon's central angle.

## Results
* `line_method` — for any landing point: `a = p/(p+q)` and `tan ∠DOC = p/q`, the slope
  of the first crease. So `∠DOC` is the angle that crease makes with the base.
* `line_six` — line 6 gives `tan ∠DOC = 1/√3`: the hexagon, exactly.
* `line_eight` — line 8 gives `tan ∠DOC = √2 − 1`: the octagon, exactly, landing on the
  octagon's own corner cut `tOct` (p. 43).
* `windmill_a`, `windmill_b`, `windmill_c` — Fujimoto's three questions on p. 4.
  Figures 6–7 of the windmill are the line-6 construction, with `B, C, E, G` in place
  of `イ, ウ, A, C`:
  (a) `∠ECB = 30°`; (b) `∠EOG = 30°`, with `O, E, G, C` concyclic (the hint);
  (c) `BG = (√3 − 1)/2 · a`, the first vertex of the largest hexagon (`hexV`).

Lines 5 and 7 are approximations. Numerically `2∠DOC ≈ 71.71°` (Fujimoto: `35.85° × 2`)
and `≈ 51.80°`; their error signs are not yet formalized.
-/

@[expose] public section

namespace Fujimoto

section Line
variable {K : Type*} [Field K] [CharZero K]

/-- `tan ∠DOC = p/q`, written `q · cross(OD, OC) = p · dot(OD, OC)`. -/
def TanDOC (a p q : K) : Prop :=
  q * (((a - 1) / 2) * (-1 / 2) - ((a - 1) / 2) * (a - 1 / 2)) =
    p * dot (1 / 2, 1 / 2) (a / 2, a / 2) (a, 0)

/-- **The 22.5°-line method, for any landing point `I' = (p, q)` with `|ウI'| = 1`.**
`ウ` and `A = (a, a)` lie on the crease laying `イ` onto `I'` exactly when
`(p + q) a = p`, and then `tan ∠DOC = p/q`. -/
theorem line_method {a p q : K} (hI : (p - 1) ^ 2 + q ^ 2 = 1) (ha : (p + q) * a = p) :
    OnCrease (0, 0) (p, q) (1, 0) ∧ OnCrease (0, 0) (p, q) (a, a) ∧ TanDOC a p q := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [OnCrease, d2]; linear_combination -hI
  · simp only [OnCrease, d2]; linear_combination 2 * ha - hI
  · simp only [TanDOC, dot]; linear_combination ((1 - a) / 2) * ha

/-- **Line 6 (vertical): the hexagon, exactly.** `I' = (½, √3/2)`, `a = (√3 − 1)/2`, and
`tan ∠DOC = (½)/(√3/2) = 1/√3`. -/
theorem line_six {s : K} (hs : s ^ 2 = 3) :
    let a := (s - 1) / 2
    ((1 : K) / 2 - 1) ^ 2 + (s / 2) ^ 2 = 1 ∧ (1 / 2 + s / 2) * a = 1 / 2 ∧
      TanDOC a (1 / 2) (s / 2) ∧ s * (1 / 2) = s / 2 := by
  intro a
  have hI : ((1 : K) / 2 - 1) ^ 2 + (s / 2) ^ 2 = 1 := by linear_combination (1 / 4) * hs
  have ha : (1 / 2 + s / 2) * a = 1 / 2 := by simp only [a]; linear_combination (1 / 4) * hs
  exact ⟨hI, ha, (line_method hI ha).2.2, by ring⟩

/-- **Line 8 (the diagonal `Oア`): the octagon, exactly.** `I' = (1 − √2/2, √2/2)` lies on
`x + y = 1`; `a = 1 − √2/2 = tOct`, and `tan ∠DOC = √2 − 1 = tan 22.5°`. -/
theorem line_eight {r : K} (hr : r ^ 2 = 2) :
    (1 - r / 2) + r / 2 = (1 : K) ∧ ((1 - r / 2) - 1) ^ 2 + (r / 2) ^ 2 = (1 : K) ∧
      TanDOC (tOct r) (1 - r / 2) (r / 2) ∧ 1 - r / 2 = (r - 1) * (r / 2) := by
  have hI : ((1 - r / 2) - 1) ^ 2 + (r / 2) ^ 2 = (1 : K) := by linear_combination (1 / 2) * hr
  have ha : ((1 - r / 2) + r / 2) * tOct r = 1 - r / 2 := by simp only [tOct]; ring
  exact ⟨by ring, hI, (line_method hI ha).2.2, by linear_combination (-1 / 2) * hr⟩

/-! ### The windmill (風車, pp. 3–4)

`B = (0,0)`, `C = (1,0)`, `D = (1,1)`, `A = (0,1)`, `O = (½,½)`, `e = (√3 − 1)/2`.
Figure 6 folds `B` onto the vertical centre line with the crease through `C`; that crease
meets the diagonal `BD` at `E = (e, e)`. Figure 7 folds `B` onto `E`, creasing `FG` with
`F = (0, e)` and `G = (e, 0)`. -/

/-- The construction of figures 6–7. -/
theorem windmill_construction {s : K} (hs : s ^ 2 = 3) :
    let e := (s - 1) / 2
    OnCrease (0, 0) (1 / 2, s / 2) (1, 0) ∧ OnCrease (0, 0) (1 / 2, s / 2) (e, e) ∧
      OnCrease (0, 0) (e, e) (0, e) ∧ OnCrease (0, 0) (e, e) (e, 0) := by
  intro e
  obtain ⟨hI, ha, -, -⟩ := line_six hs
  obtain ⟨h1, h2, -⟩ := line_method hI ha
  refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [OnCrease, d2] <;> ring

/-- **(a)** `∠ECB = 30°`: from `C`, `tan ∠ECB = e/(1 − e) = 1/√3`. -/
theorem windmill_a {s : K} (hs : s ^ 2 = 3) :
    let e := (s - 1) / 2
    -- cross(CB, CE) = e, dot(CB, CE) = 1 − e
    (-1) * e - 0 * (e - 1) = -e ∧ dot (1, 0) (0, 0) (e, e) = 1 - e ∧ s * e = 1 - e := by
  intro e
  refine ⟨by ring, by simp only [dot]; ring, by simp only [e]; linear_combination (1 / 2) * hs⟩

/-- **(b)** `∠EOG = 30°`, and `O, E, G, C` lie on the circle with diameter `EC`. -/
theorem windmill_b {s : K} (hs : s ^ 2 = 3) :
    let e := (s - 1) / 2
    let M : K × K := ((1 + e) / 2, e / 2)
    d2 M (1 / 2, 1 / 2) = d2 M (e, e) ∧ d2 M (e, 0) = d2 M (e, e) ∧ d2 M (1, 0) = d2 M (e, e) ∧
      -- `tan ∠EOG = 1/√3`: `s · cross(OE, OG) = dot(OE, OG)`
      s * ((e - 1 / 2) * (-1 / 2) - (e - 1 / 2) * (e - 1 / 2)) =
        dot (1 / 2, 1 / 2) (e, e) (e, 0) := by
  intro e M
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [d2, M]; ring
  · simp only [d2, M]; ring
  · simp only [d2, M]; ring
  · simp only [dot, e]; linear_combination ((2 - s) / 4) * hs

omit [CharZero K] in
/-- **(c)** `BG = (√3 − 1)/2 · a`; `G` is the first vertex of the largest hexagon. -/
theorem windmill_c {s : K} : ((s - 1) / 2, (0 : K)) = hexV s 0 := by
  simp [hexV]

end Line

end Fujimoto

end
